#!/usr/bin/env python3
"""Timing stage (benchmark side) — cycle-accurate score via gem5.

The final step after a submission is ACCEPTed: measure the score — the speedup of ``B'`` over ``B``.
A proof only certifies that ``B'`` behaves like ``B``; this stage says how much faster it is. It
never rejects; it only reports.

The metric is **CPU cycles** on gem5's out-of-order **O3** core (the model closest to the SiFive
P550 target). Unlike a dynamic instruction count, cycles capture the microarchitectural effects an
instruction count is blind to: pipeline depth and hazards, branch prediction, and in-flight
instruction overlap — exactly what decides whether a branch-free ``B'`` actually beats a branching
``B`` on real hardware. ``score = cycles(B) / cycles(B')`` (> 1 means ``B'`` is faster), summed over
the task's fixed ``public_inputs`` so the score is deterministic and reproducible.

How each measurement isolates the function (mirrors what the Spike stage did by slicing entry→return,
but for cycles):

  * A tiny static RISC-V ELF is assembled for one input. Its ``_start`` loads the arguments into
    callee-saved scratch registers, then **warms** the caches and branch predictor by calling the
    leaf function a handful of times (untimed). A cold single-shot would be dominated by the first
    instruction-fetch miss (~100+ cycles) — identical for ``B`` and ``B'`` — which would wash the
    ratio out to ~1.0; warming makes the measured cycles reflect compute, not cold-fetch latency.
  * It then issues ``m5_reset_stats``, performs exactly **one timed call**, and ends via the SE exit
    syscall. gem5 (``se_timing.py``) dumps the stats for that region; ``numCycles`` is the function's
    cost plus a fixed handful of marshalling/exit instructions that are identical for both binaries.

gem5 is not bundled. It is resolved at run time, and a missing gem5 surfaces as a tooling error
(like Spike for the guard), never a silent skip:

  * ``$GEM5_BIN`` — path to a local gem5 executable (e.g. ``build/RISCV/gem5.opt`` on a Linux host):
    run directly.
  * otherwise Docker: ``$GEM5_DOCKER_IMAGE`` (an image that can run gem5) + ``$GEM5_DIR`` (host path
    to the gem5 tree holding the binary, bind-mounted at ``/gem5``). The in-container binary defaults
    to ``/gem5/build/RISCV/gem5.opt`` (``$GEM5_DOCKER_BIN``) and the platform to ``linux/arm64``
    (``$GEM5_PLATFORM``). On Docker Desktop the work directory must be file-shared with the VM; set
    ``$BENCH_GEM5_TMP`` to a shared path (e.g. under ``/tmp``) if the default temp dir is not.

Other knobs: ``$GEM5_CPU`` (o3 | minor | timing, default o3), ``$GEM5_WARMUP`` (warmup calls,
default 8).

    python3 Benchmark/timing_gem5.py <task_dir> <Bprime.bin>

Exit: 0 = measured, 2 = tooling error.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

import harness
import guard_spike
from guard_spike import GuardError

REPO = Path(__file__).resolve().parent.parent
HERE = Path(__file__).resolve().parent
GEM5_CONFIG = HERE / "gem5" / "se_timing.py"

MASK64 = guard_spike.MASK64

# The RISC-V m5_reset_stats pseudo-op as a raw 32-bit instruction word: 0x0000007b | (func << 25)
# (func 0x40 from gem5 include/gem5/asm/generic/m5ops.h; the RISC-V decoder maps opcode 0x7b to
# M5Op → PseudoInst::resetstats, handled inline). The region is *ended* by the SE exit syscall
# rather than m5_exit, since that is the termination path the stdlib Simulator reliably returns on.
M5_RESET_STATS = 0x0000007B | (0x40 << 25)   # 0x8000007b

# Callee-saved integer registers (s2..s11 = x18..x27). The warmup calls clobber caller-saved
# registers, so the function address and the argument values must live in callee-saved registers to
# survive across calls (the baseline/submission preserve these by the ABI — the guard checks it).
_SAVED = list(range(18, 28))


@dataclass
class TimingResult:
    baseline_cycles: int                           # total gem5 cycles for B over the inputs
    submission_cycles: int                         # total for B'
    n_inputs: int
    cpu: str = "o3"
    per_input: list = field(default_factory=list)  # (args, B cycles, B' cycles, B insts, B' insts)

    @property
    def speedup(self) -> float:
        return self.baseline_cycles / self.submission_cycles if self.submission_cycles else float("inf")


# --- building the SE-mode, region-of-interest ELF -------------------------------------------------

def _build_asm(func_bytes: bytes, arg_regs: list[int], values: list[int], warmup: int) -> str:
    """A static SE-mode program that warms the leaf function, then times exactly one call of it
    inside an ``m5_reset_stats`` … ``m5_exit`` region. ``arg_regs``/``values`` give the argument
    registers (x-numbers) and their values for this input."""
    nargs = len(arg_regs)
    if nargs + 1 > len(_SAVED):
        raise GuardError(f"too many arguments ({nargs}) for the gem5 timing harness")
    s_func = _SAVED[0]                  # holds the function address across calls
    s_args = _SAVED[1:1 + nargs]        # holds the argument values across calls
    overlap = set(arg_regs) & ({s_func} | set(s_args))
    if overlap:
        raise GuardError(f"arg registers {sorted(overlap)} collide with the timing scratch registers "
                         f"(this harness needs s2..s{nargs + 2} free)")

    def set_args():                     # move the saved argument values into the real arg registers
        return [f"  mv x{a}, x{s}" for a, s in zip(arg_regs, s_args)]

    out = [".text", ".globl _start", "_start:"]
    # load the function address and the arguments into callee-saved registers (untimed setup).
    out.append(f"  la x{s_func}, func")
    for s, v in zip(s_args, values):
        out.append(f"  li x{s}, {v & MASK64}")
    # warm the i-cache and the branch predictor (untimed): call the function `warmup` times.
    for _ in range(max(0, warmup)):
        out += set_args()
        out.append(f"  jalr x1, 0(x{s_func})")
    # --- region of interest ---
    # m5_reset_stats(delay=a0, period=a1): a0=a1=0 resets immediately, so the setup above is excluded.
    out += ["  li x10, 0", "  li x11, 0", f"  .word {M5_RESET_STATS:#010x}"]
    out += set_args()                   # marshal arguments (timed; constant, identical for B and B')
    out.append(f"  jalr x1, 0(x{s_func})")   # the one timed call
    # Terminate via the SE exit syscall (a7=93, a0=0) — the path every SE program ends on, so the
    # stdlib Simulator reliably returns. These 3 instructions are timed but constant for B and B'.
    out += ["  li x17, 93", "  li x10, 0", "  ecall"]
    out += ["1: j 1b"]                  # safety: unreachable once the exit syscall fires
    # the leaf function body, reached only via `jalr` above; its final `ret` returns to the caller.
    out += [".p2align 1", "func:"]
    out.append("  .byte " + ", ".join(f"0x{b:02x}" for b in func_bytes))
    out += ["  .p2align 1"]
    return "\n".join(out) + "\n"


def _sh(cmd: list[str]) -> str:
    try:
        r = subprocess.run(cmd, capture_output=True, text=True)
    except FileNotFoundError as e:
        raise GuardError(f"tool not found: {cmd[0]} ({e}). llvm-mc / ld.lld are prerequisites.")
    if r.returncode != 0:
        raise GuardError(f"command failed: {' '.join(cmd)}\n{r.stdout}\n{r.stderr}")
    return r.stdout


def _assemble(asm: str, workdir: Path, tag: str) -> Path:
    """Assemble + statically link one SE-mode ELF (no linker script; default layout, entry _start)."""
    s, o, e = (workdir / f"{tag}.{ext}" for ext in ("S", "o", "elf"))
    s.write_text(asm)
    _sh([guard_spike._llvm_mc(), "-triple=riscv64", f"-mattr={guard_spike.difftest.MATTR}",
         "-filetype=obj", str(s), "-o", str(o)])
    _sh([sys.executable, "-m", "ziglang", "ld.lld", "-static", str(o), "-o", str(e)])
    return e


# --- running gem5 (local binary or Docker) --------------------------------------------------------

@dataclass
class _Job:
    tag: str            # "B" or "Bp"
    idx: int            # input index
    elf: Path
    outdir: Path


def _docker_ok() -> bool:
    try:
        return subprocess.run(["docker", "info"], capture_output=True).returncode == 0
    except FileNotFoundError:
        return False


def _run_gem5(jobs: list[_Job], workdir: Path, cpu: str) -> None:
    """Run gem5 once per job, each writing stats.txt + run.log into its outdir. Uses a local
    ``$GEM5_BIN`` if set, otherwise Docker; raises ``GuardError`` if neither is available."""
    for j in jobs:
        j.outdir.mkdir(parents=True, exist_ok=True)

    local = os.environ.get("GEM5_BIN")
    if local:
        if not Path(local).exists():
            raise GuardError(f"$GEM5_BIN={local} does not exist")
        for j in jobs:
            with open(j.outdir / "run.log", "w") as log:
                subprocess.run([local, f"--outdir={j.outdir}", str(GEM5_CONFIG), str(j.elf),
                                "--cpu", cpu], stdout=log, stderr=subprocess.STDOUT)
        return

    # Docker mode: one container run executes all jobs (amortizes container startup).
    image = os.environ.get("GEM5_DOCKER_IMAGE")
    gem5_dir = os.environ.get("GEM5_DIR")
    if not image or not gem5_dir:
        raise GuardError(
            "gem5 is not available: set $GEM5_BIN to a local gem5 binary, or set $GEM5_DOCKER_IMAGE "
            "+ $GEM5_DIR to run it via Docker. gem5 is a prerequisite of the timing stage.")
    if not _docker_ok():
        raise GuardError("the Docker daemon is not reachable (needed because $GEM5_BIN is unset)")
    if not Path(gem5_dir).exists():
        raise GuardError(f"$GEM5_DIR={gem5_dir} does not exist")
    bin_in = os.environ.get("GEM5_DOCKER_BIN", "/gem5/build/RISCV/gem5.opt")
    platform = os.environ.get("GEM5_PLATFORM", "linux/arm64")

    shutil.copy(GEM5_CONFIG, workdir / "se_timing.py")
    lines = ["#!/bin/bash"]
    for j in jobs:
        rel_elf = f"/work/{j.elf.name}"
        rel_out = f"/work/{j.outdir.name}"
        lines.append(f"{bin_in} --outdir={rel_out} /work/se_timing.py {rel_elf} --cpu {cpu} "
                     f"> {rel_out}/run.log 2>&1 || true")
    (workdir / "run_all.sh").write_text("\n".join(lines) + "\n")

    cmd = ["docker", "run", "--rm", "--platform", platform,
           "-u", f"{os.getuid()}:{os.getgid()}", "-e", "HOME=/work", "-w", "/work",
           "-v", f"{gem5_dir}:/gem5", "-v", f"{workdir}:/work",
           image, "bash", "/work/run_all.sh"]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise GuardError(f"gem5 Docker run failed:\n{r.stdout[-1500:]}\n{r.stderr[-1500:]}")


_NUMCYCLES_RE = re.compile(r"^\S*\.numCycles\s+(\d+)", re.MULTILINE)
_SIMINSTS_RE = re.compile(r"^simInsts\s+(\d+)", re.MULTILINE)


def _parse_stats(outdir: Path, tag: str, idx: int) -> tuple[int, int]:
    """Return (cycles, insts) from a job's region-of-interest stats dump."""
    log = (outdir / "run.log")
    cause = ""
    if log.exists():
        m = re.search(r"GEM5_EXIT_CAUSE=(.*)", log.read_text())
        cause = m.group(1).strip() if m else ""
    stats = outdir / "stats.txt"
    if not stats.exists():
        tail = log.read_text()[-1200:] if log.exists() else "(no run.log)"
        raise GuardError(f"gem5 produced no stats for {tag} input #{idx} — it likely failed to run:\n{tail}")
    text = stats.read_text()
    if "limit reached" in cause.lower() or "MAX_TICK" in cause:
        raise GuardError(f"gem5 did not reach m5_exit for {tag} input #{idx} (cause: {cause!r}) — "
                         f"the timed call did not return within the tick budget")
    # Use the last dumped block (after m5_reset_stats, it holds the region-of-interest counters).
    block = text.rsplit("Begin Simulation Statistics", 1)[-1]
    cycles = sum(int(x) for x in _NUMCYCLES_RE.findall(block))
    insts_m = _SIMINSTS_RE.search(block)
    insts = int(insts_m.group(1)) if insts_m else 0
    if cycles <= 0:
        raise GuardError(f"gem5 reported 0 cycles for {tag} input #{idx} — the region of interest "
                         f"was empty (m5_reset_stats / m5_exit may not be supported by this build)")
    return cycles, insts


# --- the timing stage -----------------------------------------------------------------------------

def measure(task: harness.Task, submission: bytes, inputs: list | None = None) -> TimingResult:
    """Run B and B' on gem5 over ``inputs`` (default: the task's fixed ``public_inputs``) and total
    the region-of-interest cycle counts. Deterministic for a fixed input set."""
    arg_regs = guard_spike._arg_regs(task)
    rows = [list(r) for r in (inputs if inputs is not None else task.public_inputs)]
    if not rows:
        raise GuardError("no inputs to time over (task.json has no public_inputs)")
    for row in rows:
        if len(row) != len(arg_regs):
            raise GuardError(f"timing input {row} does not match arg_regs {task.arg_regs}")

    cpu = os.environ.get("GEM5_CPU", "o3")
    warmup = int(os.environ.get("GEM5_WARMUP", "8"))
    base_tmp = os.environ.get("BENCH_GEM5_TMP") or None
    workdir = Path(tempfile.mkdtemp(prefix="bench-gem5-", dir=base_tmp))
    try:
        jobs: list[_Job] = []
        for idx, row in enumerate(rows):
            for tag, code in (("B", task.baseline), ("Bp", submission)):
                asm = _build_asm(code, arg_regs, row, warmup)
                elf = _assemble(asm, workdir, f"{tag}_{idx}")
                jobs.append(_Job(tag, idx, elf, workdir / f"out_{tag}_{idx}"))

        _run_gem5(jobs, workdir, cpu)

        results: dict[tuple[str, int], tuple[int, int]] = {}
        for j in jobs:
            results[(j.tag, j.idx)] = _parse_stats(j.outdir, j.tag, j.idx)

        base_total = sub_total = 0
        per_input = []
        for idx, row in enumerate(rows):
            bc, bi = results[("B", idx)]
            pc, pi = results[("Bp", idx)]
            base_total += bc
            sub_total += pc
            per_input.append((row, bc, pc, bi, pi))
    finally:
        if not os.environ.get("BENCH_GEM5_KEEP"):
            shutil.rmtree(workdir, ignore_errors=True)

    return TimingResult(base_total, sub_total, len(rows), cpu=cpu, per_input=per_input)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("task_dir")
    ap.add_argument("bprime", help="the binary B' to time against the task's baseline (.text bytes)")
    args = ap.parse_args()

    task = harness.load_task(args.task_dir)
    submission = Path(args.bprime).read_bytes()
    try:
        t = measure(task, submission)
    except GuardError as e:
        print(f"ERROR  gem5 timing could not run: {e}")
        sys.exit(2)

    print(f"score = {t.speedup:.3f}x speedup of B' over B  (gem5 {t.cpu.upper()} CPU)")
    print(f"  cycles over {t.n_inputs} inputs: B {t.baseline_cycles}, B' {t.submission_cycles}")
    sys.exit(0)


if __name__ == "__main__":
    main()
