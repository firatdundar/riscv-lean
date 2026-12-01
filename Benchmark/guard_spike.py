#!/usr/bin/env python3
"""Independent Spike-after-proof differential guard (benchmark side).

The checker's final gate (``check.py`` gate 5), run only after the kernel and axiom gates pass. The
kernel proof is checked against the Lean model ``RISCV.User``, so it can never catch a bug *in* that
model. This gate runs the actual binaries on Spike — an independent RISC-V simulator — and compares
what they produce, so a model bug shows up as an observable disagreement. The module proves nothing;
it runs two binaries and compares outputs.

For each input, assemble a small bare-metal program that enters the leaf function under the RISC-V
calling convention — arguments in the ``arg_regs`` named by ``task.json``, every other integer
register set to a distinct sentinel, ``sp`` pointing at a fresh stack, and a sentinel return address
in ``ra`` — run the baseline ``B`` and the submission ``B'`` on Spike to the function's return, and
compare only what a caller can observe (``RV64.User.SameObservable``): the return value ``a0``, the
callee-saved registers, and the memory the function wrote outside its code region. Internal
registers and step-by-step execution are never compared, since an optimization may change them
freely. Any observable mismatch on any input rejects the submission, reporting that input as a
concrete counterexample.

Each submission is tested on two input sets: a fixed **public** set of edge cases shipped in
``task.json`` (``0``, ``±1``, ``INT64_MIN/MAX``, equal arguments) and a larger **hidden** set
generated fresh each run — so a submission cannot be tuned to the public inputs. The hidden values
are selected by the repository's input fuzzer (``Test/spike/difftest.py``'s ``rand64``: boundary
values, small immediates, full-width randoms) plus single-bit mutations of the public cases; this
only chooses which inputs to try — the oracle that then runs them is Spike.

The assemble (``llvm-mc``) -> link (``ld.lld`` via the ``ziglang`` wheel, with ``link.ld``) ->
``spike --log-commits`` -> parse-commit-log pipeline and the fuzz distribution are reused from
``Test/spike/difftest.py``. Spike, ``llvm-mc`` and ``ld.lld`` are prerequisites; a missing tool
raises ``GuardError`` rather than being skipped.

Standalone CLI — diff any B' against the task's baseline (useful for a behaviourally-wrong B' that
the kernel gate would otherwise reject before this gate runs):

    python3 Benchmark/guard_spike.py <task_dir> <Bprime.bin> [--hidden N] [--seed S]

Exit: 0 = pass, 1 = observable mismatch, 2 = tooling error.
"""
from __future__ import annotations

import argparse
import os
import random
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

import harness

REPO = Path(__file__).resolve().parent.parent
SPIKE_DIR = REPO / "Test" / "spike"
LINK_LD = SPIKE_DIR / "link.ld"

# Reuse the established difftest harness (assemble → link → spike → parse, and the fuzz
# distribution). It lives in Test/spike; importing it has no side effects (its CLI is under
# __main__).
if str(SPIKE_DIR) not in sys.path:
    sys.path.insert(0, str(SPIKE_DIR))
import difftest  # noqa: E402

MASK64 = (1 << 64) - 1
INT64_MIN = -(1 << 63)
INT64_MAX = (1 << 63) - 1

# Must match `RV64.User.calleeSaved` (RISCV/User/Call.lean): sp, s0..s11.
CALLEE_SAVED = [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
A0 = 10  # the return-value register

# psABI register names → numbers (for parsing `arg_regs` in task.json).
XREG = {
    "zero": 0, "ra": 1, "sp": 2, "gp": 3, "tp": 4, "t0": 5, "t1": 6, "t2": 7,
    "s0": 8, "fp": 8, "s1": 9, "a0": 10, "a1": 11, "a2": 12, "a3": 13, "a4": 14,
    "a5": 15, "a6": 16, "a7": 17, "s2": 18, "s3": 19, "s4": 20, "s5": 21, "s6": 22,
    "s7": 23, "s8": 24, "s9": 25, "s10": 26, "s11": 27, "t3": 28, "t4": 29, "t5": 30,
    "t6": 31,
}


class GuardError(Exception):
    """A tooling/harness failure (e.g. assembler or Spike crashed, or is not installed) — not a
    verdict on the submission."""


@dataclass
class GuardResult:
    status: str                       # "pass" | "mismatch"
    detail: str = ""
    counterexample: dict | None = None
    n_public: int = 0
    n_hidden: int = 0
    seed: int | None = None

    @property
    def n_inputs(self) -> int:
        return self.n_public + self.n_hidden


def _llvm_mc() -> str:
    """Resolve llvm-mc fresh (not difftest.LLVM_MC, which is frozen at its import time)."""
    return shutil.which("llvm-mc") or "/opt/homebrew/opt/llvm/bin/llvm-mc"


def _nm() -> str:
    for c in ("/opt/homebrew/opt/llvm/bin/llvm-nm", shutil.which("llvm-nm"), shutil.which("nm")):
        if c and Path(c).exists():
            return c
    return "nm"


# --- building the test harness around one leaf function --------------------------------

def _sentinel(r: int) -> int:
    """A distinct, non-trivial marker per register, so an un-preserved callee-saved register is
    obvious in a counterexample and both runs start from an identical (non-zero) state."""
    return (0x5EED_0000_0000_0000 + r * 0x0001_0101_0101) & MASK64


def _build_asm(func_bytes: bytes, args: dict[int, int]) -> str:
    """A bare-metal program that seeds a known entry state, runs ``func_bytes`` as a called leaf
    function, and halts via HTIF ``tohost`` once it returns. ``args`` maps register number → value.

    The preamble is *identical* for the baseline and the submission on a given input (same args →
    same instruction sequence), so both start from the exact same architectural state; only the
    bytes between ``test_start`` and ``test_end`` differ."""
    out = [".section .text.init", ".globl _start", "_start:"]
    # enable the FP unit (mstatus.FS) so FP-using functions don't trap; harmless for integer code.
    out += ["  li t0, 0x6000", "  csrs mstatus, t0"]
    out.append("  la sp, _stack_top")
    # seed every integer register except x0, ra (x1, set below) and sp (x2, set above).
    for r in range(3, 32):
        if r == 2:
            continue
        out.append(f"  li x{r}, {_sentinel(r)}")
    # overlay the function arguments (overwrites the sentinels in the arg registers).
    for r, v in sorted(args.items()):
        out.append(f"  li x{r}, {v & MASK64}")
    # sentinel return address: `_after`, 2-byte aligned and just past the code region (≈ ValidRa).
    out.append("  la ra, _after")
    out += [".globl test_start", "test_start:", "func:"]
    out.append("  .byte " + ", ".join(f"0x{b:02x}" for b in func_bytes))
    out += ["  .p2align 1", ".globl test_end", "test_end:", "_after:"]
    # the function has returned; halt the simulator.
    out += ["  li t0, 1", "  la t1, tohost", "  sd t0, 0(t1)", "1: j 1b"]
    out += ['.section .tohost,"aw",@progbits', ".align 6", ".globl tohost",
            "tohost: .dword 0", ".globl fromhost", "fromhost: .dword 0"]
    out += [".data", ".align 6", "_stack_bot:", "  .skip 16384", "_stack_top:"]
    return "\n".join(out) + "\n"


def _run(cmd: list[str]) -> str:
    try:
        r = subprocess.run(cmd, capture_output=True, text=True)
    except FileNotFoundError as e:
        raise GuardError(f"tool not found: {cmd[0]} ({e}). Spike/llvm-mc/ld.lld are prerequisites.")
    if r.returncode != 0:
        raise GuardError(f"command failed: {' '.join(cmd)}\n{r.stdout}\n{r.stderr}")
    return r.stdout


def _symbols(elf: str) -> dict[str, int]:
    out = _run([_nm(), elf])
    syms: dict[str, int] = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 3:
            try:
                syms[parts[2]] = int(parts[0], 16)
            except ValueError:
                pass
    return syms


@dataclass
class _Run:
    """The outcome of running one binary on one input."""
    returned: bool
    x: list[int]                       # final integer register file (32 regs)
    mem: dict[int, int] = field(default_factory=dict)  # addr → final byte written by the function
    code_lo: int = 0
    code_hi: int = 0
    instrs: int = 0                    # dynamic instruction count: instructions executed, entry→return


def _execute(func_bytes: bytes, args: dict[int, int], workdir: Path, tag: str) -> _Run:
    """Assemble → link → run on Spike; return the final observable architectural state."""
    s, o, e = (workdir / f"{tag}.{ext}" for ext in ("S", "o", "elf"))
    s.write_text(_build_asm(func_bytes, args))
    _run([_llvm_mc(), "-triple=riscv64", f"-mattr={difftest.MATTR}", "-filetype=obj",
          str(s), "-o", str(o)])
    _run([sys.executable, "-m", "ziglang", "ld.lld", "-T", str(LINK_LD), str(o), "-o", str(e)])

    sym = _symbols(str(e))
    if "test_start" not in sym or "test_end" not in sym:
        raise GuardError(f"linked ELF is missing test_start/test_end symbols ({tag})")
    limit = 4096 + 8 * len(func_bytes)
    commits, reached = difftest.spike_commits(str(e), sym["test_end"], limit)

    start = next((k for k, c in enumerate(commits) if c[0] == sym["test_start"]), None)
    if start is None:
        raise GuardError(f"execution never reached test_start ({tag}); commits={len(commits)}")

    # initial integer registers: replay every write before the function is entered.
    xs = [0] * 32
    for _, _, ws in commits[:start]:
        for w in ws:
            if w[0].startswith("x"):
                xs[int(w[0][1:])] = w[1]
    # apply the function's own writes to get the final state + the memory it touched.
    mem: dict[int, int] = {}
    for _, _, ws in commits[start:]:
        for w in ws:
            if w[0] == "st":
                _, addr, size, val = w
                for i in range(size):
                    mem[addr + i] = (val >> (8 * i)) & 0xFF
            elif w[0].startswith("x"):
                xs[int(w[0][1:])] = w[1]
            # f / csr writes are not part of the integer-leaf observable and are ignored.
    return _Run(returned=reached, x=[v & MASK64 for v in xs], mem=mem,
                code_lo=sym["test_start"], code_hi=sym["test_end"], instrs=len(commits[start:]))


def _compare(b: _Run, bp: _Run) -> str | None:
    """None if `b` and `bp` are observationally indistinguishable to the caller; else a reason.

    Compares exactly `SameObservable`: return value `a0`, the callee-saved registers, and the
    memory the function wrote outside its code region."""
    if b.returned != bp.returned:
        return (f"one binary returned to the caller and the other did not "
                f"(B returned={b.returned}, B'={bp.returned})")
    if not b.returned:
        raise GuardError("neither binary returned within the step limit — cannot compare outputs")
    if b.x[A0] != bp.x[A0]:
        return f"return value a0 differs: B=0x{b.x[A0]:016x}  B'=0x{bp.x[A0]:016x}"
    for r in CALLEE_SAVED:
        if b.x[r] != bp.x[r]:
            return f"callee-saved x{r} not preserved identically: B=0x{b.x[r]:016x}  B'=0x{bp.x[r]:016x}"
    lo, hi = min(b.code_lo, bp.code_lo), max(b.code_hi, bp.code_hi)
    for a in sorted(set(b.mem) | set(bp.mem)):
        if lo <= a < hi:        # the code region itself is not observable (SameObservable excludes it)
            continue
        vb, vbp = b.mem.get(a, 0), bp.mem.get(a, 0)  # both start from identical zero-init data memory
        if vb != vbp:
            return f"memory at 0x{a:x} differs: B=0x{vb:02x}  B'=0x{vbp:02x}"
    return None


# --- inputs ----------------------------------------------------------------------------

def _arg_regs(task: harness.Task) -> list[int]:
    regs = []
    for name in task.arg_regs:
        if isinstance(name, int):
            regs.append(name)
        elif name in XREG:
            regs.append(XREG[name])
        else:
            raise GuardError(f"unknown arg register {name!r} in task.json")
    return regs


def _fuzz_inputs(n: int, nargs: int, public: list[list[int]], rng: random.Random) -> list[list[int]]:
    """The hidden fuzz set (ProgramBench-style): a mix of the repository's `difftest.rand64`
    distribution (special/boundary values + small + full-width randoms) and *mutations* of the
    public edge cases (a single random bit flipped), generated fresh from `rng` each run. This only
    chooses which inputs to try; the oracle that runs them is Spike."""
    inputs = []
    for _ in range(n):
        if public and rng.random() < 0.3:
            row = list(rng.choice(public))
            j = rng.randrange(nargs)
            row[j] = (row[j] ^ (1 << rng.randrange(64))) & MASK64   # mutate one argument
        else:
            row = [difftest.rand64(rng) for _ in range(nargs)]
        inputs.append(row)
    return inputs


# --- the guard -------------------------------------------------------------------------

def guard(task: harness.Task, submission: bytes, *, n_hidden: int | None = None,
          seed: int | None = None) -> GuardResult:
    """Run the baseline and the submitted binary on public + hidden inputs through Spike and compare
    the caller-observable result. Returns a `GuardResult` (status pass/mismatch); raises `GuardError`
    only for a genuine tooling failure (a missing or crashing tool), which the caller surfaces."""
    public = [list(row) for row in task.public_inputs]
    arg_regs = _arg_regs(task)
    for row in public:
        if len(row) != len(arg_regs):
            raise GuardError(f"public_inputs row {row} does not match arg_regs {task.arg_regs}")

    if n_hidden is None:
        n_hidden = int(os.environ.get("BENCH_GUARD_HIDDEN", "64"))
    if seed is None:
        seed = int.from_bytes(os.urandom(8), "little")
    rng = random.Random(seed)
    hidden = _fuzz_inputs(n_hidden, len(arg_regs), public, rng)

    workdir = Path(tempfile.mkdtemp(prefix="bench-guard-"))
    try:
        for inputs in (public, hidden):
            for row in inputs:
                args = {r: v for r, v in zip(arg_regs, row)}
                rb = _execute(task.baseline, args, workdir, "B")
                rbp = _execute(submission, args, workdir, "Bp")
                why = _compare(rb, rbp)
                if why is not None:
                    ce = {task.arg_regs[i]: (row[i] & MASK64) for i in range(len(arg_regs))}
                    return GuardResult("mismatch", detail=why, counterexample=ce,
                                       n_public=len(public), n_hidden=n_hidden, seed=seed)
    finally:
        shutil.rmtree(workdir, ignore_errors=True)

    return GuardResult("pass", n_public=len(public), n_hidden=n_hidden, seed=seed)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("task_dir")
    ap.add_argument("bprime", help="the binary B' to diff against the task's baseline (.text bytes)")
    ap.add_argument("--hidden", type=int, default=None, help="number of hidden fuzz inputs")
    ap.add_argument("--seed", type=int, default=None, help="RNG seed for the hidden fuzz inputs")
    args = ap.parse_args()

    task = harness.load_task(args.task_dir)
    submission = Path(args.bprime).read_bytes()
    try:
        res = guard(task, submission, n_hidden=args.hidden, seed=args.seed)
    except GuardError as e:
        print(f"ERROR  Spike guard could not run: {e}")
        sys.exit(2)

    if res.status == "mismatch":
        print(f"MISMATCH  {res.detail}\n  counterexample input: {res.counterexample}"
              f"\n  (hidden-fuzz seed {res.seed})")
        sys.exit(1)
    print(f"PASS  B' is observationally identical to B on {res.n_inputs} inputs "
          f"({res.n_public} public + {res.n_hidden} hidden, seed {res.seed})")
    sys.exit(0)


if __name__ == "__main__":
    main()
