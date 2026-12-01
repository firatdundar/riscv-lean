#!/usr/bin/env python3
"""Submission checker

Verifies a submission against a task's canonical Tier-1 obligation. The checker never trusts the
submitter's statement or model, it regenerates the obligation from the benchmark's own sources and
feeds only the designated proof file to Lean's kernel. It does not prove anything itself; it runs
the kernel on whatever proof the submitter wrote.

Gates, cheap first (the kernel runs only after everything cheap passes):

  1. submission read      — read B' (submission.bin); record its SHA-256 as the identity of B' for
                            the timing stage (provenance only — not compared against anything)
  2. banned-token scan    — reject sorry / native_decide / axiom / set_option / import / ...
  3. kernel check         — assemble (trusted header + canonical obligation + submitted proof +
                            `example : Obligation := solution`) and build within the heartbeat
                            budget; the `example` line forces the proof to be of exactly the
                            canonical statement (so the submitter cannot weaken it)
  4. axiom allowlist      — `solution` depends only on propext / Classical.choice / Quot.sound and
                            bv_decide's checked LRAT axioms
  5. Spike guard          — run B and B' on public + hidden inputs through an *independent* executor
                            (Spike) and compare the caller-observable result; reject on any
                            mismatch. Runs only after the kernel + axiom gates pass. This is the one
                            gate that can catch a bug in the Lean model itself: gates 3-4 check the
                            proof *against* that model, so a model bug lets a bad B' be "proved"
                            equal to B. Running the binaries on the model would be circular, so the
                            guard uses Spike. Spike / llvm-mc / ld.lld are prerequisites; a missing
                            tool surfaces as a tooling error.

Once all five gates pass, the timing stage (timing_gem5.py) measures the score — the speedup of B'
over B in CPU cycles on gem5's out-of-order O3 core. It never rejects; it only reports (if gem5 is
unavailable the submission is still ACCEPTed, with the score marked unavailable).

Usage:
    python3 Benchmark/check.py <task_dir> <submission_dir>

Exit code 0 = ACCEPT, 1 = REJECT, 2 = harness/tooling error.
"""
import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

import harness
import guard_spike
import timing_gem5

REPO = Path(__file__).resolve().parent.parent


def find_lake() -> str:
    for cand in (os.environ.get("LAKE"), str(Path.home() / ".elan/bin/lake"), shutil.which("lake")):
        if cand and Path(cand).exists():
            return cand
    sys.exit("error: could not find `lake` (set $LAKE or install elan)")


def run_lean(lake: str, lean_file: Path) -> subprocess.CompletedProcess:
    """Run `lake env lean <file>` with cwd = repo, so imports of the trusted model resolve."""
    return subprocess.run([lake, "env", "lean", str(lean_file)],
                          cwd=REPO, capture_output=True, text=True)


class Reject(Exception):
    pass


def check(task_dir: str, sub_dir: str) -> None:
    lake = find_lake()
    task = harness.load_task(task_dir)
    sub = Path(sub_dir)
    scratch = Path(os.environ.get("BENCH_SCRATCH", REPO / ".lake" / "bench-scratch")) / f"{task.id}"
    scratch.mkdir(parents=True, exist_ok=True)

    def ok(msg): print(f"  \033[32m✓\033[0m {msg}")
    def info(msg): print(f"    {msg}")

    print(f"checking {sub} against {task.id} (tier {task.tier})")

    # 1. submitted binary present + hashed.
    sub_bin = sub / "submission.bin"
    if not sub_bin.exists():
        raise Reject(f"no submission.bin in {sub}")
    submission = sub_bin.read_bytes()
    sub_hash = harness.sha256(submission)
    ok(f"submission binary B' = sha {sub_hash[:12]} ({len(submission)} bytes)")

    proof_file = sub / "proof.lean"
    if not proof_file.exists():
        raise Reject(f"no proof.lean in {sub}")
    proof_src = proof_file.read_text()

    # 2. banned-token scan (comments stripped).
    banned = harness.scan_banned(proof_src)
    if banned:
        raise Reject(f"banned tokens in proof.lean: {', '.join(sorted(set(banned)))}")
    ok("banned-token scan (no sorry / native_decide / axiom / set_option / import / ...)")

    # 3. kernel check — the real verification. Build obligation + submitted proof + gates.
    #    The injected `example : Obligation := solution` forces the proof to target exactly the
    #    canonical statement, so there is no need to trust any statement shipped by the submitter.
    check_file = scratch / "Check.lean"
    check_file.write_text(harness.gen_check_file(task, submission, proof_src))
    info(f"running Lean kernel (budget {task.heartbeat_budget} heartbeats) ...")
    c = run_lean(lake, check_file)
    out = c.stdout + c.stderr
    errors = [l for l in out.splitlines()
              if ": error:" in l or l.startswith("error:")
              or "maximum recursion depth" in l or "deterministic timeout" in l]
    if c.returncode != 0 or errors:
        raise Reject("kernel rejected the proof:\n      " + "\n      ".join(errors[:12] or [out.strip()[-800:]]))
    ok("kernel accepted the proof, and it proves exactly the canonical Obligation")

    # 4. axiom allowlist.
    axioms = harness.parse_axioms(out)
    bad = harness.disallowed_axioms(axioms)
    if bad:
        raise Reject(f"disallowed axioms: {', '.join(bad)}")
    shown = [a for a in axioms if a in harness.ALLOWED_AXIOMS] + \
            (["<bv_decide LRAT>"] if any(harness.ALLOWED_AXIOM_RE.search(a) for a in axioms) else [])
    ok(f"axiom allowlist ({', '.join(shown) or 'none'})")

    # 5. independent Spike differential guard — the proof is checked against RISCV/User, so it
    #    cannot catch a bug *in* RISCV/User; Spike can. Runs only now that the proof has passed.
    info(f"running Spike differential guard (public + hidden fuzzed inputs) ...")
    g = guard_spike.guard(task, submission)
    if g.status == "mismatch":
        raise Reject(
            f"Spike differential guard: B' is observably different from B — the proof passed but an "
            f"independent executor disagrees, which indicates a bug in the Lean model the proof is "
            f"checked against."
            f"\n      {g.detail}\n      counterexample input: {g.counterexample}"
            f"\n      (hidden-fuzz seed {g.seed})")
    ok(f"Spike differential guard ({g.n_inputs} inputs: {g.n_public} public + {g.n_hidden} "
       f"hidden, seed {g.seed}) — B' observationally identical to B")

    # timing stage — runs only after ACCEPT; measures the score, never rejects. A missing gem5 does
    # not fail the ACCEPT (all five gates already passed); the score is just reported unavailable.
    info("timing B and B' on gem5 (cycle count, O3 core) ...")
    print(f"\n\033[32mACCEPT\033[0m  {sub}  (B' = {sub_hash})")
    try:
        t = timing_gem5.measure(task, submission)
        print(f"  score = {t.speedup:.3f}× speedup of B' over B  "
              f"(gem5 {t.cpu.upper()} cycles over {t.n_inputs} inputs: B {t.baseline_cycles}, "
              f"B' {t.submission_cycles})")
    except guard_spike.GuardError as e:
        print(f"  score = unavailable (gem5 timing could not run: {e})")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("task_dir")
    ap.add_argument("submission_dir")
    args = ap.parse_args()
    try:
        check(args.task_dir, args.submission_dir)
    except Reject as e:
        print(f"\n\033[31mREJECT\033[0m  {args.submission_dir}\n  {e}")
        sys.exit(1)
    except guard_spike.GuardError as e:
        print(f"\n\033[31mERROR\033[0m  {args.submission_dir}\n  Spike guard tooling error: {e}")
        sys.exit(2)


if __name__ == "__main__":
    main()
