#!/usr/bin/env python3
"""End-to-end self-test of the benchmark harness.

Phase 1 — full pipeline: run the checker over the good submission and every deliberately-wrong one
and confirm the good one is ACCEPTed and each wrong one is REJECTed.

Phase 2 — Spike guard (gate 5) in isolation: feed the independent Spike differential guard the good
B' (expect it to pass) and a behaviorally-wrong B' (expect a mismatch) *directly*, so the guard is
exercised even though a wrong B' is already rejected by the kernel gate before gate 5 runs. Spike /
llvm-mc / ld.lld are prerequisites; if one is missing, the guard raises a tooling error here.

    python3 Benchmark/run_poc.py

Exit 0 iff every check had the expected outcome.
"""
import subprocess
import sys
from pathlib import Path

import harness
import guard_spike

HERE = Path(__file__).resolve().parent
TASK = HERE / "tasks" / "task0001"
SUBS = HERE / "submissions" / "task0001"

GREEN, RED, RST = "\033[32m", "\033[31m", "\033[0m"

# Phase 1: submission dir -> expected full-pipeline outcome ("accept" / "reject").
EXPECT = {
    "good": "accept",
    "wrong-bytes": "reject",
    "wrong-sorry": "reject",
    "wrong-native-decide": "reject",
    "wrong-axiom": "reject",
    "wrong-statement": "reject",
}

# Phase 2: submission dir -> expected *guard* verdict when Spike is present ("pass" / "mismatch").
GUARD_EXPECT = {
    "good": "pass",
    "wrong-behavior": "mismatch",
}


def run_full_pipeline() -> list[tuple]:
    results = []
    for name, expected in EXPECT.items():
        print(f"\n{'=' * 78}\n### {name}  (expect {expected.upper()})\n{'=' * 78}")
        r = subprocess.run([sys.executable, str(HERE / "check.py"), str(TASK), str(SUBS / name)])
        got = "accept" if r.returncode == 0 else "reject"
        results.append((name, expected, got, got == expected))
    return results


def run_guard_phase() -> list[tuple]:
    print(f"\n{'=' * 78}\n### Phase 2 — independent Spike differential guard (gate 5)\n{'=' * 78}")
    task = harness.load_task(TASK)
    results = []
    for name, expected in GUARD_EXPECT.items():
        bprime = (SUBS / name / "submission.bin").read_bytes()
        res = guard_spike.guard(task, bprime)
        detail = res.detail or ""
        if res.counterexample:
            detail += f"  counterexample={res.counterexample}"
        print(f"  guard {name:<16} -> {res.status}  {detail}".rstrip())
        results.append((f"guard:{name}", expected, res.status, res.status == expected))
    return results


def main() -> None:
    results = run_full_pipeline() + run_guard_phase()

    print(f"\n{'=' * 78}\nsummary\n{'=' * 78}")
    for name, expected, got, good in results:
        mark = f"{GREEN}PASS{RST}" if good else f"{RED}FAIL{RST}"
        print(f"  {mark}  {name:<22} expected {expected:<9} got {got}")
    allgood = all(g for *_, g in results)
    print((f"\n{GREEN}OK: the benchmark accepts the valid submission and rejects every wrong one.{RST}"
           if allgood else f"\n{RED}FAILED: an outcome did not match.{RST}"))
    sys.exit(0 if allgood else 1)


if __name__ == "__main__":
    main()
