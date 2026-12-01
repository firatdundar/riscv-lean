#!/usr/bin/env python3
"""Theorem generator

Given a task and a submitted binary `B'`, emit the exact Lean proof obligation the submitter must
discharge. The generator writes a *statement*, never a proof — all the hard reasoning is the
submitter's job. The same `gen_obligation` is what the checker regenerates to verify statement
byte-equality, so there is no way for the two to drift apart.

Usage:
    python3 Benchmark/generate.py <task_dir> [submission.bin] [-o Obligation.lean]

With no submission, the baseline is used as B' (the always-valid identity submission, whose
obligation is reflexive) so you can see the statement shape for a task.
"""
import argparse
from pathlib import Path

import harness


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("task_dir", help="task directory (contains task.json + baseline.bin)")
    ap.add_argument("submission", nargs="?", help="submitted binary B' (.text bytes); default: baseline")
    ap.add_argument("-o", "--out", help="write the obligation here (default: stdout)")
    args = ap.parse_args()

    task = harness.load_task(args.task_dir)
    submission = Path(args.submission).read_bytes() if args.submission else task.baseline
    text = harness.gen_obligation(task, submission)

    if args.out:
        Path(args.out).write_text(text)
        print(f"wrote {args.out} ({len(text)} bytes) for {task.id}, "
              f"B'={harness.sha256(submission)[:12]}")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
