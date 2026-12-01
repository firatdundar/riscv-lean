#!/usr/bin/env python3
"""gem5 SE-mode cycle-timing configuration — this script runs *inside* gem5.

``timing_gem5.py`` (the benchmark-side timing stage) assembles, for one input, a tiny static
RISC-V ELF that warms the caches + branch predictor on the leaf function and then runs exactly one
*timed* call of it inside a region of interest bracketed by ``m5_reset_stats`` and the SE exit
syscall. This script builds the gem5 system that executes that ELF and leaves the region's cycle
count in ``stats.txt``.

The CPU defaults to gem5's out-of-order **O3** core (closest to the SiFive P550 target): it models
the pipeline, branch prediction and in-flight instructions — exactly the microarchitectural effects
a dynamic instruction count cannot see. ``--cpu minor`` / ``--cpu timing`` are available for
comparison but O3 is the benchmark default.

Because the ELF issues ``m5_reset_stats`` right before the single timed call and ends via the SE
exit syscall right after it returns, the stats dumped here cover only that call (plus a fixed
handful of marshalling/exit instructions, identical for the baseline and the submission).
``timing_gem5.py`` parses ``system...numCycles`` from the dumped block.

Invoked by gem5, not run directly:

    gem5.opt --outdir=<out> se_timing.py <binary.elf> [--cpu o3|minor|timing] [--clk 1GHz]
"""
import argparse

import m5
from m5.objects import RiscvMinorCPU, RiscvO3CPU, RiscvTimingSimpleCPU

from gem5.components.boards.simple_board import SimpleBoard
from gem5.components.cachehierarchies.classic.private_l1_private_l2_cache_hierarchy import (
    PrivateL1PrivateL2CacheHierarchy,
)
from gem5.components.memory import SingleChannelDDR3_1600
from gem5.components.processors.base_cpu_core import BaseCPUCore
from gem5.components.processors.base_cpu_processor import BaseCPUProcessor
from gem5.isas import ISA
from gem5.resources.resource import BinaryResource
from gem5.simulate.simulator import Simulator

CPUS = {"o3": RiscvO3CPU, "minor": RiscvMinorCPU, "timing": RiscvTimingSimpleCPU}


def main() -> None:
    ap = argparse.ArgumentParser(description="gem5 SE cycle-timing harness")
    ap.add_argument("binary", help="static RISC-V ELF to run in SE mode")
    ap.add_argument("--cpu", default="o3", choices=list(CPUS))
    ap.add_argument("--clk", default="1GHz")
    # Safety bound: a warmed leaf call is << 1us; this only fires if the ROI never exits (a hang),
    # which the host treats as a tooling error via the printed exit cause.
    ap.add_argument("--max-ticks", type=int, default=10**11)
    args = ap.parse_args()

    cpu_cls = CPUS[args.cpu]

    class Core(BaseCPUCore):
        def __init__(self, cid: int):
            super().__init__(core=cpu_cls(cpu_id=cid), isa=ISA.RISCV)

    processor = BaseCPUProcessor(cores=[Core(0)], clk_freq=args.clk)
    cache = PrivateL1PrivateL2CacheHierarchy(
        l1d_size="32KiB", l1i_size="32KiB", l2_size="512KiB"
    )
    board = SimpleBoard(
        clk_freq=args.clk,
        processor=processor,
        memory=SingleChannelDDR3_1600("512MiB"),
        cache_hierarchy=cache,
    )
    board.set_se_binary_workload(BinaryResource(local_path=args.binary))

    sim = Simulator(board=board)
    sim.run(max_ticks=args.max_ticks)

    cause = sim.get_last_exit_event_cause()
    # Dump the ROI stats (counters were zeroed by m5_reset_stats at ROI entry, so this block holds
    # the cycles of the single timed call). A clean run exits via the guest's SE exit syscall.
    m5.stats.dump()
    print(f"GEM5_EXIT_CAUSE={cause}")


if __name__ == "__m5_main__" or __name__ == "__main__":
    main()
