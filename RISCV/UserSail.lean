import RISCV.UserSail.Core
import RISCV.UserSail.System
import RISCV.UserSail.Mem
import RISCV.UserSail.Amo
import RISCV.UserSail.FPBits
import RISCV.UserSail.Step
import RISCV.UserSail.Run
import RISCV.UserSail.Decode
import RISCV.UserSail.Program
import RISCV.UserSail.Invariants
import RISCV.UserSail.Trap
import RISCV.UserSail.Loop
import RISCV.UserSail.DecodeAll

/-!
# `RV64.User` refines the Sail RISC-V model

Proofs that the executable user-mode model (`RISCV/User/`) is refined by the official Sail model
(`Lean_RV64D`). Kept apart from the model itself and from the upstream riscv-lean proofs
(`RISCV/SailToRV64.lean`, `RISCV/SailPureToInstructions.lean`), which these files build on.

* `Core`   — refinement relation `R`, environment `Env`, `sailExecute`; integer/bitmanip ops,
  `lui`/`auipc`, jumps and branches (`exec_refines`).
* `System` — fences, `ecall`/`ebreak` ↔ Sail traps, compressed instructions via expansion.
* `Mem`    — integer loads/stores, aligned and misaligned (`exec_refines_mem`).
* `Amo`    — AMOs, LR/SC (`exec_refines_amo`, conditional on Sail's reservation primitives).
* `Step`   — fetch (`fetch_ok`), the per-instruction contract `InsRefines`, Sail's `try_step`
  (`step_refines`) with its frame `StepCfg` and environment `StepEnv`.
* `Run`    — whole runs (`run_refines`) and the `ecall`/`ebreak` exit (`exit_trap`).
* `Decode` — decode environment `DecEnv`; per-word certificates `Cert32`/`Cert16` (user `decode32`/
  `decode16` and Sail's decoder agree, and the Sail instruction refines the user one), proven for a
  concrete word by the `decode_cert` tactic.
* `Program` — certificates discharge the step precondition (`stepPre_of_cert32/16`); whole-run
  refinement with decoding (`run_refines_dec`).
* `Invariants` — even jump/branch offsets follow from `decode32`/`decode16` for every word
  (`decode32_evenOffsets`, `decode16_evenOffsets`); an even `pc` is preserved by every user step
  (`step_pc_even`, `reach_pc_even`); `StepPreM` (step precondition without those parts),
  `stepPreM_of_cert32/16`, and `run_refines_inv` (even `pc` needed only at `s₀`).
* `Trap`   — the exact Sail state after `try_step` on `ecall`/`ebreak`: Sail's machine-mode trap
  handler (`trap_ecall`, `trap_ebreak`, postcondition `TrapPost`, extra registers `TrapEnv`).
* `Loop`   — Sail's top-level `loop`: its `while` (`loopWhile`, `loop_eq`, unfolded via a
  `MonadTail (EStateM ε σ)` instance), one iteration (`try_step` + bookkeeping + `tick_clock`)
  refines one user step (`loopStep_refines`), whole runs (`loopWhile_refines`, `loop_refines_dec`,
  `loop_refines_inv`; frame `LoopCfg` adds `mcycle`/`mtime`/`mip`, `LoopEnv` keeps `htif_done`
  clear), and the `ecall` trap inside the loop (`loopStep_ecall`).
* `DecodeAll` — decoder agreement for *all* words (`decode32_sail`, `decode16_sail`): symbolic
  evaluation of Sail's decoder over a word with only the user decoder's fixed bits known.
  Excludes F/D and the FP CSRs (`UsesFP`). Builds in about 3 minutes.
* `FPBits` — bit-level FP lemmas (NaN-boxing, fmin/fmax, fclass).
* `FP`     — F/D and `fflags`/`frm`/`fcsr` (`exec_refines_fp`). **Not imported here**: it needs
  Sail patched with `scripts/deaxiomatize_sail.py .lake/packages/Lean_RV64D --shared --fix-flen`;
  build it with `lake build RISCV.UserSail.FP` after patching.
* `FPMem`  — `flw`/`fld`/`fsw`/`fsd` (`exec_refines_fpmem`). Patched Sail only, like `FP`.
* `FPStep` — FP-aware step/run refinement (`step_refines_fp`, `run_refines_fp`). Patched Sail only.
* `ProgramFP` — FP-aware decode→run glue (`stepPreFP_of_cert32/16`, `run_refines_fp_dec`; certificate
  map `toSailFPAll`). Patched Sail only.
* `TrapFP` — the trap theorems under the FP relation (`trap_ecall_fp`, `trap_ebreak_fp`: FP registers
  and `fcsr` unchanged by the trap). Patched Sail only.
* `LoopFP` — Sail's top-level `loop` with FP (`loopStep_refines_fp`, `loop_refines_fp_dec`,
  `loop_refines_fp_inv`, `loopStep_ecall_fp`, `loopStep_ebreak_fp`; frame `LoopCfgFP`). Patched Sail only.

End-to-end example: `Examples/UserSail/AddEcall.lean` (`addEcall_refines`).
-/
