# UserSail — proof that the user-mode model refines Sail

This directory proves that the executable user-mode model `RV64.User` (`RISCV/User/`) refines the
official Sail RISC-V model translated to Lean (package `Lean_RV64D`, `SailM = EStateM`). In short:
**every run of the user model is matched step for step by Sail**, on integer registers, pc,
memory and, in the FP variant, the FP registers and `fcsr`.

The proofs live here, apart from the model (`RISCV/User/`) and from upstream riscv-lean's own
Sail proofs (`RISCV/SailToRV64.lean` etc.; they were not moved, to avoid merge conflicts with upstream).
Index module: `RISCV/UserSail.lean`. Namespace: `RV64.User.SailRefine`.

No `sorry`. Axioms used are only Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`),
the `bv_decide` LRAT certificates, and constants Sail itself declares opaque (`riscv_f*`,
reservation primitives, `plat_*`, `get_16_random_bits`, `sys_enable_experimental_extensions`, …).

## Building

```
~/.elan/bin/lake build                   # default build: everything except the FP files
```

Takes ~3 min, almost all of it `DecodeAll.lean` (~150 `bv_decide` calls).

**FP files need a patched Sail.** The official Sail→Lean output has `Defs.flen = 8` (should be 64)
and leaves SoftFloat operations as axioms. To build the FP files:

```
python3 scripts/deaxiomatize_sail.py .lake/packages/Lean_RV64D --shared --fix-flen
~/.elan/bin/lake build RISCV.UserSail.ProgramFP RISCV.UserSail.LoopFP RISCV.UserSail.TrapFP
```

The first build after patching takes ~25 min. Do this in a separate worktree with its own
`.lake/packages`, never in the main checkout, and don't run `lake update` there. The FP files are
not imported by `RISCV/UserSail.lean`, so the default build ignores them.

## The main theorems

All are stated for `n` user steps from `s₀`, with Sail starting from a related `σ₀`.

| Theorem | File | Statement |
|---|---|---|
| `run_refines_dec` | `Program` | `n` user steps ⇒ Sail's `try_step` loop (`sailRun`) does the same steps and ends related |
| `run_refines_inv` | `Invariants` | same, needing an even pc only at `s₀` (precondition `StepPreM`) |
| `loop_refines_dec` / `loop_refines_inv` | `Loop` | same for Sail's **real top-level `loop ()`**, including clock ticks and the HTIF exit check; Sail never exits early |
| `loopStep_ecall` / `loopStep_ebreak` | `Loop` | at `ecall`/`ebreak` Sail's loop takes the M-mode trap and continues in the handler |
| `trap_ecall` / `trap_ebreak` | `Trap` | exact Sail state after the trap (`TrapPost`): `mepc` = pc, `mcause` = 11 / 3, `mtval`, `mstatus` (MIE→MPIE, MIE := 0, MPP := M, MPELP := 0), pc := `mtvec` base; registers and memory unchanged |
| `decode32_sail` / `decode16_sail` | `DecodeAll` | for **every** word our decoder accepts (non-FP), Sail's decoder returns a matching instruction without changing state |
| `run_refines_fp_dec`, `loop_refines_fp_dec`, `loop_refines_fp_inv`, `trap_*_fp`, `loopStep_*_fp` | `ProgramFP`, `LoopFP`, `TrapFP` | FP versions (patched Sail only) |

Example: `Examples/UserSail/AddEcall.lean` runs `add a0,a0,a1; ecall` end to end
(`addEcall_refines` via `sailRun`, `addEcall_loop` through Sail's real loop and trap).

### How a run theorem is used

The run theorems take a precondition `hpre : ∀ s, Reach s₀ s → StepPre …` that must hold at every
reachable state. Part of it says that Sail decodes the fetched word to something our instruction
refines. It is discharged per concrete word with the `decode_cert` tactic (`Decode`), which proves
a `Cert32`/`Cert16` in about 0.1–0.5 s per word, and turned into `StepPre` by
`stepPre_of_cert32/16` (`stepPreM_of_cert32/16`). For non-FP words, `decode32_sail`/`decode16_sail`
give the same result for all words at once.

## Proof structure (bottom-up)

| File | Contents |
|---|---|
| `Core` | Relation `R` (integer regs + pc), environment `Env`, frame `SameCfg`, `sailExecute`, integer/bitmanip instructions (`exec_refines`), `toSail` map |
| `System` | `fence`/`fence.i` as no-ops, `ecall`/`ebreak` (Sail returns a trap), compressed-instruction expansion (`ExpandsTo`) |
| `Mem` | Loads/stores: `MemEnv`, `RMem dom` (memory agreement on domain `dom`), `PmaOk`, `NoMMIO` (`exec_refines_mem`) |
| `Amo` | AMOs and LR/SC (`exec_refines_amo`, assumption `ResvNop`, see below) |
| `FPBits`, `FP`, `FPMem` | F/D arithmetic, conversions, compares, `fflags`/`frm`/`fcsr`, FP loads/stores (`RF`, `FPEnv`) — patched only |
| `Step` | Fetch (`FetchOk`), the per-instruction contract `InsRefines`, `try_step` = one user step (`step_refines`) |
| `Run` | `sailRun`, `Reach`, `run_refines`, exit theorems |
| `Decode` | `DecEnv`, the decoder tactics (`sail_decode`, `decode_cert`), `Matches`/`Cert32`/`Cert16`, prefetch hints |
| `Program` | Ties certificates to `InsRefines`; `run_refines_dec` |
| `Invariants` | Branch/jump offsets even for all words; even pc preserved (`reach_pc_even`) |
| `Trap` | Sail's M-mode trap handler after `ecall`/`ebreak` |
| `Loop` | Sail's `loop` (own `MonadTail (EStateM)` instance to unfold its `while`; `loop_eq` checks the copy by `rfl`) |
| `DecodeAll` | All-words decoder agreement (symbolic evaluation of `ext_decode`) |
| `FPStep`, `ProgramFP`, `TrapFP`, `LoopFP` | FP versions of step/run/trap/loop — patched only |

## Assumptions

These describe the setup Sail must be started in; they are not gaps in the proof. They are
hypotheses of the main theorems, bundled in the following structures.

- **`Env` / `DecEnv`:** machine mode; `misa` enables A, M, F, D, C, B; `mstatus.FS ≠ Off`;
  `MLPE = 0` (no landing pads). `DecEnv` is preserved by every step.
- **`StepEnv`:** the hart is active, interrupts are disabled (`mie = 0`, nothing pending), `elp = 0`.
- **`MemEnv`:** `mstatus.MPRV = 0`, no pointer masking, PMP off, PMA regions present.
- **Per step, inside `StepPre`:**
  - the fetch and every data access are PMA-permitted and not MMIO;
  - no access wraps at 2^64;
  - every byte touched is in the matched domain `dom`.
- **pc parity:** pc is even at the start. With `run_refines_inv`/`loop_refines_inv` that is all
  that is needed; otherwise even pc is required at every reachable state.
- **Loop only (`LoopEnv`):** `htif_done = false`, and the counter/timer registers are configured so
  that `tick_clock` touches only `mcycle`/`mtime`/`mip`.
- **Traps only (`TrapEnv`):** `mtvec` is in direct or vectored mode, because Sail errors on the
  reserved modes.
- **LR/SC (`ResvNop`):** see the gaps below.

## What is missing

1. **FP decoding for all words is not finished.**
   - FP words *are* covered per concrete word by `decode_cert`, which is all the run theorems need,
     so programs using FP are fully covered.
   - Missing is the single for-all-words theorem extending `DecodeAll` to F/D.
   - A draft `DecodeAllFP.lean` exists only in the patched worktree
     `.claude/worktrees/agent-a0f8bacb571e7124b`, split into groups by `fpGroup`.
   - Group 6, the OP-FP sign-injection, min/max, compare, classify and FP↔integer moves, does not
     finish: each kind alone ran more than 20 minutes. The cost is shared (Sail's OP-FP decode
     table), not one bad instruction.
   - Groups 1–5 were written but never confirmed to build.
   - Next idea: split by `funct7` first and prove each value separately.

2. **LR/SC is conditional (cannot be proven unconditionally).**
   - Sail declares `load_reservation`, `cancel_reservation` and `match_reservation` as axioms.
   - `ResvNop` assumes the first two succeed and leave the state unchanged.
   - `sc` additionally needs `match_reservation a = (s.reservation == some a)` per step (in `AmoOk`).

3. **The converse direction is false.**
   - "Everything Sail runs, the user model runs" does not hold: Sail accepts Zcb, Zimop and
     `slli.uw`, which the user model rejects.
   - That is a design choice of the user model, not a bug. Only the forward direction is proven.

4. **FP needs the patched Sail** (see Building). This is a defect of the Sail→Lean output, not a
   missing proof.

5. **Scope limits:**
   - other privilege modes, virtual memory, interrupts and MMIO devices are excluded by the
     assumptions above;
   - CSRs other than `fflags`/`frm`/`fcsr` always fail in the user model, and the proof only
     covers that failing case.

## Findings

- **User model (`RISCV/User/`):** no bugs found.
- **Sail→Lean translation:**
  - `Defs.flen = 8` instead of 64, an operator-precedence bug. Fixed by `--fix-flen`.
  - `amo_encoding_valid`: the odd-register check is placed outside the `||` that should skip it,
    so it runs for every AMO. Harmless only because `amocas_odd_register_reserved_behavior` is
    `AMOCAS_Illegal`; with `AMOCAS_Fatal`, every AMO with an odd `rd`/`rs2` would fail to decode.
- **riscv-lean:**
  - `zbb_rori_eq` only covers 5-bit shift amounts.
  - `deaxiomatize_sail.py` clashes with SoftFloat without `--shared`.
- **Sail behaviour worth knowing:** Sail fetches 4 bytes at a 4-aligned pc even for compressed
  instructions, so `FetchOk` requires all 4 bytes to be accessible.

## Proof-engineering notes

- `simp` on `ext_decode` hits `maxRecDepth`. Use the head-stepping tactics in `Decode`
  (`sail_decode`); `currentlyEnabled` is well-founded recursion, so rewrite it with `ce_eq`.
- `execute` unfolds with `delta execute; dsimp only`. Sail's `instruction` definitions are
  `noncomputable`.
- `s.read16 a ++ s.read16 b = lit#32` elaborates with a width coercion; state facts about the
  16-bit halves instead.
- Copies of Sail definitions (`loopStep`) must use explicit `bind`: do-notation creates join
  points that are not definitionally equal.
- Macros that bind names need `set_option hygiene false in` placed before the docstring.
