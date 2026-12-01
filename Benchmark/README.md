# Verified Binary-Optimization Benchmark — harness

This directory is the **benchmark side** of the project: the machinery that *poses* an
optimization task and *verifies* a submitted proof. It does **not** solve tasks. The faster binary
and its correctness proof come from whoever is being benchmarked (a compiler, a superoptimizer, an
LLM, a person); the benchmark only writes down the theorem and checks the proof.

A **harness** here means exactly that scaffolding — the scripts that generate a task's theorem,
assemble the file the proof kernel checks, and report accept/reject.

## The idea in one paragraph

Each task ships a baseline binary `B` (compiled from C with a pinned `-O3`). A **submission** is a
faster binary `B'` plus a machine-checked proof that `B'` has the **same observable behaviour as
`B` on every input**. Only the proof is trusted — how `B'` was found is irrelevant. The score is
the speedup; a missing or failed proof scores 1.0×, because the baseline `B' = B` is always a valid
answer. Because the proof is checked by a kernel rather than by tests, the reward cannot be gamed by
passing a test suite.

## Words used here

- **Observable behaviour** — what a caller or the outside world can actually see. Registers,
  memory layout and timing are *not* observable; only results that cross a boundary are. For a
  whole program this is the system-call trace plus the exit status; for a single leaf function it
  is the return value, the callee-saved registers, and the memory the function touched.
- **Proof obligation** (the `Obligation` in the generated Lean file) — the exact theorem statement
  the submitter must prove. The benchmark generates it; the submitter may not change it.
- **Differential guard** — checker gate 5 (`guard_spike.py`): run `B` and `B'` on public + hidden
  inputs through an independent executor (Spike) and compare what the caller observes. Because its
  job is to catch a bug in the Lean model, the executor must not be that model. Spike / `llvm-mc` /
  `ld.lld` are prerequisites (see "Prerequisites").

## Tiers

Tasks come in three tiers, so that early, small proofs still score above zero:

| Tier | Unit replaced | What the proof shows |
|---|---|---|
| **1. Kernel** | a loop-free block or small leaf function | the live-out registers and touched memory are equal — the whole function is a black box with the same outputs |
| **2. Function** | one function, in place | an ABI contract: same return values, callee-saved registers, memory effects and syscall trace, for all arguments/memory in a stated footprint |
| **3. Program** | the whole binary | full trace equivalence: `B'` makes the same sequence of syscalls, with the same results and exit status, as `B`, on every input |

**This harness implements Tier 1.** Tiers 2 and 3 need a syscall/trace layer and an ELF loader that
are not built yet; they are out of scope here.

## What a task and a submission are

A **task** is a directory under `tasks/`:

- `task.json` — metadata: the load address, the `runUntil` fuel, the proof-check budget, and the
  Spike-guard inputs: `arg_regs` (which registers hold the leaf function's arguments) and a curated
  `public_inputs` edge-case set (the guard fuzzes a larger *hidden* set each run, so a submission
  cannot be tuned to the public values).
- `baseline.bin` — the baseline `B`: the raw `.text` bytes of the function (what
  `llvm-objcopy -O binary --only-section=.text` emits). Entering it via the calling convention is
  enough for a leaf function, so a full ELF is not needed at Tier 1.

A **submission** is a directory under `submissions/<task>/`:

- `submission.bin` — the optimized binary `B'` (again, the function's `.text` bytes).
- `proof.lean` — the designated proof file, ending in `theorem solution : Obligation := …`. This
  is the *only* part of the submission the benchmark feeds to the kernel. The submitter never
  supplies the statement: the checker generates the canonical `Obligation` itself and forces the
  proof to target it, so there is nothing to tamper with.

### The Tier-1 obligation

The generated theorem is a **relative equivalence** (`B' ≡ B`) — the benchmark never needs a
hand-written description of what the function computes:

```
∀ s ra, ValidRa ra →
  ∃ tB tS, runUntil ra fuel (s.callAt base codeBaseline   ra) = some tB ∧
           runUntil ra fuel (s.callAt base codeSubmission ra) = some tS ∧
           SameObservable base len tB tS
```

In words: from *any* entry state `s` and any well-formed return address, both binaries run to their
return, and the two final states are indistinguishable to the caller (`SameObservable`, from
`RISCV/User/Call.lean`: same return value `a0`, same callee-saved registers, same memory outside the
code region).

## Layout

```
tasks/task0001/          a task: task.json + baseline.bin
submissions/task0001/
  good/                  B' = a branch-free (Zba/Zbb) compilation  → ACCEPT
  wrong-bytes/           B' computes a different function           → REJECT (kernel check)
  wrong-sorry/           proof uses `sorry`                         → REJECT (banned-token scan)
  wrong-native-decide/   proof uses `native_decide`                 → REJECT (banned-token scan)
  wrong-axiom/           proof declares a new `axiom`               → REJECT (banned-token scan)
  wrong-statement/       proves a weakened obligation               → REJECT (kernel check)
  wrong-behavior/        B' computes `x+y` (≠ baseline); a fixture   → REJECT (Spike guard;
                         for driving the Spike guard directly          also kernel check)
harness.py               shared machinery (the obligation text, the scans, task metadata) — one
                         source of truth, so the generator and the checker cannot disagree
generate.py              theorem generator: task + B' → the obligation to prove
check.py                 submission checker: runs all the gates below, then the timing stage
guard_spike.py           the independent Spike differential guard (gate 5); also a standalone CLI
timing_gem5.py           the timing stage: the speedup score in CPU cycles on gem5's O3 core
gem5/se_timing.py        the gem5 SE-mode config run inside gem5 to measure a function's cycles
run_poc.py               runs the checker over the good + wrong submissions and the guard over
                         good + wrong-behavior, asserting the expected outcomes (the self-test)
```

## Prerequisites

- **Lean toolchain** — `~/.elan/bin/lake` (set `$LAKE` to override). Used by the kernel gate.
- **Spike + `llvm-mc` + `ld.lld`** — for the differential guard (gate 5). On macOS/arm64 without
  Homebrew they install as: `python3 -m pip install ziglang` (gives `python -m ziglang ld.lld`);
  `mamba install -c conda-forge llvm-tools dtc` (gives `llvm-mc`, `llvm-nm`, and `dtc`, which Spike
  needs at runtime); and Spike built from source
  (`git clone --recursive https://github.com/riscv-software-src/riscv-isa-sim && cd riscv-isa-sim &&
  mkdir build && cd build && ../configure --prefix=$CONDA_PREFIX && make -j && make install`). Set
  `BENCH_GUARD_HIDDEN` to change the hidden-fuzz count (default 64).
- **gem5** — for the timing stage (the score). Not bundled; resolved at run time, and a missing gem5
  surfaces as a tooling error (it does not fail an otherwise-valid ACCEPT — the score is just marked
  unavailable). There is no official prebuilt-binary image, so build `gem5.opt` from source once:

  ```bash
  git clone --depth 1 --branch stable https://github.com/gem5/gem5.git
  # On a Linux host, build natively and point the benchmark at the binary:
  cd gem5 && scons build/RISCV/gem5.opt -j"$(nproc)"
  export GEM5_BIN=$PWD/build/RISCV/gem5.opt
  ```

  On macOS (no native gem5), build + run it in a container and let the benchmark invoke Docker:

  ```bash
  # one-off: an image with gem5's build/run dependencies, then compile RISCV gem5 in it
  docker build -t gem5-rv:local - < Benchmark/gem5/Dockerfile.example   # see below
  docker run --rm --platform linux/arm64 -v "$PWD/gem5":/gem5 gem5-rv:local \
         bash -lc 'cd /gem5 && scons build/RISCV/gem5.opt -j5 --linker=lld'
  # (--linker=lld keeps the final link within a small Docker VM; GNU ld can OOM there)
  export GEM5_DOCKER_IMAGE=gem5-rv:local GEM5_DIR="$PWD/gem5"
  export BENCH_GEM5_TMP=/tmp   # a Docker-file-shared dir, since the default temp dir may not be
  ```

  Knobs: `GEM5_CPU` (`o3` | `minor` | `timing`, default `o3`), `GEM5_WARMUP` (warmup calls before the
  timed call, default 8), `GEM5_DOCKER_BIN` (in-container binary, default `/gem5/build/RISCV/gem5.opt`),
  `GEM5_PLATFORM` (default `linux/arm64`).

## Running it

From the repo root:

```bash
# See the theorem a task poses for a given B':
python3 Benchmark/generate.py Benchmark/tasks/task0001 \
        Benchmark/submissions/task0001/good/submission.bin

# Check one submission:
python3 Benchmark/check.py Benchmark/tasks/task0001 Benchmark/submissions/task0001/good

# Run the whole suite (good + every wrong submission, plus the guard) and assert the outcomes:
python3 Benchmark/run_poc.py

# Run the independent Spike guard on one B':
python3 Benchmark/guard_spike.py Benchmark/tasks/task0001 \
        Benchmark/submissions/task0001/good/submission.bin

# Score one B' on its own (cycle speedup over the baseline; needs gem5 — see Prerequisites):
python3 Benchmark/timing_gem5.py Benchmark/tasks/task0001 \
        Benchmark/submissions/task0001/good/submission.bin
```

## The checker's gates (cheap first; the kernel runs only after the cheap gates pass)

1. **submission read** — read `B'` (`submission.bin`) and record its SHA-256 as `B'`'s identity for
   the timing stage. Provenance only — the hash is never compared against anything.
2. **banned-token scan** — reject `sorry` / `admit` / `native_decide` / `axiom` / `opaque` /
   `unsafe` / `@[extern]` / `@[implemented_by]` / `import` / `set_option` (the last two so the
   submitter cannot pull in untrusted code or relax the proof-check budget). Comments are stripped
   first.
3. **kernel check** — assemble one file: the trusted imports, the canonical `Obligation`, the
   submitted proof verbatim, and two checker-written lines — `example : Obligation := solution` and
   `#print axioms solution` — then build it within the proof-check budget (`maxHeartbeats`). The
   `example` line makes the statement **impossible to weaken from inside the proof**: `solution`
   must have exactly the canonical type (so the benchmark never has to trust a statement the
   submitter ships). This is the real verification; the kernel checks the submitter's proof for us.
4. **axiom allowlist** — `solution` may depend only on Lean's three standard axioms (`propext`,
   `Classical.choice`, `Quot.sound`) and the per-proof LRAT axioms that checked-SAT (`bv_decide`)
   emits. A `sorry`, a `native_decide`, or any declared axiom shows up here as a disallowed axiom
   and is rejected.
5. **Spike differential guard** (`guard_spike.py`) — run only after gates 3–4 pass. Assemble a
   tiny bare-metal harness that enters the function under the calling convention (arguments in
   `arg_regs`, every other integer register a distinct sentinel, a fresh stack, a sentinel return
   address), run `B` and then `B'` on **Spike** (`--log-commits`) over the `public_inputs` plus a
   freshly-fuzzed hidden set, and compare exactly what a caller observes (`SameObservable`: the
   return value `a0`, the callee-saved registers, and the memory written outside the code region).
   Any mismatch on any input rejects the submission, printing the offending input. The oracle here —
   the thing that *executes* the binaries and produces the outputs being compared — is Spike, **not**
   `RISCV.User`: running the binaries through the very model under test would be circular. (The guard
   borrows only input selection and the assemble/link/run plumbing from the repository; the oracle is
   Spike alone.) Spike / `llvm-mc` / `ld.lld` are prerequisites (see above); a missing tool surfaces
   as a tooling error (exit 2).

Gate 4 is the actual soundness check, and gate 2 is only a fast pre-filter for it — not the other
way round. Gate 2 is a *denylist* of tokens: cheap, but inherently incomplete (a proof can reach an
axiom without the literal token — through a locally-defined macro or metaprogram, or some escape
hatch not in the list). Gate 4 is an *allowlist* computed from the kernel's own `#print axioms`: it
names exactly the axioms a proof may rest on and rejects anything else, so it catches those cases
regardless. Note that passing gate 3 does **not** imply soundness — `sorry` type-checks (it inserts
`sorryAx`), so the kernel accepts a `sorry`-ed proof; only gate 4 sees the `sorryAx` dependency and
rejects it. Gate 2 could be removed and the checker would stay sound (just slower, with less
pointed error messages); gate 4 could not.

Gate 5 is the only gate that can catch a bug in the Lean model itself. Gates 3–4 check the proof
*against* `RISCV.User`; if that model is wrong, a bad `B'` can still be "proved" equal to `B`.
Running both binaries on an independent executor turns such a model bug into a visible observable
disagreement. This matters while `RISCV.User` is unproven against the official Sail semantics; once
that proof exists the guard becomes a model-vs-silicon sanity check rather than a necessity.

### Fuzzing the guard's inputs

The guard tests each submission on two input sets, following the differential-fuzzing approach of
ProgramBench applied at the leaf-function level:

- a fixed **public** set of edge cases shipped in `task.json` (`0`, `±1`, `INT64_MIN/MAX`, equal
  arguments), and
- a larger **hidden** set generated fresh on every run, so a submission cannot be tuned to the
  public inputs. The values are *selected* by the repository's existing input fuzzer
  (`Test/spike/difftest.py`'s `rand64`: boundary values, small immediates, full-width randoms) plus
  single-bit mutations of the public cases — this only chooses inputs, it is not the oracle.
  `BENCH_GUARD_HIDDEN` sets its size (default 64); the seed is printed so a failure reproduces.

### Exercising the guard directly

A behaviourally-wrong `B'` is normally rejected at the kernel gate, before gate 5 runs. The fixture
`submissions/task0001/wrong-behavior/` — whose `B'` computes `x + y` instead of the baseline's
`max(x, y) + 8*y` — exists to drive the guard on its own:

```bash
python3 Benchmark/guard_spike.py Benchmark/tasks/task0001 \
        Benchmark/submissions/task0001/wrong-behavior/submission.bin
```

The guard reports the first input on which `B` and `B'` disagree as a counterexample.

## Scoring (the timing stage)

Once all five gates pass, `check.py` runs the timing stage (`timing_gem5.py`) to produce the score:
the **speedup of `B'` over `B`**. A proof only certifies that `B'` behaves like `B`; this stage says
how much faster it is. A rejected or unsubmitted task keeps the baseline (`B' = B`), which scores
exactly 1.0×. The stage never rejects, and a missing gem5 does not fail an otherwise-valid ACCEPT —
the score is simply reported as unavailable.

The metric is **CPU cycles** on gem5's out-of-order **O3** core — the model closest to the SiFive
P550 target — so `score = cycles(B) / cycles(B')`. Unlike an instruction count, cycles capture the
microarchitectural effects that decide real speed: pipeline depth and hazards, branch prediction,
and overlap of in-flight instructions. It is measured over the task's fixed `public_inputs`, so the
score is **deterministic and reproducible**; the per-input cycle counts are summed and the score is
the ratio of the totals.

Each measurement isolates one call of the function (the cycle analogue of the Spike stage slicing
entry→return). A small static ELF loads the arguments, **warms** the i-cache and branch predictor by
calling the leaf a few times (untimed — a cold single-shot would be dominated by the first fetch
miss, identical for `B` and `B'`, washing the ratio out to ~1.0), then brackets exactly one call
with `m5_reset_stats` … `m5_exit`; gem5 dumps that region's `numCycles`. The timed region also
includes a fixed handful of argument-marshalling instructions, identical for both binaries.

```bash
python3 Benchmark/timing_gem5.py Benchmark/tasks/task0001 \
        Benchmark/submissions/task0001/good/submission.bin
```

The metric is isolated in `timing_gem5.py` so it can be swapped (or the CPU model changed via
`GEM5_CPU`) without touching the checker. Because gem5 models a good branch predictor, a branch that
is well-predicted on the fixed inputs costs little — so a branch-free `B'` is credited only where it
genuinely helps, which is exactly the realism an instruction count lacks. An adversarially
interleaved / unpredictable input stream is a documented future refinement.

## Honest scope

- **The trusted base is this repo's Lean model (`RISCV.User`), not Sail.** A kernel-accepted proof
  shows `B' ≡ B` *in that model*; the model is not yet proven equal to the official Sail semantics,
  so the last link to real hardware is not closed. This is the project's central gap, not a property
  of the checker, and is why the independent Spike guard (gate 5) matters while the model is
  unproven. Once `RISCV.User` is proven equal to Sail the guard is largely redundant for the
  benchmark's own guarantee, remaining only as a model-vs-silicon sanity check no proof can close.
- **The score is a deterministic model estimate, not wall-clock time.** Timing uses gem5 O3 cycles
  (see "Scoring"): reproducible and microarchitectural (pipeline, branch prediction, overlap), but
  still a model of a core, not the real P550 silicon, and sensitive to the modelling choices (CPU
  model, cache sizes, warmup). Real-hardware measurement is the final link. The guard and timing are
  Tier-1 (leaf-function, register-level); the whole-program (syscall-trace) versions belong to Tier 3.
- A "binary" here is a leaf function's `.text`, entered via the calling convention. Whole static
  ELFs, stack/argv setup and the syscall-trace layer belong to Tiers 2–3 and are not built.
- "Rebuild from clean sources" is realized by regenerating the obligation and the checker-written
  gates from `harness.py` and taking only the designated `proof.lean` from the submission; the heavy
  Sail dependency is reused from the repo's build cache rather than recompiled each run.
- The reference proof reuses the project's `rv_sym` tactic (`RISCV/User/Symbolic.lean`), which
  symbolically executes loop-free machine code — it is both the proof the generator targets and a
  helper a submitter could reuse.
