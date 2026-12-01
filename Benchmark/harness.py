"""Shared helpers for the benchmark harness (theorem generator + checker).

This module is the single source of truth for *what a Tier-1 task's theorem is*. Both
``generate.py`` (which writes the proof obligation for a submitter to prove) and ``check.py``
(which regenerates the obligation canonically and verifies a submission against it) call
``gen_obligation`` here, so the statement the submitter sees and the statement the checker
accepts are produced by the exact same code — there is no second place a mismatch could hide.

Nothing in this file proves anything. Generating a theorem is writing down a statement;
checking a proof is running Lean's kernel on the submitter's proof (see ``check.py``). All the
hard proving is the submitter's job, never the benchmark's.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, field
from pathlib import Path


# --- the trusted axiom allowlist -------------------------------------------------------
# A proof may depend only on Lean's three standard axioms plus bv_decide's per-proof LRAT
# checker axioms (spec-allowed: bv_decide is checked SAT). Anything else — sorryAx,
# Lean.ofReduceBool (native_decide), or an axiom the submitter declared — is rejected.
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_AXIOM_RE = re.compile(r"\.bv_decide\.ax")

# --- banned constructs in a submitted proof file ---------------------------------------
# Textual pre-filter (cheap, runs before the kernel). The axiom allowlist is the real
# backstop for sorry/native_decide/declared axioms; this just rejects them faster and
# also catches escape hatches the kernel would not flag as axioms.
BANNED_TOKENS = [
    "sorry", "admit", "sorryAx",            # unfinished proofs
    "native_decide", "ofReduceBool",        # unchecked native evaluation
    "axiom", "opaque",                      # new assumptions
    "unsafe", "@[extern", "@[implemented_by",  # compiler escape hatches
    "import",                               # all imports come from the trusted header
    "set_option",                           # submitter must not relax the proof-check budget
]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256(Path(path).read_bytes())


def fmt_bytes(bs: bytes) -> str:
    """Format raw bytes as a Lean ``List (BitVec 8)`` literal, 12 per line."""
    hexs = [f"0x{b:02x}" for b in bs]
    lines = [", ".join(hexs[i:i + 12]) for i in range(0, len(hexs), 12)]
    return "[" + ",\n   ".join(lines) + "]"


@dataclass
class Task:
    id: str
    tier: int
    description: str
    namespace: str
    base: int          # load address of both binaries
    fuel: int          # runUntil fuel the obligation (and proof) must work within
    heartbeat_budget: int
    baseline: bytes    # the .text of the baseline binary B
    dir: Path
    # --- Spike differential guard (post-proof) metadata ---
    # Which registers hold the leaf function's arguments (psABI names or numbers), in order.
    arg_regs: list = field(default_factory=list)
    # A curated public edge-case input set (one row of argument values per `arg_regs`). The guard
    # fuzzes a larger *hidden* set each run, so a submission cannot be tuned to these.
    public_inputs: list = field(default_factory=list)

    @property
    def base_hex(self) -> str:
        return f"0x{self.base:x}"


def load_task(task_dir: str | Path) -> Task:
    task_dir = Path(task_dir)
    meta = json.loads((task_dir / "task.json").read_text())
    baseline = (task_dir / meta["baseline"]).read_bytes()
    return Task(
        id=meta["id"],
        tier=meta["tier"],
        description=meta["description"],
        namespace=meta["namespace"],
        base=int(str(meta["base"]), 0),
        fuel=meta["fuel"],
        heartbeat_budget=meta["heartbeat_budget"],
        baseline=baseline,
        dir=task_dir,
        arg_regs=meta.get("arg_regs", []),
        public_inputs=meta.get("public_inputs", []),
    )


def gen_obligation(task: Task, submission: bytes) -> str:
    """The canonical Tier-1 proof obligation for ``task`` with submitted binary ``submission``.

    Tier 1 (kernels): the baseline ``B`` and the submission ``B'`` are *observationally
    indistinguishable to any caller* — called from the same arbitrary state ``s`` with any valid
    return address, both run to their return within ``fuel`` steps and leave the same return value
    (``a0``), the same callee-saved registers, and the same memory outside the code region
    (``SameObservable``). This is a *relative* equivalence (``B' ≡ B``); the benchmark never needs
    a hand-written spec of what the function "should" compute.

    This text is deterministic in (task metadata, baseline bytes, submission bytes): the checker
    regenerates it from its own sources and injects it, so the submitter never supplies the
    statement and the proof is always checked against exactly this `Obligation`.
    """
    maxlen = max(len(task.baseline), len(submission))
    ns = task.namespace
    return f"""namespace {ns}
open RV64.User

/-- Load address shared by the baseline and the submission. -/
def base : BitVec 64 := {task.base_hex}

/-- Baseline binary `B` (the `.text` the task ships). -/
def codeBaseline : List (BitVec 8) :=
  {fmt_bytes(task.baseline)}

/-- Submitted binary `B'`. -/
def codeSubmission : List (BitVec 8) :=
  {fmt_bytes(submission)}

/-- The return address is well-formed: 2-byte aligned (RISC-V instruction alignment) and past the
code region of both binaries, so returning to it cannot land inside loaded code. -/
def ValidRa (ra : BitVec 64) : Prop := ra &&& 1 = 0 ∧ {maxlen} ≤ (ra - base).toNat

/-- **Tier-1 proof obligation.** For every entry state and every valid return address, both
binaries run to the return and a caller cannot tell them apart. -/
def Obligation : Prop :=
  ∀ (s : State) (ra : BitVec 64), ValidRa ra →
    ∃ tBaseline tSubmission,
      runUntil ra {task.fuel} (s.callAt base codeBaseline ra) = some tBaseline ∧
      runUntil ra {task.fuel} (s.callAt base codeSubmission ra) = some tSubmission ∧
      SameObservable base {maxlen} tBaseline tSubmission

end {ns}
"""


def gen_check_file(task: Task, submission: bytes, proof_src: str) -> str:
    """Assemble the file the kernel checks: trusted header + canonical obligation + the submitter's
    proof (verbatim, the only part that comes from the submission) + the checker's statement and
    axiom gates. The submitter supplies *only* ``proof_src``; the obligation and the gates are ours,
    so the statement cannot be weakened from inside the proof file."""
    ns = task.namespace
    return f"""import RISCV.User.Symbolic

-- Proof-check budget (the submitter cannot raise this: `set_option` is a banned token).
set_option maxHeartbeats {task.heartbeat_budget}
set_option linter.unusedSimpArgs false

-- ===== canonical obligation (benchmark-generated, trusted) =====
{gen_obligation(task, submission)}
-- ===== submitted proof (the only part from the submission) =====
{proof_src.rstrip()}

-- ===== statement + axiom gates (benchmark-written, trusted) =====
-- Forces `solution` to prove *exactly* the canonical `Obligation` (no weaker statement).
example : {ns}.Obligation := {ns}.solution
#print axioms {ns}.solution
"""


_LINE_COMMENT = re.compile(r"--.*")
_BLOCK_COMMENT = re.compile(r"/-.*?-/", re.DOTALL)


def strip_comments(src: str) -> str:
    return _LINE_COMMENT.sub("", _BLOCK_COMMENT.sub("", src))


def scan_banned(proof_src: str) -> list[str]:
    """Return the banned tokens present in the proof (comments stripped first)."""
    body = strip_comments(proof_src)
    found = []
    for tok in BANNED_TOKENS:
        # word-ish boundary so e.g. `axiom` does not match inside an identifier
        pat = re.escape(tok)
        if not tok[0].isalpha():
            if tok in body:
                found.append(tok)
        elif re.search(rf"(?<![\w.]){pat}(?![\w])", body):
            found.append(tok)
    return found


def parse_axioms(print_axioms_output: str) -> list[str]:
    """Parse the names from a `#print axioms` message."""
    if "does not depend on any axioms" in print_axioms_output:
        return []
    m = re.search(r"depends on axioms:\s*\[(.*?)\]", print_axioms_output, re.DOTALL)
    if not m:
        return []
    return [a.strip() for a in m.group(1).split(",") if a.strip()]


def disallowed_axioms(axioms: list[str]) -> list[str]:
    return [a for a in axioms
            if a not in ALLOWED_AXIOMS and not ALLOWED_AXIOM_RE.search(a)]
