/-
  Axiom-footprint audit for the base RV32IM library — CI gate (compile-to-check).

  Mirrors `VmExtensions/Audit.lean` for the 45 instruction-level equivalence
  theorems in `OpenvmFv/Equivalence/Equivalence.lean`. At elaboration time it
  kernel-collects the transitive axiom footprint of every gated theorem via
  `Lean.collectAxioms` (including external dependencies such as `LeanRV` and
  `LeanZKCircuit` that are not scanned by `scripts/check_hygiene.py`) and FAILS
  ELABORATION if any theorem depends on an axiom outside the permitted classical
  allowlist (`propext`, `Classical.choice`, `Quot.sound`) — notably `sorryAx`,
  `Lean.ofReduceBool`, or `Lean.trustCompiler`.

  CI runs `lake build OpenvmFv.Audit`.
-/
import Lean
import OpenvmFv.Equivalence.Equivalence

open Lean Elab Command

namespace OpenvmFv.Audit

/-- Axioms a certified proof may depend on: the three standard classical-logic
    axioms and nothing else. Any other axiom — notably `sorryAx`,
    `Lean.ofReduceBool`, `Lean.trustCompiler` — is a gate failure. -/
def permittedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- `#audit_axioms t₁, t₂, …` collects each theorem's transitive axiom
    footprint and throws (failing the build) if any theorem depends on an axiom
    outside `permittedAxioms`. On success it logs each theorem's exact
    footprint so the audit is visible in the build log. -/
syntax (name := auditAxiomsCmd) "#audit_axioms " ident,+ : command

@[command_elab auditAxiomsCmd]
def elabAuditAxioms : CommandElab := fun stx => do
  match stx with
  | `(#audit_axioms $ids,*) => do
    let mut failures : Array (Name × Array Name) := #[]
    for id in ids.getElems do
      let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let axs ← collectAxioms name
      let bad := axs.filter (fun a => !permittedAxioms.contains a)
      if bad.isEmpty then
        logInfo m!"✓ {name} — axioms: {axs.toList}"
      else
        failures := failures.push (name, bad)
    unless failures.isEmpty do
      let details := failures.toList.map fun (n, b) => m!"  • {n}: forbidden {b.toList}"
      throwError m!"AXIOM AUDIT FAILED — gated theorem(s) depend on non-permitted axioms:\n\
        {MessageData.joinSep details "\n"}\n\
        Permitted allowlist: {permittedAxioms}\n\
        (sorryAx ⇒ open hole; Lean.ofReduceBool/trustCompiler ⇒ compiled decide.)"
  | _ => throwUnsupportedSyntax

/-! ## Gated RV32IM instruction-level equivalence theorems (45 opcodes) -/

-- AUIPC, JALR, JAL, LUI
#audit_axioms
  RV32IM.Equivalence.equiv_AUIPC,
  RV32IM.Equivalence.equiv_JALR,
  RV32IM.Equivalence.equiv_JAL,
  RV32IM.Equivalence.equiv_LUI

-- Base ALU (R-type & I-type)
#audit_axioms
  RV32IM.Equivalence.equiv_ADD,
  RV32IM.Equivalence.equiv_ADDI,
  RV32IM.Equivalence.equiv_SUB,
  RV32IM.Equivalence.equiv_XOR,
  RV32IM.Equivalence.equiv_XORI,
  RV32IM.Equivalence.equiv_OR,
  RV32IM.Equivalence.equiv_ORI,
  RV32IM.Equivalence.equiv_AND,
  RV32IM.Equivalence.equiv_ANDI

-- Branches (BEQ, BNE, BLT, BLTU, BGE, BGEU)
#audit_axioms
  RV32IM.Equivalence.equiv_BEQ,
  RV32IM.Equivalence.equiv_BNE,
  RV32IM.Equivalence.equiv_BLT,
  RV32IM.Equivalence.equiv_BLTU,
  RV32IM.Equivalence.equiv_BGE,
  RV32IM.Equivalence.equiv_BGEU

-- Less-Than & Shifts (SLT, SLTI, SLTU, SLTIU, SLL, SLLI, SRL, SRLI, SRA, SRAI)
#audit_axioms
  RV32IM.Equivalence.equiv_SLT,
  RV32IM.Equivalence.equiv_SLTI,
  RV32IM.Equivalence.equiv_SLTU,
  RV32IM.Equivalence.equiv_SLTIU,
  RV32IM.Equivalence.equiv_SLL,
  RV32IM.Equivalence.equiv_SLLI,
  RV32IM.Equivalence.equiv_SRL,
  RV32IM.Equivalence.equiv_SRLI,
  RV32IM.Equivalence.equiv_SRA,
  RV32IM.Equivalence.equiv_SRAI

-- RV32M Multiply & Divide/Remainder (MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU)
#audit_axioms
  RV32IM.Equivalence.equiv_MUL,
  RV32IM.Equivalence.equiv_MULH,
  RV32IM.Equivalence.equiv_MULHSU,
  RV32IM.Equivalence.equiv_MULHU,
  RV32IM.Equivalence.equiv_DIV,
  RV32IM.Equivalence.equiv_DIVU,
  RV32IM.Equivalence.equiv_REM,
  RV32IM.Equivalence.equiv_REMU

-- Loads & Stores (LOADB, LOADH, LOADW, LOADBU, LOADHU, STOREW, STOREH, STOREB)
#audit_axioms
  RV32IM.Equivalence.equiv_LOADB,
  RV32IM.Equivalence.equiv_LOADH,
  RV32IM.Equivalence.equiv_LOADW,
  RV32IM.Equivalence.equiv_LOADBU,
  RV32IM.Equivalence.equiv_LOADHU,
  RV32IM.Equivalence.equiv_STOREW,
  RV32IM.Equivalence.equiv_STOREH,
  RV32IM.Equivalence.equiv_STOREB

end OpenvmFv.Audit
