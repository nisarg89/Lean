import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeThreeWireTotalRAM
import Mathlib.Tactic

/-!
# Total guarded gate-field dispatch after a valid tag

A zero kind selects two bounded fields. Either nonzero public kind
selects three. Each branch is total on Boolean source suffixes and
preserves invalidity if any field rejects. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateRecordBranchesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateRecordProgram
open CircuitSafeWireIndexRAM
open CircuitSafeTwoWireTotalRAM
open CircuitSafeThreeWireTotalRAM
open LiteralBitEmitterRAM

/-- The fixed post-tag branch of the complete gate-record reader. -/
def safeFieldDispatch : Com :=
  .ite (.eq (.var "input.valid") (.lit 1))
    (.ite (.eq (.var "gate.kind") (.lit 0))
      readSafeTwoWireFields
      readSafeThreeWireFields)
    .skip

/-- `00` reads exactly two bounded fields whenever the branch
succeeds. -/
theorem safeFieldDispatch_zero_total
    (B n cap : ℕ) (bits : List Bool)
    (hB : 2 < B)
    (hnB : n < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hinputB : bits.length + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "gate.kind" = 0 ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      safeFieldDispatch
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.kind" = 0 ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ u v tail,
            decodePureTwoWirePrefix n bits =
              some ((u, v), tail) ∧
            τ.vars "input.valid" = 1 ∧
            τ.vars "gate.u" = u.val ∧
            τ.vars "gate.v" = v.val ∧
            τ.inp = bitWords tail) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (1000 * (bits.length + 1) + 1280) := by
  intro σ ⟨hn, hkind, hin,
    hremaining, hcap, hvalid,
    hbounded⟩
  obtain ⟨τ, hrFields, hnτ,
    hcapτ, hremainingτ,
    hresultτ, hboundedτ,
    houtτ⟩ :=
    (readSafeTwoWireFields_total
      B n cap bits hB hnB
      hcapPos hwidth hinputB) σ
      ⟨hn, hin, hremaining,
       hcap, hvalid, hbounded⟩
  have houter :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B σ =
          some true := by
    simpa [hvalid] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "input.valid")
          (by simpa only [hvalid]
            using (show 1 < B by omega)))
        (evalB_lit
          (by omega : 1 < B)))
  have hinner :
      (Cond.eq (.var "gate.kind")
        (.lit 0)).evalB B σ =
          some true := by
    simpa [hkind] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "gate.kind")
          (by simpa only [hkind]
            using (show 0 < B by omega)))
        (evalB_lit
          (by omega : 0 < B)))
  have hrInner : Run B
      (.ite (.eq (.var "gate.kind")
          (.lit 0))
        readSafeTwoWireFields
        readSafeThreeWireFields)
      σ τ
      (1000 * (bits.length + 1) +
        1240) :=
    (Run.ite_true
      (d := readSafeThreeWireFields)
      hinner hrFields).mono
        (by norm_num [Cond.size, Expr.size] <;> omega)
  have hrOuter : Run B safeFieldDispatch
      σ τ
      (1000 * (bits.length + 1) +
        1280) := by
    simpa [safeFieldDispatch] using
      (Run.ite_true
        (d := (.skip : Com))
        houter hrInner).mono
          (by norm_num [Cond.size, Expr.size] <;> omega)
  have hkindτ :
      τ.vars "gate.kind" = 0 := by
    rw [hrFields.frame_var "gate.kind"
      (by decide)]
    exact hkind
  exact ⟨τ, hrOuter, hnτ,
    hkindτ, hcapτ, hremainingτ,
    hresultτ, hboundedτ, houtτ⟩

/-- Kind one or two reads exactly three bounded fields whenever the
branch succeeds. -/
theorem safeFieldDispatch_nonzero_total
    (B n cap k : ℕ) (bits : List Bool)
    (hB : 2 < B)
    (hnB : n < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hkB : k < B)
    (hk : k ≠ 0)
    (hinputB : bits.length + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "gate.kind" = k ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      safeFieldDispatch
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.kind" = k ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ u v w tail,
            decodePureThreeWirePrefix n bits =
              some ((u, v, w), tail) ∧
            τ.vars "input.valid" = 1 ∧
            τ.vars "gate.u" = u.val ∧
            τ.vars "gate.v" = v.val ∧
            τ.vars "gate.w" = w.val ∧
            τ.inp = bitWords tail) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (2000 * (bits.length + 1) + 2080) := by
  intro σ ⟨hn, hkind, hin,
    hremaining, hcap, hvalid,
    hbounded⟩
  obtain ⟨τ, hrFields, hnτ,
    hcapτ, hremainingτ,
    hresultτ, hboundedτ,
    houtτ⟩ :=
    (readSafeThreeWireFields_total
      B n cap bits hB hnB
      hcapPos hwidth hinputB) σ
      ⟨hn, hin, hremaining,
       hcap, hvalid, hbounded⟩
  have houter :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B σ =
          some true := by
    simpa [hvalid] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "input.valid")
          (by simpa only [hvalid]
            using (show 1 < B by omega)))
        (evalB_lit
          (by omega : 1 < B)))
  have hinner :
      (Cond.eq (.var "gate.kind")
        (.lit 0)).evalB B σ =
          some false := by
    simpa [hkind, hk] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "gate.kind")
          (by simpa only [hkind]
            using hkB))
        (evalB_lit
          (by omega : 0 < B)))
  have hrInner : Run B
      (.ite (.eq (.var "gate.kind")
          (.lit 0))
        readSafeTwoWireFields
        readSafeThreeWireFields)
      σ τ
      (2000 * (bits.length + 1) +
        2040) :=
    (Run.ite_false
      (c := readSafeTwoWireFields)
      hinner hrFields).mono
        (by norm_num [Cond.size, Expr.size] <;> omega)
  have hrOuter : Run B safeFieldDispatch
      σ τ
      (2000 * (bits.length + 1) +
        2080) := by
    simpa [safeFieldDispatch] using
      (Run.ite_true
        (d := (.skip : Com))
        houter hrInner).mono
          (by norm_num [Cond.size, Expr.size] <;> omega)
  have hkindτ :
      τ.vars "gate.kind" = k := by
    rw [hrFields.frame_var "gate.kind"
      (by decide)]
    exact hkind
  exact ⟨τ, hrOuter, hnτ,
    hkindτ, hcapτ, hremainingτ,
    hresultτ, hboundedτ, houtτ⟩

end CircuitSafeGateRecordBranchesRAM
end FairDivision.FE.Hardness
