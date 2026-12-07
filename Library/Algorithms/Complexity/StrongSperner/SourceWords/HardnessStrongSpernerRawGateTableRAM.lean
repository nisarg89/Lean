import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateRecordRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateWordPrefix
import Lax808846Proofs.Reasoning

/-!
# Physical traversal of the public StrongSperner Boolean gate table

This fixed command parses each of the source's Boolean gate records in
address order and fills the three numeric raw descriptor columns. The
per-record cost is charged against the full public gate word, giving a
quadratic uniform bound for the traversal.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawGateTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawGateRecordRAM
open StrongSpernerRawGateWordPrefix

/-- The source count is a register, while all gate records have been
stored through the current cursor. -/
def RawGateTableInvariant {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (tail O : List ℕ) (ρ : Env) : Prop :=
  ρ.vars "raw.gate.i" ≤ gates ∧
  ρ.vars "raw.gate.count" = gates ∧
  RawGatePrefixes C (ρ.vars "raw.gate.i") ρ ∧
  ρ.inp = unreadRawGateWords C
      (ρ.vars "raw.gate.i") ++ tail ∧
  ρ.vars "input.remaining" = ρ.inp.length ∧
  ρ.vars "input.valid" = 1 ∧
  ρ.InpBounded B ∧
  ρ.inp.length < B ∧
  ρ.out = O

/-- Parse and store one raw gate, then advance its address. -/
def rawGateTableBody : Com :=
  .seq readAndStoreRawGateRecord
    (.assign "raw.gate.i"
      (.add (.var "raw.gate.i") (.lit 1)))

/-- One fixed command for the complete source Boolean gate table. -/
def readAllRawGateRecords : Com :=
  .seq (.assign "raw.gate.i" (.lit 0))
    (.while (.lt (.var "raw.gate.i")
      (.var "raw.gate.count")) rawGateTableBody)

/-- The complete raw table is consumed and represented exactly in
three arrays. No semantic feedback-gadget construction is hidden in
this parser theorem. -/
theorem readAllRawGateRecords_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (tail : List ℕ)
    (hB : 8 < B)
    (hinputs : N * Nat.size M < B)
    (hgates : gates < B)
    (hwordB :
      (bitWords (boolGateTableBits
        (N * Nat.size M) gates C.circuit.gate) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "raw.gate.count" = gates ∧
        RawGatePrefixes C 0 σ ∧
        σ.inp =
          bitWords (boolGateTableBits
            (N * Nat.size M) gates C.circuit.gate) ++
          tail ∧
        σ.vars "input.remaining" = σ.inp.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readAllRawGateRecords
      (fun σ τ =>
        τ.vars "raw.gate.i" = gates ∧
        RawGatePrefixes C gates τ ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((500 * ((boolGateTableBits
          (N * Nat.size M) gates C.circuit.gate).length + 1)
        + 108) * gates + 6) := by
  let tableWords := bitWords (boolGateTableBits
    (N * Nat.size M) gates C.circuit.gate)
  let P := 500 * ((boolGateTableBits
    (N * Nat.size M) gates C.circuit.gate).length + 1)
      + 104
  intro σ ⟨hcountσ, hprefixσ, hinσ,
    hremainingσ, hvalidσ, hboundedσ⟩
  let I := RawGateTableInvariant (B := B) C tail σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "raw.gate.i" < gates)
      rawGateTableBody
      (fun ρ θ => I θ ∧
        θ.vars "raw.gate.i" =
          ρ.vars "raw.gate.i" + 1) P := by
    intro ρ ⟨⟨hle, hcount, hprefix,
      hin, hremaining, hvalid, hbounded,
      hlength, hout⟩, hlt⟩
    let k := ρ.vars "raw.gate.i"
    let i : Fin gates := ⟨k, hlt⟩
    have hrecord : ρ.inp =
        bitWords (boolGateBits (C.circuit.gate i)) ++
          (unreadRawGateWords C (k + 1) ++ tail) := by
      rw [hin, unreadRawGateWords_step C k hlt]
      exact List.append_assoc _ _ _
    have hrecordLength :
        (bitWords (boolGateBits (C.circuit.gate i)) ++
          (unreadRawGateWords C (k + 1) ++ tail)).length
          < B := by
      simpa [hrecord] using hlength
    obtain ⟨υ, hrRecord, hprefixυ,
      hkυ, hinυ, hremainingυ, hvalidυ,
      hboundedυ, houtυ⟩ :=
      (readAndStoreRawGateRecord_spec C i
        (unreadRawGateWords C (k + 1) ++ tail)
        hB hinputs hgates hrecordLength) ρ
        ⟨rfl, hprefix, hrecord,
          by simpa [hrecord] using hremaining,
          hvalid, hbounded⟩
    have hkB : k < B := hlt.trans hgates
    have hkNextB : k + 1 < B := by omega
    have hidx : (Expr.var "raw.gate.i").evalB B υ =
        some k := by
      simpa only [hkυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa only [hkυ] using hkB))
    have hone : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    have hnext :
        (Expr.add (.var "raw.gate.i") (.lit 1)).evalB B υ
          = some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) hidx hone
          (by simpa only [hkυ, Bop.apply_add]
            using hkNextB))
    let θ := υ.setVar "raw.gate.i" (k + 1)
    have hrInc : Run B
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i") (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using Run.assign hnext
    have hcountθ : θ.vars "raw.gate.count" = gates := by
      rw [show θ.vars "raw.gate.count" =
        υ.vars "raw.gate.count" by simp [θ, Env.setVar],
        hrRecord.frame_var "raw.gate.count" (by decide)]
      exact hcount
    have htailLe :
        (unreadRawGateWords C (k + 1) ++ tail).length ≤
          ρ.inp.length := by
      rw [hrecord]
      simp
    have hlengthθ : θ.inp.length < B := by
      simpa [θ, hinυ] using lt_of_le_of_lt htailLe hlength
    have hIθ : I θ := by
      refine ⟨by simp [θ, Env.setVar]; omega,
        hcountθ, ?_, ?_, ?_, ?_, ?_,
        hlengthθ, ?_⟩
      · simpa [θ, Env.setVar, RawGatePrefixes, i] using hprefixυ
      · simpa [θ, Env.setVar] using hinυ
      · simpa [θ, Env.setVar, hinυ] using hremainingυ
      · simpa [θ, Env.setVar] using hvalidυ
      · exact hrInc.inpBounded hboundedυ
      · simpa [θ, Env.setVar, houtυ] using hout
    have hrecordBound :
        (boolGateBits (C.circuit.gate i)).length ≤
          (boolGateTableBits
            (N * Nat.size M) gates C.circuit.gate).length := by
      have hpart :
          (bitWords (boolGateBits (C.circuit.gate i))).length ≤
            (unreadRawGateWords C k).length := by
        rw [unreadRawGateWords_step C k hlt]
        simp [i]
      simpa only [bitWords, List.length_map] using
        (hpart.trans (unreadRawGateWords_length_le C k))
    refine ⟨θ, ?_, hIθ, ?_⟩
    · have hr := hrRecord.seq hrInc
      simpa [rawGateTableBody, P] using
        hr.mono (by omega)
    · simp [θ, Env.setVar, k]
  have hle : ∀ ρ, I ρ →
      ρ.vars "raw.gate.i" ≤ gates := fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "raw.gate.count" = gates :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "raw.gate.i" "raw.gate.count" I gates P
      hgates hle hcount hstep
  have hpre : I (σ.setVar "raw.gate.i" 0) := by
    refine ⟨by simp [Env.setVar],
      by simpa [Env.setVar] using hcountσ,
      by simpa [Env.setVar, RawGatePrefixes] using hprefixσ,
      ?_, ?_, ?_, ?_, ?_, by simp [Env.setVar]⟩
    · simpa [Env.setVar, unreadRawGateWords_zero]
        using hinσ
    · simpa [Env.setVar] using hremainingσ
    · simpa [Env.setVar] using hvalidσ
    · exact hboundedσ
    · simpa [Env.setVar, hinσ] using hwordB
  obtain ⟨τ, hr, hIτ, hgateτ⟩ := hloop σ hpre
  rcases hIτ with
    ⟨_, _, hprefixτ, hinτ, hremainingτ,
      hvalidτ, hboundedτ, _, houtτ⟩
  refine ⟨τ, ?_, hgateτ, ?_, ?_, ?_,
    hvalidτ, hboundedτ, houtτ⟩
  · simpa [readAllRawGateRecords, P] using hr
  · simpa [hgateτ] using hprefixτ
  · simpa [hgateτ, unreadRawGateWords_finish]
      using hinτ
  · simpa [show τ.inp = tail by
      simpa [hgateτ, unreadRawGateWords_finish]
        using hinτ] using hremainingτ

end StrongSpernerRawGateTableRAM
end FairDivision.FE.Hardness
