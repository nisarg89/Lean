import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerParserRAM
import Lax109476Proofs.RamArrayResult

/-!
# Physical selection of an original Pure-Circuit wire coordinate

The threshold gadget numbers original wires first, before all four-slot
gate auxiliaries. Thus the `v`th original wire is the `v`th rational
entry in the parsed threshold answer. This module proves that exact
address identity and a constant-cost array load into the ordinary
rational arithmetic result registers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCoordinateSelectRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- The first `n` numbered threshold vertices are exactly the original
circuit wires, in the same order. -/
theorem thresholdOriginal_address {n gates : ℕ} (v : Fin n) :
    thresholdGadgetVertexEquiv n gates (thresholdOriginal v) =
      Fin.castAdd (gates * 4) v := by
  simp [thresholdGadgetVertexEquiv, thresholdOriginal,
    finSumFinEquiv_apply_left]

/-- The parser's full rational array has the source wire's coordinate at
its source wire number. -/
theorem originalCoordinate_listEntry
    {n gates : ℕ}
    (z : Fin (n + gates * 4) → ℚ) (v : Fin n) :
    (List.ofFn z).getD v.val 0 =
      z (thresholdGadgetVertexEquiv n gates
        (thresholdOriginal v)) := by
  rw [thresholdOriginal_address v]
  have hi : v.val < (List.ofFn z).length := by
    simpa using (Fin.castAdd (gates * 4) v).isLt
  rw [List.getD_eq_getElem _ _ hi]
  simp only [List.getElem_ofFn]
  rfl

/-- Copy the source wire number to the rational-array cursor, then load
its reduced coordinate into `rat.s`, `rat.n`, and `rat.d`. -/
def loadOriginalCoordinate : Com :=
  .seq (.assign "vec.i" (.var "circuit.i"))
    (Lax109476Proofs.RamArrayResult.load "circuit.coord")

/-- Constant-cost physical selection of one original wire after the
whole threshold-answer record has been parsed. -/
theorem loadOriginalCoordinate_spec
    {n gates : ℕ} (B M : ℕ)
    (z : Fin (n + gates * 4) → ℚ) (v : Fin n)
    (hB : 1 < B) (hN : n + gates * 4 < B)
    (hM : M < B) (hz : ∀ i, Height (z i) M) :
    Spec B
      (fun σ =>
        Represents "circuit.coord" (List.ofFn z) σ ∧
        σ.vars "circuit.i" = v.val)
      loadOriginalCoordinate
      (fun _ τ =>
        FractionOutput
          (z (thresholdGadgetVertexEquiv n gates
            (thresholdOriginal v))) τ)
      17 := by
  intro σ ⟨hrep, hcursor⟩
  let i : Fin (n + gates * 4) :=
    thresholdGadgetVertexEquiv n gates
      (thresholdOriginal v)
  have hindex : i.val = v.val := by
    simp [i, thresholdOriginal_address]
  have hvB : v.val < B := by
    exact (Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n _)).trans hN
  have hvar : (Expr.var "circuit.i").evalB B σ =
      some v.val := by
    simpa only [hcursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "circuit.i") (by simpa [hcursor] using hvB))
  let υ := σ.setVar "vec.i" v.val
  have hassign : Run B
      (.assign "vec.i" (.var "circuit.i")) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign hvar
  have hentry : (List.ofFn z)[v.val] = z i := by
    have hvN : v.val < n + gates * 4 :=
      (Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n _))
    have hval : (⟨v.val, hvN⟩ : Fin (n + gates * 4)) = i := by
      apply Fin.ext
      simp [hindex]
    simpa [List.getElem_ofFn, hval]
  have hheight : Height ((List.ofFn z)[v.val]) M := by
    simpa [hentry] using hz i
  have hload := Lax109476Proofs.RamArrayResult.load_spec
    B "circuit.coord" (List.ofFn z) v.val
    (by simpa [hindex] using i.isLt)
    hB hvB (hheight.1.trans_lt hM)
    (hheight.2.trans_lt hM)
  obtain ⟨τ, hrun, hresult⟩ :=
    hload υ ⟨by simpa [υ, Represents] using hrep,
      by simp [υ]⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [loadOriginalCoordinate] using hassign.seq hrun
  · simpa [hentry, i] using hresult

end CircuitCoordinateSelectRAM
end FairDivision.FE.Hardness
