import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorLivePrefixWriter
import Lax109476Proofs.RamRationalArrays

/-!
# Generic grouped rational-array output

The selected-minor scan reads three field blocks, whereas Lax's vector
writer emits interleaved triples. This reuses the already counted natural
word-prefix writer for each of the three blocks. The prefix count is a
register, so this command is independent of the table dimensions.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- Write all signs, all numerator magnitudes, then all denominators. -/
def fixedAgentWriteGroupedRationals (a : String) : Com :=
  sparseFESequence [
    sparseFEWriteLivePrefix (a ++ ".s") "coordinate.n",
    sparseFEWriteLivePrefix (a ++ ".n") "coordinate.n",
    sparseFEWriteLivePrefix (a ++ ".d") "coordinate.n"]

/-- Generic version of the existing reference-field writer. -/
theorem fixedAgentWriteGroupedRationals_spec
    (B M : ℕ) (a : String) (xs : List ℚ)
    (hB : 1 < B) (hMB : M < B)
    (hNB : xs.length < B)
    (hHeight : ∀ q ∈ xs, Height q M) :
    Spec B
      (fun σ => Represents a xs σ ∧
        σ.vars "coordinate.n" = xs.length)
      (fixedAgentWriteGroupedRationals a)
      (fun σ τ =>
        τ.out = σ.out ++ xs.map rationalSign ++
          xs.map (fun q => q.num.natAbs) ++
          xs.map (fun q => q.den) ∧
        τ.arrs = σ.arrs ∧
        τ.vars "coordinate.n" = xs.length)
      (33 * xs.length + 25) := by
  have hsWords : ∀ x ∈ xs.map rationalSign, x < B := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact (rationalSign_le_one q).trans_lt hB
  have hnWords : ∀ x ∈ xs.map (fun q => q.num.natAbs), x < B := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact (hHeight q hq).1.trans_lt hMB
  have hdWords : ∀ x ∈ xs.map (fun q => q.den), x < B := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact (hHeight q hq).2.trans_lt hMB
  have hs := sparseFEWriteLivePrefix_spec
    B xs.length (a ++ ".s") "coordinate.n"
      (xs.map rationalSign) (by decide) hNB
      (by simp) hsWords
  have hn := sparseFEWriteLivePrefix_spec
    B xs.length (a ++ ".n") "coordinate.n"
      (xs.map fun q => q.num.natAbs) (by decide) hNB
      (by simp) hnWords
  have hd := sparseFEWriteLivePrefix_spec
    B xs.length (a ++ ".d") "coordinate.n"
      (xs.map fun q => q.den) (by decide) hNB
      (by simp) hdWords
  rintro σ ⟨hRep, hCount⟩
  obtain ⟨σS, hrS, hOutS, hArrS, hCountS⟩ :=
    hs σ ⟨hRep.1, hCount⟩
  have hNumerators : σS.arrs (a ++ ".n") =
      xs.map (fun q => q.num.natAbs) := by
    rw [hArrS]
    exact hRep.2.1
  obtain ⟨σN, hrN, hOutN, hArrN, hCountN⟩ :=
    hn σS ⟨hNumerators, hCountS⟩
  have hDenominators : σN.arrs (a ++ ".d") =
      xs.map (fun q => q.den) := by
    rw [hArrN, hArrS]
    exact hRep.2.2
  obtain ⟨τ, hrD, hOutD, hArrD, hCountD⟩ :=
    hd σN ⟨hDenominators, hCountN⟩
  have hTail := hrD.seq (Run.skip (B := B) (σ := τ))
  have hMiddle := hrN.seq hTail
  have hClock : (11 * xs.length + 8) +
      ((11 * xs.length + 8) + ((11 * xs.length + 8) + 1)) =
      33 * xs.length + 25 := by omega
  have hSignsTake : (xs.map rationalSign).take xs.length =
      xs.map rationalSign := by
    simpa only [List.length_map] using
      (List.take_length (l := xs.map rationalSign))
  have hNumeratorsTake :
      (xs.map (fun q => q.num.natAbs)).take xs.length =
        xs.map (fun q => q.num.natAbs) := by
    simpa only [List.length_map] using
      (List.take_length (l := xs.map (fun q => q.num.natAbs)))
  have hDenominatorsTake : (xs.map (fun q => q.den)).take xs.length =
      xs.map (fun q => q.den) := by
    simpa only [List.length_map] using
      (List.take_length (l := xs.map (fun q => q.den)))
  refine ⟨τ, ?_, ?_, hArrD.trans (hArrN.trans hArrS), hCountD⟩
  · simpa only [fixedAgentWriteGroupedRationals, sparseFESequence, hClock] using
      hrS.seq hMiddle
  · rw [hOutD, hOutN, hOutS]
    simp only [hSignsTake, hNumeratorsTake, hDenominatorsTake, List.append_assoc]

end FairDivision.FE
