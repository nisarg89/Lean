import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRowCorrection
import Mathlib.Tactic

/-!
# Rational row correction in original source-good coordinates

The allowed perfect matching supplies the diagonal of the transport
problem after a column permutation. The rational correction is then
transported back without changing row masses or entrywise distance.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- A rational unit-column matrix with an allowed perfect matching has
a rational supported row correction at the manuscript's L1 cost. -/
theorem exists_supportedMatchingCorrectionRat {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (f : Fin n ≃ Fin n)
    (hf : ∀ g, E (f g) g)
    (Y : Fin n → Fin n → ℚ)
    (hY : IsColumnStochasticRat Y)
    (hSupport : SupportedOnRat E Y) :
    ∃ Z : Fin n → Fin n → ℚ,
      IsColumnStochasticRat Z ∧ SupportedOnRat E Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (Y i g : ℝ)|) ≤
        2 * n *
          (∑ i : Fin n,
            rowSurplus (fun a g => (Y a g : ℝ)) i) := by
  classical
  let K : Fin n → Fin n → ℚ := fun i j => Y i (f.symm j)
  let E' : Fin n → Fin n → Prop := fun i j => E i (f.symm j)
  have hK : IsColumnStochasticRat K := by
    refine ⟨?_, ?_⟩
    · intro i j
      exact hY.1 i (f.symm j)
    · intro j
      exact hY.2 (f.symm j)
  have hKsupport : SupportedOnRat E' K := by
    intro i j hij
    exact hSupport i (f.symm j) hij
  have hdiag : ∀ j, E' j j := by
    intro j
    have h := hf (f.symm j)
    simpa [E'] using h
  obtain ⟨W, hW, hWsupport, hWrow, hWl1⟩ :=
    exists_supported_rowCorrectionRat E' hdiag
      K hK hKsupport
  let Z : Fin n → Fin n → ℚ := fun i g => W i (f g)
  have hZ : IsColumnStochasticRat Z := by
    refine ⟨?_, ?_⟩
    · intro i g
      exact hW.1 i (f g)
    · intro g
      exact hW.2 (f g)
  have hZsupport : SupportedOnRat E Z := by
    intro i g hnonzero
    have h := hWsupport i (f g) hnonzero
    simpa [E'] using h
  have hZrow : ∀ i, rowMassRat Z i = 1 := by
    intro i
    have hsum : rowMassRat Z i = rowMassRat W i := by
      unfold rowMassRat Z
      exact Equiv.sum_comp f (fun j => W i j)
    rw [hsum]
    exact hWrow i
  have hsurplus : ∀ i,
      rowSurplus (fun a g => (K a g : ℝ)) i =
        rowSurplus (fun a g => (Y a g : ℝ)) i := by
    intro i
    have hsum :
        (∑ j : Fin n, (K i j : ℝ)) =
          ∑ g : Fin n, (Y i g : ℝ) := by
      exact Equiv.sum_comp f.symm
        (fun g => (Y i g : ℝ))
    simp [rowSurplus, rowMass, hsum]
  have hl1eq :
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (Y i g : ℝ)|) =
        ∑ i : Fin n, ∑ j : Fin n,
          |(W i j : ℝ) - (K i j : ℝ)| := by
    apply Finset.sum_congr rfl
    intro i _
    simpa [Z, K] using
      (Equiv.sum_comp f
        (fun j : Fin n =>
          |(W i j : ℝ) - (Y i (f.symm j) : ℝ)|))
  refine ⟨Z, hZ, hZsupport, hZrow, ?_⟩
  rw [hl1eq]
  have hsum :
      (∑ i : Fin n,
        rowSurplus (fun a g => (K a g : ℝ)) i) =
      (∑ i : Fin n,
        rowSurplus (fun a g => (Y a g : ℝ)) i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hsurplus i
  rw [← hsum]
  exact hWl1

end RationalPathMove
end FairDivision.FE.Hardness
