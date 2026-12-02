import BalancedFairDivision.Addendum.ItemsThreeModel
import FairDivision.Finite.CompletionStock

/-! Fill selected short rows with the remaining real items. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeFiniteCompletion

open ItemsThreeModel

export FairDivision.Finite.CompletionStock (fillRemainingStock)

theorem comparisonsOfShortResidual {n m q : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (owner : Fin n) (score : Fin n → ℝ) (B C D : Finset (Fin m))
    (hdelete : CanDelete 1 D C) (hres : C \ D = B)
    (hintervals : HasAtMostIntervals 2 B) (hsize : q - 2 ≤ B.card ∧ B.card ≤ q - 1)
    (hown : v owner B = score owner) (hother : ∀ i, v i B ≤ score i) :
    PoolComparisons (q := q) v owner score C := by
  have hvalid : CanDelete 1 D C ∧ HasAtMostIntervals 2 (C \ D) ∧
      q - 2 ≤ (C \ D).card ∧ (C \ D).card ≤ q - 1 := by
    exact ⟨hdelete, by rw [hres]; exact ⟨hintervals, hsize⟩⟩
  refine ⟨fun i => ⟨D, hvalid, ?_⟩, ⟨D, hvalid, ?_⟩⟩
  · exact hres.symm ▸ hother i
  · exact hres.symm ▸ hown.ge

end FairDivision.BF.Addendum.ItemsThreeFiniteCompletion
