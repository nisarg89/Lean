import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericBlockDescriptors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-!
# Ordered lists over finite sums and products

The FE market index equivalences use `finSumFinEquiv` for successive
role groups and `finProdFinEquiv` for wire copies.  These list lemmas
turn those equivalences into the append and row-major concatenation
operations used by the costed descriptor writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketFinSumList

/-- An ordinal in a finite sum lists the left role block before the
right role block. -/
theorem ofFn_finSumFinEquiv
    {α : Type*} {m n : ℕ}
    (f : Fin m ⊕ Fin n → α) :
    List.ofFn (fun i : Fin (m + n) =>
      f (finSumFinEquiv.symm i)) =
      List.ofFn (fun i : Fin m => f (.inl i)) ++
        List.ofFn (fun i : Fin n => f (.inr i)) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, finSumFinEquiv_symm_apply_castAdd]
  · simp only [Fin.append_right, finSumFinEquiv_symm_apply_natAdd]

/-- A finite product lists every second-coordinate value for each
first-coordinate value in order. -/
theorem ofFn_finProdFinEquiv
    {α : Type*} {m n : ℕ}
    (f : Fin m × Fin n → α) :
    List.ofFn (fun i : Fin (m * n) =>
      f (finProdFinEquiv.symm i)) =
      (List.finRange m).flatMap fun a =>
        List.ofFn fun b : Fin n => f (a, b) := by
  rw [List.ofFn_mul, List.flatMap_def, List.finRange, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext b
  apply congrArg f
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change a.val * n + b.val = b.val + n * a.val
  ac_rfl

end MarketFinSumList
end FairDivision.FE.Hardness
