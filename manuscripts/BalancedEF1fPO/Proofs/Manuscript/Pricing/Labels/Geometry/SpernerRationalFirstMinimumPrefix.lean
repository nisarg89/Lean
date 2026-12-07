import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerRationalShiftedLabel
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange

/-!
# Prefix semantics of the rational first-minimum label

This is the exact loop invariant for a left-to-right RAM scan. `argmin`
uses a strict comparison when appending a candidate, so equal values keep
the earlier index. The final prefix is definitionally the manuscript's
computable rational label.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRationalFirstMinimumPrefix

open FairDivision.Optimization

/-- The first minimum among the first `k` agent indices. -/
def firstMinimumPrefix {n : ℕ} (f : Fin n → ℚ) (k : ℕ) :
    Option (Fin n) :=
  List.argmin f ((List.finRange n).take k)

/-- One extra agent replaces the stored index exactly when its value is
strictly smaller; in particular ties retain the first index. -/
theorem firstMinimumPrefix_succ {n : ℕ} (f : Fin n → ℚ)
    (k : ℕ) (hk : k < n) :
    firstMinimumPrefix f (k + 1) =
      match firstMinimumPrefix f k with
      | none => some ⟨k, hk⟩
      | some best =>
          if f ⟨k, hk⟩ < f best then some ⟨k, hk⟩ else some best := by
  have hlen : k < (List.finRange n).length := by
    simpa using hk
  rw [firstMinimumPrefix, ← List.take_concat_get' (List.finRange n) k hlen]
  rw [List.argmin_concat]
  cases harg : List.argmin f ((List.finRange n).take k) <;>
    simp [firstMinimumPrefix, List.getElem_finRange, harg]

/-- At the full scan length the prefix is the exact `List.argmin` used by
the rational shifted-divergence label. -/
theorem firstMinimumPrefix_full {n : ℕ} (f : Fin n → ℚ) :
    firstMinimumPrefix f n = List.argmin f (List.finRange n) := by
  unfold firstMinimumPrefix
  rw [List.take_of_length_le (by simp)]

/-- A nonempty full scan returns the same index as the FE shifted label. -/
theorem firstMinimumPrefix_divergence_label {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (A : BalancedAllocation n m) :
    firstMinimumPrefix
      (spernerRationalShiftedDivergence hn hmn v rho gamma delta w A)
      n =
      some (spernerRationalShiftedLabel hn hmn v rho gamma delta w A) := by
  rw [firstMinimumPrefix_full]
  unfold spernerRationalShiftedLabel
  simp

end FairDivision.FE.SpernerRationalFirstMinimumPrefix
