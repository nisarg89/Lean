import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedCounts
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.Integrality

/-! Conversion of rational two-level rows and lexicographically optimal allocations to A4's ordinary solution. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedSolution

open BivaluedCounts

variable {n m : ℕ}

def rowEntries (v : Fin n → Fin m → ℚ) (i : Fin n) : Finset ℚ :=
  Finset.univ.image (v i)

def rowLow (v : Fin n → Fin m → ℚ) (i : Fin n) : ℚ :=
  if h : (rowEntries v i).Nonempty then (rowEntries v i).min' h else 0

def rowHigh (v : Fin n → Fin m → ℚ) (i : Fin n) : ℚ :=
  if h : (rowEntries v i).Nonempty then (rowEntries v i).max' h else 0

def gap (v : Fin n → Fin m → ℚ) (i : Fin n) : ℚ :=
  if rowLow v i < rowHigh v i then rowHigh v i - rowLow v i else 1

def highItems (v : Fin n → Fin m → ℚ) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => rowLow v i < v i g

theorem gap_pos (v : Fin n → Fin m → ℚ) (i : Fin n) : 0 < gap v i := by
  unfold gap
  split <;> linarith

/-- Holds also for constant rows and when there are no items. -/
theorem row_representation (v : Fin n → Fin m → ℚ)
    (hv : ∀ i, ∃ a b : ℚ, ∀ g, v i g = a ∨ v i g = b) :
    toReal v = values (highItems v) (fun i => (rowLow v i : ℝ)) (fun i => (gap v i : ℝ)) := by
  funext i g
  let S := rowEntries v i
  have mem (j : Fin m) : v i j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have ne : S.Nonempty := ⟨_, mem g⟩
  have lo : rowLow v i = S.min' ne := dite_eq_left ne
  have hi : rowHigh v i = S.max' ne := dite_eq_left ne
  have lower : rowLow v i ≤ v i g := lo.trans_le (Finset.min'_le S _ (mem g))
  have upper : v i g ≤ rowHigh v i := (Finset.le_max' S _ (mem g)).trans_eq hi.symm
  obtain ⟨a, b, ab⟩ := hv i
  have levels (t : ℚ) (ht : t ∈ S) : t = a ∨ t = b := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact ab j
  have l := levels _ (S.min'_mem ne)
  have h := levels _ (S.max'_mem ne)
  rw [← lo] at l
  rw [← hi] at h
  have ends : v i g = rowLow v i ∨ v i g = rowHigh v i := by
    rcases l with l | l <;> rcases h with h | h <;> rcases ab g with e | e <;> grind
  by_cases isHigh : rowLow v i < v i g
  · have top : v i g = rowHigh v i := ends.resolve_left (ne_of_gt isHigh)
    have diff : rowLow v i < rowHigh v i := top ▸ isHigh
    simp [toReal, values, highItems, gap, diff, top]
  · have bottom : v i g = rowLow v i := le_antisymm (le_of_not_gt isHigh) lower
    simp [toReal, values, highItems, bottom]

theorem feasible_iff_balanced (A : Allocation n m) :
    IntegralFeasible ((m/n : ℕ) : ℤ) (upperSize n m : ℤ) A ↔ IsBalanced A := by
  constructor
  · intro h i
    have hi := h i
    unfold upperSize at hi ⊢
    split_ifs at hi ⊢ <;> omega
  · intro h i
    have hi := h i
    unfold upperSize at hi ⊢
    split_ifs at hi ⊢ <;> omega

/-- Every lexicographic optimum of the normalized row objective is balanced, EF[1,1],
and Pareto optimal against all feasible real fractional assignments. -/
theorem integralSolution_of_optimal (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (hv : ∀ i, ∃ a b : ℚ, ∀ g, v i g = a ∨ v i g = b)
    (A : Allocation n m)
    (hA : Optimal (highItems v) (fun i => (rowLow v i : ℝ) / (gap v i : ℝ)) A) :
    IntegralSolution ((m/n : ℕ) : ℤ) (upperSize n m : ℤ) (toReal v) A := by
  let H := highItems v
  let low := fun i : Fin n => (rowLow v i : ℝ)
  let d := fun i : Fin n => (gap v i : ℝ)
  let w := fun i : Fin n => (d i)⁻¹
  have hd (i : Fin n) : 0 < d i := by
    dsimp only [d]
    exact_mod_cast gap_pos v i
  have repr : toReal v = values H low d := row_representation v hv
  have identity (B : Allocation n m) :
      score H (fun i => low i / d i) B = Optimization.weightedWelfare (toReal v) w (integralFractional B) := by
    rw [score_eq_normalized_welfare H low d hd, ← repr]
    simp only [Optimization.weightedWelfare, fractionalValue_integral, div_eq_mul_inv, w, mul_comm]
  refine ⟨(feasible_iff_balanced A).mpr hA.1, ?_, ?_⟩
  · rw [repr]
    exact ef11_of_optimal H low d hd A hA
  · apply supported_paretoOptimal (w := w)
    refine ⟨fun i => inv_pos.mpr (hd i), ?_⟩
    obtain ⟨B, hB, best⟩ := exists_integral_welfare_max hn ((m/n : ℕ) : ℤ)
      (upperSize n m : ℤ) ⟨le_rfl, le_rfl⟩ (toReal v) w
    intro y hy
    apply (best y hy).trans
    simpa only [← identity] using (hA.2 B ((feasible_iff_balanced B).mp hB)).1

end FairDivision.FE.MixedManna.Interval.BivaluedSolution

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedSolution.gap_pos
#print axioms FairDivision.FE.MixedManna.Interval.BivaluedSolution.row_representation

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedSolution.integralSolution_of_optimal
