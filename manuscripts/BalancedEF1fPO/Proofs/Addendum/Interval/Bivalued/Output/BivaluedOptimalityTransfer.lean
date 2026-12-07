import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedAssignmentTable
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedCostCompression
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedPotentialTransfer
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedSolution
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.FractionalDual

/-! The computed bounded-cost assignment attains both priorities for rational row intercepts. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedOptimalityTransfer

open BivaluedCounts BivaluedCostCompression
variable {n m : ℕ}

def compressedIntercept (t : Fin n → ℚ) (m : ℕ) (i : Fin n) : ℚ :=
  (compress t (n+m+2) i : ℚ) / (n+1 : ℕ)

def PrimaryOptimal (H : Fin n → Finset (Fin m)) (t : Fin n → ℚ) (A : Allocation n m) : Prop :=
  IsBalanced A ∧ ∀ B : Allocation n m, IsBalanced B → score H (fun i => t i) B ≤ score H (fun i => t i) A

private def val (H : Fin n → Finset (Fin m)) (t : Fin n → ℚ) : Fin n → Fin m → ℝ :=
  values H (fun i => t i) (fun _ => 1)

private def flag (H : Fin n → Finset (Fin m)) (i : Fin n) (g : Fin m) : ℤ := if g ∈ H i then 1 else 0

private theorem val_eq (H : Fin n → Finset (Fin m)) (t : Fin n → ℚ) (i : Fin n) (g : Fin m) :
    val H t i g = (t i : ℝ) + (flag H i g : ℝ) := by
  by_cases h : g ∈ H i <;> simp [val, values, flag, h]

private theorem welfare (H : Fin n → Finset (Fin m)) (t : Fin n → ℚ) (A : Allocation n m) :
    Optimization.weightedWelfare (val H t) (fun _ => 1) (integralFractional A) = score H (fun i => t i) A := by
  have h := score_eq_normalized_welfare H (fun i => (t i : ℝ)) (fun _ => 1) (fun _ => zero_lt_one) A
  simpa only [Optimization.weightedWelfare, fractionalValue_integral, val, one_mul, div_one] using h.symm

private theorem optimal_of_comparisons (hn : 0 < n) (H : Fin n → Finset (Fin m)) (s t : Fin n → ℚ)
    (translate : ∀ i j (k : ℤ), |k| ≤ n → s i + (k : ℚ) ≤ s j → t i + (k : ℚ) ≤ t j)
    (A : Allocation n m) (opt : PrimaryOptimal H s A) : PrimaryOptimal H t A := by
  classical
  let lo : ℤ := (m/n : ℕ)
  let hi : ℤ := upperSize n m
  let lower := (lo : ℝ)
  let upper := (hi : ℝ)
  let size (i : Fin n) := ((bundle A i).card : ℝ)
  have feas := (BivaluedSolution.feasible_iff_balanced A).2 opt.1
  have frac := (integralFractional_feasible_iff lo hi A).2 feas
  obtain ⟨B,ξ,price,bestFeas,best,dual,_,eq⟩ := exists_dual_at_integral_optimum hn lo hi
    (show Admissible n m lo hi from ⟨le_rfl,le_rfl⟩) (val H s) (fun _ => 1)
  have eqA := eq.trans (le_antisymm (by
    simpa only [welfare] using opt.2 B ((BivaluedSolution.feasible_iff_balanced B).1 bestFeas))
    (best _ frac))
  have face := fractional_optimal_face (lo:ℝ) (hi:ℝ) (val H s) (integralFractional A)
    (fun _ => 1) ξ price frac dual eqA
  let donor (i : Fin n) := lower < size i
  let recipient (i : Fin n) := size i < upper
  letI graph : Quiver (Fin n) := ⟨fun i _ => {g : Fin m // A g = i}⟩
  letI finiteEdges : ∀ i j : Fin n, Fintype (graph.Hom i j) := fun i _ => inferInstanceAs (Fintype {g : Fin m // A g = i})
  let weight : ∀ {i j : Fin n}, (graph.Hom i j) → ℤ := fun {i j} e => flag H j e.val - flag H i e.val
  have bounded {i j : Fin n} (e : graph.Hom i j) : |weight e| ≤ 1 := by
    dsimp [weight,flag]; split <;> split <;> decide
  have supports : BivaluedPotentialTransfer.Supports weight donor recipient s (fun i => (s i : ℝ) - ξ i) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j e
      have pos : 0 < integralFractional A i e.val := by simp [integralFractional, e.property]
      have h := face.1 i e.val pos j
      simp only [one_mul, val_eq] at h
      dsimp only [weight]; push_cast; linarith
    · intro i di
      have nonneg : 0 ≤ ξ i := by
        by_contra! negative
        have he := face.2.2 i negative
        rw [integralFractional_row] at he
        exact (ne_of_lt di) he.symm
      exact sub_le_self _ nonneg
    · intro i ri
      have nonpos : ξ i ≤ 0 := by
        by_contra! positive
        have he := face.2.1 i positive
        rw [integralFractional_row] at he
        exact (ne_of_lt ri) he
      linarith
  obtain ⟨q,qs⟩ := BivaluedPotentialTransfer.transfer weight bounded donor recipient s t translate _ supports
  let charge (i : Fin n) := (t i : ℝ)-q i
  have face' : FaceSupport lower upper (val H t) (integralFractional A) (fun _ => 1) charge := by
    refine ⟨?_, ?_, ?_⟩
    · intro i g pos j
      have own : A g = i := by by_contra h; simp [integralFractional,h] at pos
      let edge : graph.Hom i j := ⟨g,own⟩
      have he := qs.1 edge
      change ((flag H j g - flag H i g : ℤ) : ℝ) ≤ q i - q j at he
      rw [Int.cast_sub] at he
      simp only [one_mul, val_eq, charge]; linarith
    · intro i pos
      rw [integralFractional_row]
      apply le_antisymm (by dsimp [upper,hi]; exact_mod_cast (feas i).2)
      by_contra! small
      have hq := qs.2.2 i (show recipient i from small)
      dsimp [charge] at pos; linarith
    · intro i neg
      rw [integralFractional_row]
      apply le_antisymm _ (by dsimp [lower,lo]; exact_mod_cast (feas i).1)
      by_contra! large
      have hq := qs.2.1 i (show donor i from large)
      dsimp [charge] at neg; linarith
  have optimum := supported_of_faceSupport hn lower upper (val H t) (integralFractional A)
    (fun _ => 1) charge (fun _ => zero_lt_one) frac face'
  refine ⟨opt.1, fun B hb => ?_⟩
  have valB := optimum.2 _ ((integralFractional_feasible_iff lo hi B).2 ((BivaluedSolution.feasible_iff_balanced B).2 hb))
  simpa only [welfare] using valB

theorem primary_iff (hn : 0 < n) (H : Fin n → Finset (Fin m)) (t : Fin n → ℚ) (A : Allocation n m) :
    PrimaryOptimal H t A ↔ PrimaryOptimal H (compressedIntercept t m) A := by
  have eqcomp (i j : Fin n) (k : ℤ) (hk : |k| ≤ n) :
      (t i + (k : ℚ) ≤ t j) ↔ compressedIntercept t m i + (k : ℚ) ≤ compressedIntercept t m j := by
    have hk' : k ∈ shifts (n+m+2) := by
      apply Finset.mem_Icc.mpr
      rw [abs_le] at hk
      push_cast
      omega
    rw [(compress_comparisons t (n+m+2) i j k hk').1]
    unfold compressedIntercept
    have hd : (0 : ℚ) < (n+1 : ℕ) := by positivity
    rw [le_div_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne', mul_comm (k : ℚ)]
    exact_mod_cast Iff.rfl
  exact ⟨optimal_of_comparisons hn H t _ (fun i j k hk => (eqcomp i j k hk).1) A,
    optimal_of_comparisons hn H _ t (fun i j k hk => (eqcomp i j k hk).2) A⟩

private theorem score_items (H : Fin n → Finset (Fin m)) (t : Fin n → ℚ) (A : Allocation n m) :
    score H (fun i => t i) A = ∑ g, ((t (A g) : ℝ) + (flag H (A g) g : ℝ)) := by
  rw [← welfare]
  simp only [Optimization.weightedWelfare, fractionalValue_integral, one_mul]
  change (∑ i, ∑ g ∈ bundle A i, val H t i g) = _
  calc
    _ = ∑ i, ∑ g ∈ bundle A i, val H t (A g) g := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g hg => ?_
      have h : A g = i := by simpa [bundle] using hg
      rw [h]
    _ = ∑ g, val H t (A g) g := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = _ := by simp only [val_eq]

private theorem scaled_score (H : Fin n → Finset (Fin m)) (t : Fin n → ℚ) (A : Allocation n m) :
    score H (fun i => compressedIntercept t m i) A * ((n+1 : ℕ):ℝ) =
      (BivaluedAssignment.primary H (fun i => compress t (n+m+2) i) (n+1 : ℕ) A : ℝ) := by
  rw [score_items, Finset.sum_mul]
  unfold BivaluedAssignment.primary
  push_cast
  apply Finset.sum_congr rfl
  intro g _
  have hd : (0 : ℝ) < n+1 := by positivity
  by_cases hg : g ∈ H (A g) <;>
    simp [compressedIntercept, flag, hg, add_mul, hd.ne']

theorem allocation_optimal (hn : 0 < n) (H : Fin n → Finset (Fin m)) (t : Fin n → ℚ) :
    Optimal H (fun i => t i) (BivaluedAssignmentTable.allocation hn H
      (compress t (n+m+2)) (bound n (n+m+2)) (n+1)) := by
  let A := BivaluedAssignmentTable.allocation hn H (compress t (n+m+2)) (bound n (n+m+2)) (n+1)
  let s := compressedIntercept t m
  let P (B : Allocation n m) := BivaluedAssignment.primary H (fun i => compress t (n+m+2) i) (n+1 : ℕ) B
  have hA := BivaluedAssignmentTable.allocation_optimal hn H (compress t (n+m+2)) (bound n (n+m+2)) (n+1)
    (compress_feasible t (n+m+2)).2
  have order (B C : Allocation n m) :
      score H (fun i => s i) B ≤ score H (fun i => s i) C ↔ P B ≤ P C := by
    have hD : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
    rw [← mul_le_mul_iff_left₀ hD]
    change score H (fun i => compressedIntercept t m i) B * _ ≤ score H (fun i => compressedIntercept t m i) C * _ ↔ _
    rw [scaled_score, scaled_score]
    exact_mod_cast Iff.rfl
  have normA : PrimaryOptimal H s A := ⟨hA.1,fun B hb => (order B A).2 (hA.2 B hb).1⟩
  have origA := (primary_iff hn H t A).2 normA
  refine ⟨hA.1, fun B hb => ⟨origA.2 B hb, fun tie => ?_⟩⟩
  have origB : PrimaryOptimal H t B := ⟨hb, fun C hc => (origA.2 C hc).trans_eq tie.symm⟩
  have normB := (primary_iff hn H t B).1 origB
  exact (hA.2 B hb).2 (le_antisymm ((hA.2 B hb).1) ((order A B).1 (normB.2 A hA.1)))

end FairDivision.FE.MixedManna.Interval.BivaluedOptimalityTransfer
