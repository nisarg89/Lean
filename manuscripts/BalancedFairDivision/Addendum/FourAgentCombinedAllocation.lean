import BalancedFairDivision.Addendum.FourAgentTorusFamilyModel

/-! Combine the two binary stock partitions into four complete bundles. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.FourAgentTorusFamilyModel

open FairDivision FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.WeightModel
open FairDivision.Finite.CyclicStockTransport
open FourAgentTorusAssembly FourAgentObstructionModel

private theorem nested_balanced_sizes {m parent child : ℕ} (hlo : m / 2 ≤ parent)
    (hhi : parent ≤ upperSize 2 m)
    (hchild : child = parent / 2 ∨ child = upperSize 2 parent) :
    child = m / 4 ∨ child = upperSize 4 m := by
  unfold upperSize at hhi hchild ⊢
  split_ifs at hhi hchild ⊢ <;> omega

private theorem stock_subset {m : ℕ} {S : Finset (Fin m)} {P : Binary m}
    (hP : StockPartition S P) (i : Fin 2) : P i ⊆ S := by
  rw [← hP.2.1]
  fin_cases i
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

/-- The four rows are exactly the child bundles, including for empty stocks. -/
theorem combinedAllocation_spec {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    {P Q : Binary m} (hP : StockPartition S P) (hQ : StockPartition T Q) :
    GoodFourAllocation (combinedAllocation P Q) ∧
    bundle (combinedAllocation P Q) 0 = P 0 ∧ bundle (combinedAllocation P Q) 1 = P 1 ∧
    bundle (combinedAllocation P Q) 2 = Q 0 ∧ bundle (combinedAllocation P Q) 3 = Q 1 := by
  have cover (g : Fin m) : (g ∈ P 0 ∨ g ∈ P 1) ∨ (g ∈ Q 0 ∨ g ∈ Q 1) := by
    have hg : g ∈ S ∪ T := by rw [h.2.1]; exact Finset.mem_univ _
    rw [← hP.2.1, ← hQ.2.1] at hg
    simpa only [Finset.mem_union] using hg
  have separated (g : Fin m) (i j : Fin 2) : g ∈ P i → g ∈ Q j → False := fun hp hq =>
    Finset.disjoint_left.mp h.1 (stock_subset hP i hp) (stock_subset hQ j hq)
  have h0 : bundle (combinedAllocation P Q) 0 = P 0 := by
    ext g
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold combinedAllocation
    split_ifs <;> simp_all
  have h1 : bundle (combinedAllocation P Q) 1 = P 1 := by
    ext g
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdisj : g ∈ P 0 → g ∉ P 1 := fun hg =>
      Finset.disjoint_left.mp hP.1 hg
    unfold combinedAllocation
    split_ifs <;> simp_all
  have h2 : bundle (combinedAllocation P Q) 2 = Q 0 := by
    ext g
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    have h00 : g ∈ P 0 → g ∉ Q 0 := separated g 0 0
    have h10 : g ∈ P 1 → g ∉ Q 0 := separated g 1 0
    unfold combinedAllocation
    split_ifs <;> simp_all
  have h3 : bundle (combinedAllocation P Q) 3 = Q 1 := by
    ext g
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    have h01 : g ∈ P 0 → g ∉ Q 1 := separated g 0 1
    have h11 : g ∈ P 1 → g ∉ Q 1 := separated g 1 1
    have hq : g ∈ Q 0 → g ∉ Q 1 := fun hg =>
      Finset.disjoint_left.mp hQ.1 hg
    have hg := cover g
    unfold combinedAllocation
    split_ifs <;> simp_all
  refine ⟨⟨?_, ?_⟩, h0, h1, h2, h3⟩
  · intro i
    fin_cases i
    · change (bundle (combinedAllocation P Q) 0).card = m / 4 ∨
        (bundle (combinedAllocation P Q) 0).card = upperSize 4 m
      rw [h0]
      exact nested_balanced_sizes h.2.2.1 h.2.2.2.1 (hP.2.2 0).1
    · change (bundle (combinedAllocation P Q) 1).card = m / 4 ∨
        (bundle (combinedAllocation P Q) 1).card = upperSize 4 m
      rw [h1]
      exact nested_balanced_sizes h.2.2.1 h.2.2.2.1 (hP.2.2 1).1
    · change (bundle (combinedAllocation P Q) 2).card = m / 4 ∨
        (bundle (combinedAllocation P Q) 2).card = upperSize 4 m
      rw [h2]
      exact nested_balanced_sizes h.2.2.2.2.1 h.2.2.2.2.2 (hQ.2.2 0).1
    · change (bundle (combinedAllocation P Q) 3).card = m / 4 ∨
        (bundle (combinedAllocation P Q) 3).card = upperSize 4 m
      rw [h3]
      exact nested_balanced_sizes h.2.2.2.2.1 h.2.2.2.2.2 (hQ.2.2 1).1
  · intro i
    fin_cases i
    · change HasAtMostIntervals 2 (bundle (combinedAllocation P Q) 0)
      rw [h0]
      exact (hP.2.2 0).2
    · change HasAtMostIntervals 2 (bundle (combinedAllocation P Q) 1)
      rw [h1]
      exact (hP.2.2 1).2
    · change HasAtMostIntervals 2 (bundle (combinedAllocation P Q) 2)
      rw [h2]
      exact (hQ.2.2 0).2
    · change HasAtMostIntervals 2 (bundle (combinedAllocation P Q) 3)
      rw [h3]
      exact (hQ.2.2 1).2

theorem combinedAllocation_oneClose {m : ℕ} {S T S' T' : Finset (Fin m)}
    (h : BalancedParents S T) (h' : BalancedParents S' T') {P Q P' Q' : Binary m}
    (hP : StockPartition S P) (hQ : StockPartition T Q)
    (hP' : StockPartition S' P') (hQ' : StockPartition T' Q')
    (hl : OneClose P P') (hr : OneClose Q Q') :
    OneCloseAllocation (combinedAllocation P Q) (combinedAllocation P' Q') := by
  obtain ⟨_, hp₀, hp₁, hq₀, hq₁⟩ := combinedAllocation_spec h hP hQ
  obtain ⟨_, hp₀', hp₁', hq₀', hq₁'⟩ := combinedAllocation_spec h' hP' hQ'
  intro i
  fin_cases i
  · change (bundle (combinedAllocation P Q) 0 \ bundle (combinedAllocation P' Q') 0).card ≤ 1 ∧
      (bundle (combinedAllocation P' Q') 0 \ bundle (combinedAllocation P Q) 0).card ≤ 1
    rw [hp₀, hp₀']
    exact hl 0
  · change (bundle (combinedAllocation P Q) 1 \ bundle (combinedAllocation P' Q') 1).card ≤ 1 ∧
      (bundle (combinedAllocation P' Q') 1 \ bundle (combinedAllocation P Q) 1).card ≤ 1
    rw [hp₁, hp₁']
    exact hl 1
  · change (bundle (combinedAllocation P Q) 2 \ bundle (combinedAllocation P' Q') 2).card ≤ 1 ∧
      (bundle (combinedAllocation P' Q') 2 \ bundle (combinedAllocation P Q) 2).card ≤ 1
    rw [hq₀, hq₀']
    exact hr 0
  · change (bundle (combinedAllocation P Q) 3 \ bundle (combinedAllocation P' Q') 3).card ≤ 1 ∧
      (bundle (combinedAllocation P' Q') 3 \ bundle (combinedAllocation P Q) 3).card ≤ 1
    rw [hq₁, hq₁']
    exact hr 1

theorem balancedParents_swap {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T) :
    BalancedParents T S :=
  ⟨h.1.symm, (Finset.union_comm _ _).trans h.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

@[simp] theorem binaryPerm_zero {m : ℕ} (P : Binary m) : binaryPerm m P 0 = P 1 := by
  change P ((Equiv.swap (0 : Fin 2) 1).symm 0) = P 1
  rw [Equiv.symm_swap, Equiv.swap_apply_left]

@[simp] theorem binaryPerm_one {m : ℕ} (P : Binary m) : binaryPerm m P 1 = P 0 := by
  change P ((Equiv.swap (0 : Fin 2) 1).symm 1) = P 0
  rw [Equiv.symm_swap, Equiv.swap_apply_right]

theorem stockPartition_binaryPerm {m : ℕ} {S : Finset (Fin m)} {P : Binary m}
    (hP : StockPartition S P) : StockPartition S (binaryPerm m P) := by
  refine ⟨by simpa only [binaryPerm_zero, binaryPerm_one] using hP.1.symm, ?_, ?_⟩
  · simpa only [binaryPerm_zero, binaryPerm_one, Finset.union_comm] using hP.2.1
  · intro i
    fin_cases i
    · change ((binaryPerm m P 0).card = S.card / 2 ∨
        (binaryPerm m P 0).card = upperSize 2 S.card) ∧ HasAtMostIntervals 2 (binaryPerm m P 0)
      simpa only [binaryPerm_zero] using hP.2.2 1
    · change ((binaryPerm m P 1).card = S.card / 2 ∨
        (binaryPerm m P 1).card = upperSize 2 S.card) ∧ HasAtMostIntervals 2 (binaryPerm m P 1)
      simpa only [binaryPerm_one] using hP.2.2 0

private theorem allocation_ext_bundle {n m : ℕ} {A B : Allocation n m}
    (h : ∀ i, bundle A i = bundle B i) : A = B := by
  funext g
  have hm : g ∈ bundle A (A g) := by simp [bundle]
  rw [h] at hm
  exact (Finset.mem_filter.mp hm).2.symm

/-- Row relabeling commutes with assembling the two valid stock partitions. -/
theorem combinedAllocation_left {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    {P Q : Binary m} (hP : StockPartition S P) (hQ : StockPartition T Q) :
    combinedAllocation (binaryPerm m P) Q =
      relabelAllocation leftPermutation (combinedAllocation P Q) := by
  obtain ⟨_, l₀, l₁, r₀, r₁⟩ := combinedAllocation_spec h hP hQ
  obtain ⟨_, l₀', l₁', r₀', r₁'⟩ := combinedAllocation_spec h (stockPartition_binaryPerm hP) hQ
  apply allocation_ext_bundle
  intro i
  fin_cases i
  · change bundle (combinedAllocation ((binaryPerm m) P) Q) 0 =
      bundle (relabelAllocation leftPermutation (combinedAllocation P Q)) 0
    rw [l₀', bundle_relabelAllocation,
      show leftPermutation.symm 0 = 1 by decide, l₁, binaryPerm_zero]
  · change bundle (combinedAllocation ((binaryPerm m) P) Q) 1 =
      bundle (relabelAllocation leftPermutation (combinedAllocation P Q)) 1
    rw [l₁', bundle_relabelAllocation,
      show leftPermutation.symm 1 = 0 by decide, l₀, binaryPerm_one]
  · change bundle (combinedAllocation ((binaryPerm m) P) Q) 2 =
      bundle (relabelAllocation leftPermutation (combinedAllocation P Q)) 2
    rw [r₀', bundle_relabelAllocation, show leftPermutation.symm 2 = 2 by decide, r₀]
  · change bundle (combinedAllocation ((binaryPerm m) P) Q) 3 =
      bundle (relabelAllocation leftPermutation (combinedAllocation P Q)) 3
    rw [r₁', bundle_relabelAllocation, show leftPermutation.symm 3 = 3 by decide, r₁]

theorem combinedAllocation_right {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    {P Q : Binary m} (hP : StockPartition S P) (hQ : StockPartition T Q) :
    combinedAllocation P (binaryPerm m Q) =
      relabelAllocation rightPermutation (combinedAllocation P Q) := by
  obtain ⟨_, l₀, l₁, r₀, r₁⟩ := combinedAllocation_spec h hP hQ
  obtain ⟨_, l₀', l₁', r₀', r₁'⟩ := combinedAllocation_spec h hP (stockPartition_binaryPerm hQ)
  apply allocation_ext_bundle
  intro i
  fin_cases i
  · change bundle (combinedAllocation P ((binaryPerm m) Q)) 0 =
      bundle (relabelAllocation rightPermutation (combinedAllocation P Q)) 0
    rw [l₀', bundle_relabelAllocation, show rightPermutation.symm 0 = 0 by decide, l₀]
  · change bundle (combinedAllocation P ((binaryPerm m) Q)) 1 =
      bundle (relabelAllocation rightPermutation (combinedAllocation P Q)) 1
    rw [l₁', bundle_relabelAllocation, show rightPermutation.symm 1 = 1 by decide, l₁]
  · change bundle (combinedAllocation P ((binaryPerm m) Q)) 2 =
      bundle (relabelAllocation rightPermutation (combinedAllocation P Q)) 2
    rw [r₀', bundle_relabelAllocation,
      show rightPermutation.symm 2 = 3 by decide, r₁, binaryPerm_zero]
  · change bundle (combinedAllocation P ((binaryPerm m) Q)) 3 =
      bundle (relabelAllocation rightPermutation (combinedAllocation P Q)) 3
    rw [r₁', bundle_relabelAllocation,
      show rightPermutation.symm 3 = 2 by decide, r₀, binaryPerm_one]

theorem combinedAllocation_parent {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    {P Q : Binary m} (hP : StockPartition S P) (hQ : StockPartition T Q) :
    combinedAllocation Q P = relabelAllocation parentPermutation (combinedAllocation P Q) := by
  obtain ⟨_, l₀, l₁, r₀, r₁⟩ := combinedAllocation_spec h hP hQ
  obtain ⟨_, r₀', r₁', l₀', l₁'⟩ := combinedAllocation_spec (balancedParents_swap h) hQ hP
  apply allocation_ext_bundle
  intro i
  fin_cases i
  · change bundle (combinedAllocation Q P) 0 =
      bundle (relabelAllocation parentPermutation (combinedAllocation P Q)) 0
    rw [r₀', bundle_relabelAllocation, show parentPermutation.symm 0 = 2 by decide, r₀]
  · change bundle (combinedAllocation Q P) 1 =
      bundle (relabelAllocation parentPermutation (combinedAllocation P Q)) 1
    rw [r₁', bundle_relabelAllocation, show parentPermutation.symm 1 = 3 by decide, r₁]
  · change bundle (combinedAllocation Q P) 2 =
      bundle (relabelAllocation parentPermutation (combinedAllocation P Q)) 2
    rw [l₀', bundle_relabelAllocation, show parentPermutation.symm 2 = 0 by decide, l₀]
  · change bundle (combinedAllocation Q P) 3 =
      bundle (relabelAllocation parentPermutation (combinedAllocation P Q)) 3
    rw [l₁', bundle_relabelAllocation, show parentPermutation.symm 3 = 1 by decide, l₁]

end FairDivision.BF.Addendum.FourAgentTorusFamilyModel
