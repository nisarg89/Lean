import FairDivision.Basic
import Mathlib.Tactic

/-! High/low counts, balanced exchanges and the signed deletion conclusion of addendum Theorem 4. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedCounts

open FairDivision

variable {n m : ℕ}

def highCount (H S : Finset (Fin m)) : ℕ := (S.filter (· ∈ H)).card

def values (H : Fin n → Finset (Fin m)) (low gap : Fin n → ℝ) (i : Fin n) (g : Fin m) : ℝ :=
  low i + if g ∈ H i then gap i else 0

/-- The normalized welfare for row intercepts low(i)/gap(i). -/
def score (H : Fin n → Finset (Fin m)) (intercept : Fin n → ℝ) (A : Allocation n m) : ℝ :=
  ∑ i, (intercept i * (bundle A i).card + highCount (H i) (bundle A i))

def penalty (H : Fin n → Finset (Fin m)) (A : Allocation n m) : ℤ :=
  ∑ i, let h : ℤ := highCount (H i) (bundle A i); let k := ((bundle A i).card : ℤ) - h
       h ^ 2 + k ^ 2

def Optimal (H : Fin n → Finset (Fin m)) (intercept : Fin n → ℝ) (A : Allocation n m) : Prop :=
  IsBalanced A ∧ ∀ B : Allocation n m, IsBalanced B →
    score H intercept B ≤ score H intercept A ∧
      (score H intercept B = score H intercept A → penalty H A ≤ penalty H B)

private theorem high_le (H S : Finset (Fin m)) : highCount H S ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem erase_nonhigh (H S : Finset (Fin m)) (g : Fin m) (h : g ∉ H) :
    highCount H (S.erase g) = highCount H S := by
  simp [highCount, Finset.filter_erase, Finset.erase_eq_of_notMem, h]

private theorem erase_high (H S : Finset (Fin m)) (g : Fin m) (hg : g ∈ S) (h : g ∈ H) :
    highCount H (S.erase g) = highCount H S - 1 := by
  simp only [highCount, Finset.filter_erase]
  exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hg, h⟩)

private theorem remove_lowest (H S : Finset (Fin m)) (hne : S.Nonempty) :
    ∃ g ∈ S, highCount H (S.erase g) = min (highCount H S) (S.card - 1) := by
  by_cases h : S ⊆ H
  · obtain ⟨g, hg⟩ := hne
    have eq : S.filter (· ∈ H) = S := Finset.filter_eq_self.mpr (fun _ hx => h hx)
    refine ⟨g, hg, ?_⟩
    rw [erase_high H S g hg (h hg), highCount, eq, Nat.min_eq_right (by omega)]
  · obtain ⟨g, hg, notH⟩ := Finset.not_subset.mp h
    have bound := high_le H (S.erase g)
    rw [erase_nonhigh H S g notH, Finset.card_erase_of_mem hg] at bound
    exact ⟨g, hg, (erase_nonhigh H S g notH).trans (Nat.min_eq_left bound).symm⟩

private theorem remove_highest (H S : Finset (Fin m)) (hne : S.Nonempty) :
    ∃ g ∈ S, highCount H (S.erase g) = highCount H S - 1 := by
  by_cases h : (S.filter (· ∈ H)).Nonempty
  · obtain ⟨g, hg⟩ := h
    obtain ⟨hS, hH⟩ := Finset.mem_filter.mp hg
    exact ⟨g, hS, erase_high H S g hS hH⟩
  · obtain ⟨g, hg⟩ := hne
    have hz : highCount H S = 0 := by simp [highCount, Finset.not_nonempty_iff_eq_empty.mp h]
    have hgH : g ∉ H := fun hgH => h ⟨g, Finset.mem_filter.mpr ⟨hg, hgH⟩⟩
    exact ⟨g, hg, by rw [erase_nonhigh H S g hgH, hz]⟩

private theorem bundle_value (H : Fin n → Finset (Fin m)) (low gap : Fin n → ℝ)
    (i : Fin n) (S : Finset (Fin m)) :
    additiveValue (values H low gap) i S =
      (S.card : ℝ) * low i + (highCount (H i) S : ℝ) * gap i := by
  have h : S.filter (· ∈ H i) = S ∩ H i := by ext g; simp
  simp [additiveValue, values, highCount, Finset.sum_add_distrib, h]

/-- The score is the sum of agents’ utilities with the positive row gaps normalized to one. -/
theorem score_eq_normalized_welfare (H : Fin n → Finset (Fin m)) (low gap : Fin n → ℝ)
    (hg : ∀ i, 0 < gap i) (A : Allocation n m) :
    score H (fun i => low i / gap i) A =
      ∑ i, additiveValue (values H low gap) i (bundle A i) / gap i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [bundle_value]
  field_simp [(hg i).ne']

private theorem near_sizes (A : Allocation n m) (hbal : IsBalanced A) (i j : Fin n) :
    (bundle A i).card ≤ (bundle A j).card + 1 := by
  have hi := hbal i
  have hj := hbal j
  unfold upperSize at hi hj
  split_ifs at hi hj <;> omega

private theorem delete_one (S : Finset (Fin m)) {g : Fin m} (hg : g ∈ S) : CanDeleteOne {g} S :=
  ⟨Finset.singleton_subset_iff.mpr hg, by simp⟩

private theorem delete_none (S : Finset (Fin m)) : CanDeleteOne ∅ S := ⟨Finset.empty_subset _, by simp⟩

private def exchanged (A : Allocation n m) (x y : Fin m) : Allocation n m :=
  fun g => if g = x then A y else if g = y then A x else A g

private theorem exchanged_bundles (A : Allocation n m) {i j : Fin n} (ij : i ≠ j)
    {x y : Fin m} (hx : x ∈ bundle A i) (hy : y ∈ bundle A j) :
    bundle (exchanged A x y) i = insert y ((bundle A i).erase x) ∧
    bundle (exchanged A x y) j = insert x ((bundle A j).erase y) ∧
    ∀ t, t ≠ i → t ≠ j → bundle (exchanged A x y) t = bundle A t := by
  have ax : A x = i := by simpa [bundle] using hx
  have ay : A y = j := by simpa [bundle] using hy
  have xy : x ≠ y := fun e => ij (ax.symm.trans ((congrArg A e).trans ay))
  have ji := Ne.symm ij
  constructor
  · ext g
    by_cases gx : g = x <;> by_cases gy : g = y <;>
      simp_all [bundle, exchanged]
  constructor
  · ext g
    by_cases gx : g = x <;> by_cases gy : g = y <;>
      simp_all [bundle, exchanged]
  · intro t ti tj
    have it := Ne.symm ti
    have jt := Ne.symm tj
    ext g
    by_cases gx : g = x <;> by_cases gy : g = y <;>
      simp_all [bundle, exchanged]

private def mark (H : Finset (Fin m)) (g : Fin m) : ℤ := if g ∈ H then 1 else 0

private theorem high_insert (H S : Finset (Fin m)) (g : Fin m) (hg : g ∉ S) :
    (highCount H (insert g S) : ℤ) = highCount H S + mark H g := by
  by_cases gh : g ∈ H <;> simp [highCount, mark, Finset.filter_insert, gh, hg]

private theorem high_replace (H S : Finset (Fin m)) (x y : Fin m) (hx : x ∈ S) (hy : y ∉ S) :
    (highCount H (insert y (S.erase x)) : ℤ) = highCount H S - mark H x + mark H y := by
  have hdel := high_insert H (S.erase x) x (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hx] at hdel
  rw [high_insert _ _ _ (fun h => hy (Finset.mem_of_mem_erase h))]
  omega

private theorem total_change (F G : Fin n → ℤ) (i j : Fin n) (ij : i ≠ j)
    (other : ∀ k, k ≠ i → k ≠ j → G k = F k) :
    (∑ k, G k) - (∑ k, F k) = (G i - F i) + (G j - F j) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k : Fin n, ((if k = i then G i - F i else 0) +
        (if k = j then G j - F j else 0)) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases ki : k = i <;> by_cases kj : k = j <;> simp_all
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem optimal_same_sizes (H : Fin n → Finset (Fin m)) (intercept : Fin n → ℝ)
    (A B : Allocation n m) (hA : Optimal H intercept A)
    (sizes : ∀ i, (bundle B i).card = (bundle A i).card) :
    (∑ i, (highCount (H i) (bundle B i) : ℤ)) ≤ (∑ i, (highCount (H i) (bundle A i) : ℤ)) ∧
    ((∑ i, (highCount (H i) (bundle B i) : ℤ)) = (∑ i, (highCount (H i) (bundle A i) : ℤ)) →
      penalty H A ≤ penalty H B) := by
  have bal : IsBalanced B := fun i => by simpa only [sizes i] using hA.1 i
  obtain ⟨opt, tie⟩ := hA.2 B bal
  simp only [score, Finset.sum_add_distrib, sizes, add_le_add_iff_left] at opt
  refine ⟨by exact_mod_cast opt, ?_⟩
  intro eq
  apply tie
  simp only [score, Finset.sum_add_distrib, sizes, add_right_inj]
  exact_mod_cast eq

private theorem optimal_exchange (H : Fin n → Finset (Fin m)) (c : Fin n → ℝ)
    (A : Allocation n m) (hA : Optimal H c A) {i j : Fin n} (ij : i ≠ j)
    {x y : Fin m} (hx : x ∈ bundle A i) (hy : y ∈ bundle A j) (xl : x ∉ H i) (yh : y ∈ H i) :
    y ∈ H j ∧ 2 * highCount (H j) (bundle A j) + (bundle A i).card ≤
      2 * highCount (H i) (bundle A i) + (bundle A j).card + 2 := by
  let B := exchanged A x y
  obtain ⟨bi, bj, bo⟩ := exchanged_bundles A ij hx hy
  change bundle B i = _ at bi
  change bundle B j = _ at bj
  change ∀ k, k ≠ i → k ≠ j → bundle B k = bundle A k at bo
  have xn : x ∉ bundle A j := by
    intro e
    apply ij
    exact (show A x = i by simpa [bundle] using hx).symm.trans (by simpa [bundle] using e)
  have yn : y ∉ bundle A i := by
    intro e
    apply ij
    exact (show A y = i by simpa [bundle] using e).symm.trans (by simpa [bundle] using hy)
  have sizes (k : Fin n) : (bundle B k).card = (bundle A k).card := by
    by_cases ki : k = i
    · subst k
      rw [bi, Finset.card_insert_of_notMem (fun h => yn (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    by_cases kj : k = j
    · subst k
      rw [bj, Finset.card_insert_of_notMem (fun h => xn (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hy]
      have := Finset.card_pos.mpr ⟨y, hy⟩
      omega
    rw [bo k ki kj]
  let a := fun k : Fin n => (highCount (H k) (bundle A k) : ℤ)
  let b := fun k : Fin n => (highCount (H k) (bundle B k) : ℤ)
  have di : b i = a i + 1 := by
    dsimp only [a, b]
    rw [bi, high_replace _ _ _ _ hx yn]
    simp [mark, xl, yh]
  have dj : b j = a j - mark (H j) y + mark (H j) x := by
    dsimp only [a, b]
    rw [bj, high_replace _ _ _ _ hy xn]
  have delta := total_change a b i j ij (fun k ki kj => by simp only [a, b, bo k ki kj])
  obtain ⟨firstOpt, secondOpt⟩ := optimal_same_sizes H c A B hA sizes
  change (∑ k, b k) ≤ ∑ k, a k at firstOpt
  have tags : y ∈ H j ∧ x ∉ H j := by
    by_cases hyj : y ∈ H j
    · refine ⟨hyj, ?_⟩
      intro hxj
      simp [mark, hyj, hxj] at dj
      omega
    · by_cases hxj : x ∈ H j <;> simp [mark, hyj, hxj] at dj <;> omega
  have dj' : b j = a j - 1 := by simpa [mark, tags.1, tags.2] using dj
  have eq : (∑ k, b k) = ∑ k, a k := by omega
  have tie := secondOpt eq
  let e := fun (k : Fin n) (h : ℤ) => h ^ 2 + (((bundle A k).card : ℤ) - h) ^ 2
  change (∑ k, e k (a k)) ≤ _ at tie
  simp only [penalty, sizes] at tie
  change (∑ k, e k (a k)) ≤ ∑ k, e k (b k) at tie
  have ds := total_change (fun k => e k (a k)) (fun k => e k (b k)) i j ij
    (fun k ki kj => by simp only [a, b, bo k ki kj])
  rw [di, dj'] at ds
  have gap : (2 : ℤ) * a j + (bundle A i).card ≤ 2 * a i + (bundle A j).card + 2 := by
    dsimp only [e] at ds
    nlinarith only [ds, tie]
  dsimp only [a] at gap
  exact ⟨tags.1, by exact_mod_cast gap⟩

/-- Every observer satisfies the addendum's count inequality against every target bundle. -/
theorem exchange_bound (H : Fin n → Finset (Fin m)) (intercept : Fin n → ℝ)
    (A : Allocation n m) (hA : Optimal H intercept A) (i j : Fin n) :
    2 * highCount (H i) (bundle A j) + (bundle A i).card ≤
      2 * highCount (H i) (bundle A i) + (bundle A j).card + 2 := by
  by_cases eq : i = j
  · subst j
    omega
  by_contra fail
  have near := near_sizes A hA.1 i j
  have near' := near_sizes A hA.1 j i
  have bound := high_le (H i) (bundle A j)
  have lowOwn : ¬ bundle A i ⊆ H i := by
    intro allHigh
    have heq : highCount (H i) (bundle A i) = (bundle A i).card :=
      congrArg Finset.card (Finset.filter_eq_self.mpr fun x hx => allHigh hx)
    omega
  obtain ⟨x, hx, xl⟩ := Finset.not_subset.mp lowOwn
  have positive : 0 < highCount (H i) (bundle A j) := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp positive
  obtain ⟨hyB, yh⟩ := Finset.mem_filter.mp hy
  have subset : ((bundle A j).filter (· ∈ H i)) ⊆ (bundle A j).filter (· ∈ H j) := by
    intro g hg
    obtain ⟨hgB, hgH⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hgB, (optimal_exchange H intercept A hA eq hx hgB xl hgH).1⟩
  have compare : highCount (H i) (bundle A j) ≤ highCount (H j) (bundle A j) := Finset.card_le_card subset
  have gap := (optimal_exchange H intercept A hA eq hx hyB xl yh).2
  omega

/-- The actual EF[1,1] deletions for signed high and low singleton levels. -/
theorem deletion_from_bounds (H : Fin n → Finset (Fin m)) (low gap : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ gap i) (A : Allocation n m) (hbal : IsBalanced A)
    (hb : ∀ i j, 2 * highCount (H i) (bundle A j) + (bundle A i).card ≤
      2 * highCount (H i) (bundle A i) + (bundle A j).card + 2) :
    IsEF11 (additiveAsBundleValue (values H low gap)) A := by
  intro i j
  let S := bundle A i
  let B := bundle A j
  have sizes := near_sizes A hbal i j
  have sizes' := near_sizes A hbal j i
  have counts := hb i j
  change S.card ≤ B.card + 1 at sizes
  change B.card ≤ S.card + 1 at sizes'
  change 2 * highCount (H i) B + S.card ≤ 2 * highCount (H i) S + B.card + 2 at counts
  have compare (S' B' : Finset (Fin m)) (hs : S'.card = B'.card)
      (hc : highCount (H i) B' ≤ highCount (H i) S') :
      additiveValue (values H low gap) i B' ≤ additiveValue (values H low gap) i S' := by
    rw [bundle_value, bundle_value, hs]
    have hcR : (highCount (H i) B' : ℝ) ≤ highCount (H i) S' := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonneg_right hcR (hg i)]
  by_cases hsmall : S.card < B.card
  · obtain ⟨g, hB, hG⟩ := remove_highest (H i) B (Finset.card_pos.mp (by omega))
    refine ⟨∅, {g}, delete_none S, delete_one B hB, ?_⟩
    change additiveValue _ _ (B \ {g}) ≤ additiveValue _ _ (S \ ∅)
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_empty]
    apply compare <;> simp only [Finset.card_erase_of_mem hB, hG] <;> omega
  by_cases hlarge : B.card < S.card
  · obtain ⟨g, hS, hG⟩ := remove_lowest (H i) S (Finset.card_pos.mp (by omega))
    refine ⟨{g}, ∅, delete_one S hS, delete_none B, ?_⟩
    change additiveValue _ _ (B \ ∅) ≤ additiveValue _ _ (S \ {g})
    rw [Finset.sdiff_empty, Finset.sdiff_singleton_eq_erase]
    have hbcard := high_le (H i) B
    apply compare <;> simp only [Finset.card_erase_of_mem hS, hG] <;> omega
  have eqcard : S.card = B.card := by omega
  by_cases hpos : 0 < S.card
  · obtain ⟨g, hS, hG⟩ := remove_lowest (H i) S (Finset.card_pos.mp hpos)
    obtain ⟨k, hB, hK⟩ := remove_highest (H i) B (Finset.card_pos.mp (by omega))
    refine ⟨{g}, {k}, delete_one S hS, delete_one B hB, ?_⟩
    change additiveValue _ _ (B \ {k}) ≤ additiveValue _ _ (S \ {g})
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase]
    have hbcard := high_le (H i) B
    apply compare <;> simp only [Finset.card_erase_of_mem hS, Finset.card_erase_of_mem hB, hG, hK] <;> omega
  · refine ⟨∅, ∅, delete_none S, delete_none B, ?_⟩
    change additiveValue _ _ (B \ ∅) ≤ additiveValue _ _ (S \ ∅)
    rw [Finset.sdiff_empty, Finset.sdiff_empty]
    have hbcard := high_le (H i) B
    exact compare S B eqcard (by omega)

theorem ef11_of_optimal (H : Fin n → Finset (Fin m)) (low gap : Fin n → ℝ)
    (hg : ∀ i, 0 < gap i) (A : Allocation n m) (hA : Optimal H (fun i => low i / gap i) A) :
    IsEF11 (additiveAsBundleValue (values H low gap)) A := by
  exact deletion_from_bounds H low gap (fun i => (hg i).le) A hA.1 (exchange_bound H _ A hA)

end FairDivision.FE.MixedManna.Interval.BivaluedCounts

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedCounts.deletion_from_bounds

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedCounts.exchange_bound

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedCounts.score_eq_normalized_welfare

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedCounts.ef11_of_optimal
