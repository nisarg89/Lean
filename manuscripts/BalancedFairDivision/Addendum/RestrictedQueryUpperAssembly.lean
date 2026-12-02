import BalancedFairDivision.Addendum.WitnessTableSearch
import FairDivision.Finite.SmallInstances

set_option autoImplicit false

namespace FairDivision.BF.Addendum

/-- The fixed query list per oracle. The empty stock requires no oracle answers. -/
noncomputable def restrictedQueryBundles (n m : ℕ) : Finset (Finset (Fin m)) :=
  if m = 0 then ∅ else nonadaptiveWitnessQueries m (upperSize n m)

theorem card_restrictedQueryBundles (n m : ℕ) (hn : 0 < n) :
    (restrictedQueryBundles n m).card ≤ 24 * n^2 * (upperSize n m)^3 := by
  by_cases hm : m = 0
  · simp [restrictedQueryBundles, hm]
  rw [restrictedQueryBundles, ite_eq_right hm]
  let q := upperSize n m
  have hcover : m ≤ n * q := by
    have hdiv := Nat.div_add_mod m n
    have hmod := Nat.mod_lt m hn
    dsimp [q, upperSize]
    split
    · simp_all only [Nat.add_zero]
      omega
    · simp_all only [Nat.mul_add, Nat.mul_one]
      omega
  have hq : 0 < q := by
    by_contra! h
    have hzero : q = 0 := Nat.eq_zero_of_le_zero h
    simp [hzero] at hcover
    omega
  have hlen : m + 1 ≤ 2 * (n * q) := by omega
  calc
    _ ≤ 3 * (q + 1) * (m + 1)^2 := card_nonadaptiveWitnessQueries m q
    _ ≤ 3 * (2 * q) * (2 * (n * q))^2 := by gcongr; omega
    _ = _ := by change 3 * (2 * q) * (2 * (n * q))^2 = 24 * n^2 * q^3; ring

theorem card_restrictedQueryRows (n m : ℕ) (hn : 0 < n) :
    Fintype.card (Fin n × ↥(restrictedQueryBundles n m)) ≤
      24 * n^3 * (upperSize n m)^3 := by
  by_cases hm : m = 0
  · simp [restrictedQueryBundles, hm]
  let q := upperSize n m
  have hcover : m ≤ n * q := by
    have hdiv := Nat.div_add_mod m n
    have hmod := Nat.mod_lt m hn
    dsimp [q, upperSize]
    split
    · simp_all only [Nat.add_zero]
      omega
    · simp_all only [Nat.mul_add, Nat.mul_one]
      omega
  have hq : 0 < q := by
    by_contra! h
    have hzero : q = 0 := Nat.eq_zero_of_le_zero h
    simp [hzero] at hcover
    omega
  have hlen : m + 1 ≤ 2 * (n * q) := by omega
  calc
    _ ≤ n * (3 * (q + 1) * (m + 1)^2) := by
      simpa [restrictedQueryBundles, hm, q] using card_witnessTableQueries n m q
    _ ≤ n * (3 * (2 * q) * (2 * (n * q))^2) := by gcongr; omega
    _ = _ := by
      change n * (3 * (2 * q) * (2 * (n * q))^2) = 24 * n^3 * q^3
      ring

/-- Conditional premise for the guarantees below. This assembly does not establish feasibility. -/
def RestrictedWitnessFeasible {n m : ℕ} (intervals k : ℕ)
    (valuation : Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected intervals A ∧
    IsEFkkWithWitnesses k (· ∈ nonadaptiveWitnessQueries m (upperSize n m)) valuation A

/-- Singleton allocations satisfy the fixed witness family when items do not exceed agents. -/
theorem restrictedWitnessFeasible_of_items_le_agents {n m intervals k : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (hIntervals : 1 ≤ intervals) (hk : 1 ≤ k)
    (valuation : Fin n → Finset (Fin m) → ℝ) :
    RestrictedWitnessFeasible intervals k valuation := by
  let allocation : Allocation n m := FairDivision.injectiveAllocation hm
  have injective : Function.Injective allocation := by
    intro first second equal
    exact Fin.ext (congrArg (fun agent : Fin n => agent.val) equal)
  have sizeBound (agent : Fin n) : (bundle allocation agent).card ≤ 1 :=
    FairDivision.bundle_card_le_one_of_injective allocation injective agent
  have emptyAllowed : (∅ : Finset (Fin m)) ∈ nonadaptiveWitnessQueries m (upperSize n m) := by
    rw [mem_nonadaptiveWitnessQueries]
    constructor
    · exact hasAtMostIntervals_of_card_le (by simp)
    · have q_cases : upperSize n m = 0 ∨ upperSize n m = 1 := by
        by_cases hzero : m = 0
        · left
          simp [upperSize, hzero]
        · by_cases hequal : m = n
          · right
            subst m
            simp [upperSize, Nat.div_self hn]
          · right
            have hlt : m < n := by omega
            simp [upperSize, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, hzero]
      rcases q_cases with hq | hq
      · exact Or.inl (by simp [hq])
      · exact Or.inl (by simp [hq])
  have connected : IsIntervalConnected intervals allocation := by
    intro agent
    exact hasAtMostIntervals_of_card_le ((sizeBound agent).trans hIntervals)
  have fair : IsEFkkWithWitnesses k
      (· ∈ nonadaptiveWitnessQueries m (upperSize n m)) valuation allocation := by
    intro own other
    refine ⟨bundle allocation own, bundle allocation other, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Finset.Subset.rfl, (sizeBound own).trans hk⟩
    · exact ⟨Finset.Subset.rfl, (sizeBound other).trans hk⟩
    · simpa using emptyAllowed
    · simpa using emptyAllowed
    · simp
  exact ⟨allocation, FairDivision.injectiveAllocation_balanced hn hm, connected, fair⟩

/-- The only inputs inspected by the search are the fixed per-oracle answer rows. -/
noncomputable def searchRestrictedQueryRows {n m : ℕ} (intervals k : ℕ)
    (answers : Fin n → ↥(restrictedQueryBundles n m) → ℝ) : Option (Allocation n m) :=
  if empty : m = 0 then some (fun item => Fin.elim0 (empty ▸ item))
  else searchWitnessTable intervals k (q := upperSize n m) fun observer B =>
    answers observer ⟨B.val, by
      simpa only [restrictedQueryBundles, ite_eq_right empty] using B.property⟩

/-- A single answer for each bundle is reused for every observer. -/
noncomputable def searchRestrictedQueryCommon {n m : ℕ}
    (answers : ↥(restrictedQueryBundles n m) → ℝ) : Option (Allocation n m) :=
  searchRestrictedQueryRows 2 1 (fun _ => answers)

theorem searchRestrictedQueryRows_spec {n m intervals k : ℕ}
    (valuation : Fin n → Finset (Fin m) → ℝ)
    (feasible : RestrictedWitnessFeasible intervals k valuation) :
    ∃ A : Allocation n m,
      searchRestrictedQueryRows intervals k (fun observer B => valuation observer B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected intervals A ∧ IsEFkk k valuation A := by
  by_cases hm : m = 0
  · subst m
    obtain ⟨A, balance, geometry, fair⟩ := feasible
    have unique : A = fun item => Fin.elim0 item := by
      funext item
      exact Fin.elim0 item
    subst A
    exact ⟨_, by simp [searchRestrictedQueryRows], balance, geometry, fair.isEFkk⟩
  · obtain ⟨A, found, balance, geometry, fair⟩ := searchWitnessTable_spec valuation feasible
    refine ⟨A, ?_, balance, geometry, fair.isEFkk⟩
    simpa only [searchRestrictedQueryRows, dite_eq_right hm] using found

theorem queryUpper_common {n m : ℕ} (valuation : Finset (Fin m) → ℝ)
    (feasible : RestrictedWitnessFeasible 2 1 (fun _ : Fin n => valuation)) :
    ∃ A : Allocation n m,
      searchRestrictedQueryCommon (n := n) (fun B => valuation B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 (fun _ => valuation) A :=
  searchRestrictedQueryRows_spec (fun _ => valuation) feasible

theorem queryUpper_heterogeneous_two {n m : ℕ} (valuation : Fin n → Finset (Fin m) → ℝ)
    (feasible : RestrictedWitnessFeasible 2 2 valuation) :
    ∃ A : Allocation n m,
      searchRestrictedQueryRows 2 2 (fun observer B => valuation observer B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEFkk 2 valuation A :=
  searchRestrictedQueryRows_spec valuation feasible

theorem queryUpper_heterogeneous_three {n m : ℕ} (valuation : Fin n → Finset (Fin m) → ℝ)
    (feasible : RestrictedWitnessFeasible 3 1 valuation) :
    ∃ A : Allocation n m,
      searchRestrictedQueryRows 3 1 (fun observer B => valuation observer B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 3 A ∧ IsEF11 valuation A :=
  searchRestrictedQueryRows_spec valuation feasible

theorem queryUpper_common_counted {n m : ℕ} (hn : 0 < n)
    (valuation : Finset (Fin m) → ℝ)
    (feasible : RestrictedWitnessFeasible 2 1 (fun _ : Fin n => valuation)) :
    ∃ A : Allocation n m,
      searchRestrictedQueryCommon (n := n) (fun B => valuation B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 (fun _ => valuation) A ∧
      (restrictedQueryBundles n m).card ≤ 24 * n^2 * (upperSize n m)^3 := by
  obtain ⟨A, found, balanced, connected, fair⟩ := queryUpper_common valuation feasible
  exact ⟨A, found, balanced, connected, fair, card_restrictedQueryBundles n m hn⟩

theorem queryUpper_rows_counted {n m intervals k : ℕ} (hn : 0 < n)
    (valuation : Fin n → Finset (Fin m) → ℝ)
    (feasible : RestrictedWitnessFeasible intervals k valuation) :
    ∃ A : Allocation n m,
      searchRestrictedQueryRows intervals k
        (fun observer B => valuation observer B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected intervals A ∧ IsEFkk k valuation A ∧
      Fintype.card (Fin n × ↥(restrictedQueryBundles n m)) ≤
        24 * n^3 * (upperSize n m)^3 := by
  obtain ⟨A, found, balanced, connected, fair⟩ :=
    searchRestrictedQueryRows_spec valuation feasible
  exact ⟨A, found, balanced, connected, fair, card_restrictedQueryRows n m hn⟩

 /-- Under restricted witness feasibility, common queries use at most 24 * n^2 * q^3 bundles,
while separate per-agent answer rows use at most 24 * n^3 * q^3 rows, where q = upperSize n m.
The complete manuscript query-upper theorem also requires proving restricted-witness allocation
existence in each relevant regime; this conditional comparison does not establish that premise. -/
theorem queryUpper_common_vs_rows_counted {n m : ℕ} (hn : 0 < n)
    (valuation : Finset (Fin m) → ℝ)
    (feasible : RestrictedWitnessFeasible 2 1 (fun _ : Fin n => valuation)) :
    (∃ A : Allocation n m,
      searchRestrictedQueryCommon (n := n) (fun B => valuation B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 (fun _ => valuation) A ∧
      (restrictedQueryBundles n m).card ≤ 24 * n^2 * (upperSize n m)^3) ∧
    (∃ A : Allocation n m,
      searchRestrictedQueryRows 2 1
        (fun observer B => (fun _ : Fin n => valuation) observer B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEFkk 1 (fun _ => valuation) A ∧
      Fintype.card (Fin n × ↥(restrictedQueryBundles n m)) ≤
        24 * n^3 * (upperSize n m)^3) := by
  exact ⟨queryUpper_common_counted hn valuation feasible,
    queryUpper_rows_counted hn (fun _ : Fin n => valuation) feasible⟩

end FairDivision.BF.Addendum
