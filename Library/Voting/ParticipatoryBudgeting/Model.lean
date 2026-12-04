import FairDivision.Definitions

/-! Finite additive elections, proportional budgets, and funded deviations. -/

set_option autoImplicit false

namespace AdditamentPB

open scoped BigOperators
open Finset

/-- An additive election with strictly positive costs and normalized utility rows. -/
structure Election (n m : ℕ) where
  voters_pos : 0 < n
  candidates_pos : 0 < m
  cost : Fin m → ℝ
  cost_pos : ∀ c, 0 < cost c
  budget : ℝ
  budget_pos : 0 < budget
  utility : Fin n → Fin m → ℝ
  utility_nonneg : ∀ i c, 0 ≤ utility i c
  utility_le_one : ∀ i c, utility i c ≤ 1
  utility_attains_one : ∀ i, ∃ c, utility i c = 1

/-- The weak Hare quota and the strict Droop quota. -/
inductive Quota
  | hare
  | droop
  deriving DecidableEq

/-- Participation and proposed amounts are nonnegative real numbers. -/
structure Deviation (n m : ℕ) where
  y : Fin n → ℝ
  z : Fin m → ℝ
  y_nonneg : ∀ i, 0 ≤ y i
  z_nonneg : ∀ c, 0 ≤ z c
  participant : ∃ i, 0 < y i

noncomputable section

variable {n m : ℕ}

namespace Election

variable (E : Election n m)

/-- Total cost of a committee. -/
def costOf (W : Finset (Fin m)) : ℝ := ∑ c ∈ W, E.cost c

/-- Total additive utility of a committee. -/
abbrev value (i : Fin n) (W : Finset (Fin m)) : ℝ :=
  FairDivision.additiveValue E.utility i W

/-- Committees fitting the actual budget. -/
def feasible (W : Finset (Fin m)) : Prop := E.costOf W ≤ E.budget

def unitCosts : Prop := ∀ c, E.cost c = 1

def approval : Prop := ∀ i c, E.utility i c = 0 ∨ E.utility i c = 1

def approvalSet (i : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun c => E.utility i c = 1)

/-- Maximum utility over the candidates in the proposal outside the committee. -/
def favoriteIn (i : Fin n) (W X : Finset (Fin m)) : ℝ :=
  (insert 0 ((X \ W).image (E.utility i))).max' (Finset.insert_nonempty _ _)

/-- Utility of a favorite unselected candidate. -/
def favorite (i : Fin n) (W : Finset (Fin m)) : ℝ :=
  E.favoriteIn i W Finset.univ

/-- The finite costs of committees exceeding the budget. -/
def infeasibleCosts : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (Fin m)).powerset.image E.costOf).filter
    (fun b => E.budget < b)

/-- The first infeasible cost, using zero when the infeasible cost set is empty. -/
def leastInfeasibleCost : ℝ := by
  classical
  exact if h : E.infeasibleCosts.Nonempty then E.infeasibleCosts.min' h else 0

/-- The monetary price per cost unit. The Droop rate is zero if every committee fits. -/
def rate : Quota → ℝ
  | .hare => (n : ℝ) / E.budget
  | .droop => (n : ℝ) / E.leastInfeasibleCost

def deviationCost (D : Deviation n m) : ℝ := ∑ c, E.cost c * D.z c

def deviationValue (W : Finset (Fin m)) (D : Deviation n m) (i : Fin n) : ℝ :=
  FairDivision.fractionalValue E.utility
    (fun j c => if c ∈ W then min (D.y j) (D.z c) else D.z c) i

def affordable : Quota → Deviation n m → Prop
  | .hare, D => E.rate .hare * E.deviationCost D ≤ ∑ i, D.y i
  | .droop, D => E.rate .droop * E.deviationCost D < ∑ i, D.y i

/-- Affordability of a genuine coalition proposing a whole committee. -/
def affordableCommittee (q : Quota) (S : Finset (Fin n)) (T : Finset (Fin m)) : Prop :=
  S.Nonempty ∧ match q with
  | .hare => E.rate .hare * E.costOf T ≤ (S.card : ℝ)
  | .droop => E.rate .droop * E.costOf T < (S.card : ℝ)

theorem costOf_nonneg (W : Finset (Fin m)) : 0 ≤ E.costOf W := by
  exact Finset.sum_nonneg fun c _ => (E.cost_pos c).le

theorem costOf_mono {W X : Finset (Fin m)} (h : W ⊆ X) :
    E.costOf W ≤ E.costOf X := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun c _ _ => (E.cost_pos c).le

theorem costOf_eq_card (h : E.unitCosts) (W : Finset (Fin m)) :
    E.costOf W = (W.card : ℝ) := by
  simp [costOf, show ∀ c, E.cost c = 1 from h]

theorem value_nonneg (i : Fin n) (W : Finset (Fin m)) : 0 ≤ E.value i W := by
  exact Finset.sum_nonneg fun c _ => E.utility_nonneg i c

theorem favoriteIn_nonneg (i : Fin n) (W X : Finset (Fin m)) :
    0 ≤ E.favoriteIn i W X := by
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem utility_le_favoriteIn (i : Fin n) {W X : Finset (Fin m)} {c : Fin m}
    (hc : c ∈ X \ W) : E.utility i c ≤ E.favoriteIn i W X := by
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (E.utility i) hc))

theorem favoriteIn_le_of_forall (i : Fin n) {W X : Finset (Fin m)} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ c ∈ X \ W, E.utility i c ≤ a) :
    E.favoriteIn i W X ≤ a := by
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ha
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact h c hc

theorem favoriteIn_le_one (i : Fin n) (W X : Finset (Fin m)) :
    E.favoriteIn i W X ≤ 1 := by
  exact E.favoriteIn_le_of_forall i zero_le_one fun c _ => E.utility_le_one i c

theorem mem_infeasibleCosts {x : ℝ} :
    x ∈ E.infeasibleCosts ↔ ∃ W : Finset (Fin m), E.budget < E.costOf W ∧ E.costOf W = x := by
  classical
  simp only [infeasibleCosts, Finset.mem_filter, Finset.mem_image,
    Finset.mem_powerset, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨⟨W, hW⟩, hx⟩
    exact ⟨W, hW ▸ hx, hW⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨⟨W, rfl⟩, hW⟩

theorem leastInfeasibleCost_spec (h : ¬ E.feasible Finset.univ) :
    E.leastInfeasibleCost ∈ E.infeasibleCosts ∧
      ∀ x ∈ E.infeasibleCosts, E.leastInfeasibleCost ≤ x := by
  classical
  have hex : E.infeasibleCosts.Nonempty :=
    ⟨E.costOf Finset.univ, E.mem_infeasibleCosts.mpr ⟨Finset.univ, lt_of_not_ge h, rfl⟩⟩
  rw [leastInfeasibleCost, dite_eq_left hex]
  exact ⟨Finset.min'_mem _ hex, fun x hx => Finset.min'_le _ x hx⟩

theorem leastInfeasibleCost_eq_zero (h : E.feasible Finset.univ) :
    E.leastInfeasibleCost = 0 := by
  classical
  have hnone : ¬ E.infeasibleCosts.Nonempty := by
    rintro ⟨_, hx⟩
    obtain ⟨W, hW, _⟩ := E.mem_infeasibleCosts.mp hx
    exact (not_lt_of_ge ((E.costOf_mono (Finset.subset_univ W)).trans h)) hW
  simp [leastInfeasibleCost, hnone]

theorem budget_lt_leastInfeasibleCost (h : ¬ E.feasible Finset.univ) :
    E.budget < E.leastInfeasibleCost := by
  obtain ⟨W, hW, hcost⟩ := E.mem_infeasibleCosts.mp (E.leastInfeasibleCost_spec h).1
  exact hcost ▸ hW

theorem feasible_of_costOf_lt_leastInfeasibleCost {W : Finset (Fin m)}
    (h : E.costOf W < E.leastInfeasibleCost) : E.feasible W := by
  change E.costOf W ≤ E.budget
  by_contra hw
  have hu : ¬ E.feasible Finset.univ :=
    fun hu => hw ((E.costOf_mono (Finset.subset_univ W)).trans hu)
  have hm := (E.leastInfeasibleCost_spec hu).2 (E.costOf W)
    (E.mem_infeasibleCosts.mpr ⟨W, lt_of_not_ge hw, rfl⟩)
  exact (not_lt_of_ge hm) h

theorem leastInfeasibleCost_eq_succ {k : ℕ} (hu : E.unitCosts)
    (hb : E.budget = (k : ℝ)) (hkm : k < m) :
    E.leastInfeasibleCost = (k + 1 : ℕ) := by
  classical
  have hu' : ¬ E.feasible Finset.univ := by
    change ¬ E.costOf Finset.univ ≤ E.budget
    rw [E.costOf_eq_card hu, hb, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (not_le.mpr hkm)
  obtain ⟨W, hW, hcost⟩ := E.mem_infeasibleCosts.mp (E.leastInfeasibleCost_spec hu').1
  have hcard : k < W.card := by
    rw [hb, E.costOf_eq_card hu] at hW
    exact_mod_cast hW
  have hlower : ((k + 1 : ℕ) : ℝ) ≤ E.leastInfeasibleCost := by
    rw [← hcost, E.costOf_eq_card hu]
    exact_mod_cast (Nat.succ_le_of_lt hcard)
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin m))) (n := k+1) (by simpa using (Nat.succ_le_of_lt hkm))
  have htCost : E.costOf T = ((k + 1 : ℕ) : ℝ) := by simp [E.costOf_eq_card hu, hT]
  have htBad : E.budget < E.costOf T := by rw [hb, htCost]; exact_mod_cast Nat.lt_succ_self k
  exact le_antisymm ((E.leastInfeasibleCost_spec hu').2 _ (E.mem_infeasibleCosts.mpr ⟨T, htBad, htCost⟩))
    hlower

theorem rate_nonneg (q : Quota) : 0 ≤ E.rate q := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  cases q with
  | hare => exact div_nonneg hn E.budget_pos.le
  | droop =>
    by_cases hu : E.feasible Finset.univ
    · simp [rate, E.leastInfeasibleCost_eq_zero hu]
    · exact div_nonneg hn (E.budget_pos.trans (E.budget_lt_leastInfeasibleCost hu)).le

theorem rate_droop_lt_hare : E.rate .droop < E.rate .hare := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast E.voters_pos
  by_cases hu : E.feasible Finset.univ
  · simpa [rate, E.leastInfeasibleCost_eq_zero hu] using div_pos hn E.budget_pos
  · exact div_lt_div_of_pos_left hn E.budget_pos (E.budget_lt_leastInfeasibleCost hu)

theorem affordable_droop_of_hare {D : Deviation n m} (h : E.affordable .hare D) :
    E.affordable .droop D := by
  obtain ⟨i, hi⟩ := D.participant
  have hsum : 0 < ∑ j, D.y j :=
    hi.trans_le (Finset.single_le_sum (fun j _ => D.y_nonneg j) (Finset.mem_univ i))
  have hc : 0 ≤ E.deviationCost D := Finset.sum_nonneg fun c _ =>
    mul_nonneg (E.cost_pos c).le (D.z_nonneg c)
  change E.rate .droop * E.deviationCost D < _
  rcases hc.eq_or_lt with he | hp
  · simpa [← he] using hsum
  · exact (mul_lt_mul_of_pos_right E.rate_droop_lt_hare hp).trans_le h

theorem affordableCommittee_droop_of_hare {S : Finset (Fin n)} {T : Finset (Fin m)}
    (h : E.affordableCommittee .hare S T) : E.affordableCommittee .droop S T := by
  refine ⟨h.1, ?_⟩
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast h.1.card_pos
  change E.rate .droop * E.costOf T < _
  rcases (E.costOf_nonneg T).eq_or_lt with he | hp
  · simpa [← he] using hs
  · exact (mul_lt_mul_of_pos_right E.rate_droop_lt_hare hp).trans_le h.2

end Election

namespace Deviation

/-- Indicator functions embed any nonempty coalition and whole-committee proposal. -/
def ofCommittee {S : Finset (Fin n)} (hS : S.Nonempty) (T : Finset (Fin m)) :
    Deviation n m where
  y i := if i ∈ S then 1 else 0
  z c := if c ∈ T then 1 else 0
  y_nonneg := fun i => by split <;> norm_num
  z_nonneg := fun c => by split <;> norm_num
  participant := by
    obtain ⟨i, hi⟩ := hS
    exact ⟨i, by simp [hi]⟩


end Deviation

namespace Election

variable (E : Election n m)

theorem affordable_ofCommittee_iff (q : Quota) {S : Finset (Fin n)} (hS : S.Nonempty)
    (T : Finset (Fin m)) :
    E.affordable q (Deviation.ofCommittee hS T) ↔ E.affordableCommittee q S T := by
  have hy : (∑ i, (Deviation.ofCommittee hS T).y i) = (S.card : ℝ) := by
    simp [Deviation.ofCommittee]
  have hz : E.deviationCost (Deviation.ofCommittee hS T) = E.costOf T := by
    simp [deviationCost, Deviation.ofCommittee, mul_ite, costOf]
  cases q <;> simp only [affordable, affordableCommittee, hy, hz, hS, true_and]

theorem deviationValue_ofCommittee (W T : Finset (Fin m)) {S : Finset (Fin n)}
    (hS : S.Nonempty) {i : Fin n} (hi : i ∈ S) :
    E.deviationValue W (Deviation.ofCommittee hS T) i = E.value i T := by
  simp only [deviationValue, FairDivision.fractionalValue, value, FairDivision.additiveValue]
  have hterm (c : Fin m) :
      (if c ∈ W then min ((Deviation.ofCommittee hS T).y i) ((Deviation.ofCommittee hS T).z c)
        else (Deviation.ofCommittee hS T).z c) * E.utility i c =
        if c ∈ T then E.utility i c else 0 := by
    by_cases hc : c ∈ T <;> simp [Deviation.ofCommittee, hi, hc]
  simp_rw [hterm]
  simp [← Finset.sum_filter]

end Election

end

end AdditamentPB
