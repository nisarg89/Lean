import FairDivision.Definitions

/-! Weighted additive chore markets with complete integral allocations. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.ChoreMarkets

abbrev Costs (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Weights (n : ℕ) := Fin n → ℝ

variable {n m : ℕ}

def IsPositive (d : Costs n m) : Prop :=
  ∀ i g, 0 < d i g

def IsPositiveSimplex (w : Weights n) : Prop :=
  (∀ i, 0 < w i) ∧ ∑ i, w i = 1

def bid (d : Costs n m) (w : Weights n) (i : Fin n) (g : Fin m) : ℝ :=
  w i * d i g

noncomputable def price [NeZero n] (d : Costs n m) (w : Weights n) (g : Fin m) : ℝ :=
  Finset.univ.inf' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => bid d w i g)

def IsMinBidder (d : Costs n m) (w : Weights n) (i : Fin n) (g : Fin m) : Prop :=
  ∀ j, bid d w i g ≤ bid d w j g

def IsSupported (d : Costs n m) (w : Weights n) (A : Allocation n m) : Prop :=
  ∀ g, IsMinBidder d w (A g) g

def IsUniqueSupported (d : Costs n m) (w : Weights n) (A : Allocation n m) : Prop :=
  IsSupported d w A ∧ ∀ B : Allocation n m, IsSupported d w B → B = A

def weightedCost (d : Costs n m) (w : Weights n) (A : Allocation n m) : ℝ :=
  ∑ i, w i * additiveValue d i (bundle A i)

def IsMinimizer (d : Costs n m) (w : Weights n) (A : Allocation n m) : Prop :=
  ∀ B : Allocation n m, weightedCost d w A ≤ weightedCost d w B

noncomputable def spending [NeZero n] (d : Costs n m) (w : Weights n)
    (A : Allocation n m) (i : Fin n) : ℝ :=
  ∑ g ∈ bundle A i, price d w g

/-- Witnessing allocations are allowed to differ across agents. -/
def IsKKMPoint [NeZero n] (d : Costs n m) (w : Weights n) : Prop :=
  IsPositiveSimplex w ∧ ∀ i, ∃ A : Allocation n m,
    IsMinimizer d w A ∧ ∀ j, spending d w A i ≤ spending d w A j

/-- The bipartite graph of minimizing agent–chore pairs. -/
def mbbGraph (d : Costs n m) (w : Weights n) : SimpleGraph (Fin n ⊕ Fin m) :=
  SimpleGraph.fromRel (fun a b =>
    match a, b with
    | Sum.inl i, Sum.inr g => IsMinBidder d w i g
    | _, _ => False)

theorem isMinBidder_iff_bid_eq_price [NeZero n] (d : Costs n m) (w : Weights n)
    (i : Fin n) (g : Fin m) :
    IsMinBidder d w i g ↔ bid d w i g = price d w g := by
  have hp (j : Fin n) : price d w g ≤ bid d w j g :=
    Finset.inf'_le (fun a => bid d w a g) (Finset.mem_univ j)
  constructor
  · intro h
    exact le_antisymm (Finset.le_inf' _ _ (fun j _ => h j)) (hp i)
  · intro h j
    exact h.symm ▸ hp j

theorem isSupported_iff_isMinimizer (d : Costs n m) (w : Weights n) (A : Allocation n m) :
    IsSupported d w A ↔ IsMinimizer d w A := by
  have cost_eq (B : Allocation n m) : weightedCost d w B = ∑ g, bid d w (B g) g := by
    simp only [weightedCost, additiveValue, bundle, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [bid, mul_ite]
  constructor
  · intro h B
    rw [cost_eq, cost_eq]
    exact Finset.sum_le_sum (fun g _ => h g (B g))
  · intro h g j
    by_contra! hj
    let B := Function.update A g j
    have improvement :
        (∑ f, bid d w (B f) f) < ∑ f, bid d w (A f) f := by
      refine Finset.sum_lt_sum (fun f _ => ?_) ⟨g, Finset.mem_univ _, ?_⟩
      · by_cases hf : f = g
        · subst f
          simpa [B] using hj.le
        · simp [B, Function.update_of_ne hf]
      · simpa [B] using hj
    have hcost := h B
    rw [cost_eq, cost_eq] at hcost
    exact (not_lt_of_ge hcost) improvement

theorem spending_eq_weighted_bundleCost [NeZero n] (d : Costs n m) (w : Weights n)
    (A : Allocation n m) (hA : IsSupported d w A) (i : Fin n) :
    spending d w A i = w i * additiveValue d i (bundle A i) := by
  simp only [spending, additiveValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  have hi : A g = i := by simpa [bundle] using hg
  exact ((isMinBidder_iff_bid_eq_price d w i g).mp (hi ▸ hA g)).symm

theorem isUniqueSupported_of_strict (d : Costs n m) (w : Weights n) (A : Allocation n m)
    (h : ∀ g j, j ≠ A g → bid d w (A g) g < bid d w j g) :
    IsUniqueSupported d w A := by
  constructor
  · intro g j
    by_cases heq : j = A g
    · simp [heq]
    · exact (h g j heq).le
  · intro B hB
    funext g
    by_contra hne
    exact (not_lt_of_ge (hB g (A g))) (h g (B g) hne)

theorem mbbGraph_acyclic_of_injective_threshold (d : Costs 2 m) (w : Weights 2)
    (hd : IsPositive d) (hw : ∀ i, 0 < w i)
    (hinj : Function.Injective (fun g => d 1 g / d 0 g)) :
    (mbbGraph d w).IsAcyclic := by
  let G := mbbGraph d w
  change G.IsAcyclic
  intro v p hp
  have two_neighbors (x : Fin 2 ⊕ Fin m) (hx : x ∈ p.support) :
      ∃ y z, y ∈ p.support ∧ z ∈ p.support ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
    let q := p.rotate x hx
    have hq : q.IsCycle := SimpleGraph.Walk.IsCycle.rotate hx hp
    refine ⟨q.snd, q.penultimate, ?_, ?_, hq.snd_ne_penultimate, ?_, ?_⟩
    · exact (p.mem_support_rotate_iff x hx).mp (q.getVert_mem_support 1)
    · exact (p.mem_support_rotate_iff x hx).mp (q.getVert_mem_support _)
    · exact q.adj_snd hq.not_nil
    · exact (q.adj_penultimate hq.not_nil).symm
  have agent_on_cycle : ∃ i : Fin 2, Sum.inl i ∈ p.support := by
    cases v with
    | inl i => exact ⟨i, p.start_mem_support⟩
    | inr g =>
      obtain ⟨y, _, hy, _, _, hGy, _⟩ := two_neighbors _ p.start_mem_support
      cases y with
      | inl i => exact ⟨i, hy⟩
      | inr g' => simp [G, mbbGraph] at hGy
  have threshold_eq (g : Fin m) (hg : Sum.inr g ∈ p.support) :
      w 0 / w 1 = d 1 g / d 0 g := by
    obtain ⟨y, z, _, _, hne, hGy, hGz⟩ := two_neighbors _ hg
    cases y with
    | inr f => simp [G, mbbGraph] at hGy
    | inl i =>
      cases z with
      | inr f => simp [G, mbbGraph] at hGz
      | inl j =>
        have hi : IsMinBidder d w i g := by simpa [G, mbbGraph] using hGy
        have hj : IsMinBidder d w j g := by simpa [G, mbbGraph] using hGz
        have hij : i ≠ j := fun h => hne (congrArg Sum.inl h)
        apply (div_eq_div_iff (hw 1).ne' (hd 0 g).ne').2
        rw [mul_comm (d 1 g)]
        change bid d w 0 g = bid d w 1 g
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact le_antisymm (hi 1) (hj 0)
        · exact le_antisymm (hj 1) (hi 0)
        · exact (hij rfl).elim
  obtain ⟨i, hi⟩ := agent_on_cycle
  obtain ⟨y, z, hy, hz, hne, hGy, hGz⟩ := two_neighbors _ hi
  cases y with
  | inl j => simp [G, mbbGraph] at hGy
  | inr g =>
    cases z with
    | inl j => simp [G, mbbGraph] at hGz
    | inr f =>
      exact hne (congrArg Sum.inr (hinj ((threshold_eq g hy).symm.trans (threshold_eq f hz))))

end FairDivision.ChoreMarkets
