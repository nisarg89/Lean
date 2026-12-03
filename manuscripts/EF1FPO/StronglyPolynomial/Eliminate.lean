import EF1FPO.Core.Preparation
import EF1FPO.Core.Weights

/-! Bounded deletion loop for the retained agent-good pairs. -/

set_option autoImplicit false

namespace EF1FPO.V5Eliminate

abbrev Pair (I : Instance) := I.Agent × I.Good
abbrev Mask (I : Instance) := Finset (Pair I)
abbrev Step (I : Instance) := Mask I → (I.Agent → ℚ) ⊕ Pair I

variable (I : Instance)

def initial : Mask I := Finset.univ.filter (fun p => 0 < I.v p.1 p.2)

def working (s : Mask I) : Instance where
  n := I.n
  m := I.m
  hn := I.hn
  v i g := if (i, g) ∈ s then I.v i g else 0
  nonneg i g := by split <;> simp [I.nonneg]

structure Result where
  weights : I.Agent → ℚ
  remaining : Mask I
  deletions : ℕ

def DeletionSound : Prop :=
  ∀ (s : Mask I) (p : Pair I) (w : I.Weights),
    (working I s).IsGreatestFeasible I.cap w →
    (working I s).bid w p.1 p.2 < (working I s).price w p.2 →
    (working I (s.erase p)).IsGreatestFeasible I.cap w ∧
      ∀ g, (working I (s.erase p)).price w g = (working I s).price w g

variable {I : Instance} {mode : Bool}

structure Invariant (P : Preparation I mode) (s : Mask P.prepared) (w : I.Weights) : Prop where
  live : s ⊆ initial P.prepared
  private_live : ∀ i, (i, P.auxiliaryColumn i) ∈ s
  columns : ∀ g, ∃ i, (i, g) ∈ s
  original : P.prepared.IsGreatestFeasible P.prepared.cap w
  current : (working P.prepared s).IsGreatestFeasible P.prepared.cap w
  prices : ∀ g, (working P.prepared s).price w g = P.prepared.price w g

def StepSound (P : Preparation I mode) (step : Step P.prepared) : Prop :=
  ∀ (s : Mask P.prepared) (w : I.Weights), Invariant P s w →
    match step s with
    | .inl q => (working P.prepared s).IsGreatestFeasible P.prepared.cap (fun i => (q i : ℝ))
    | .inr p => p ∈ s ∧ (working P.prepared s).bid w p.1 p.2 < (working P.prepared s).price w p.2

def run (I : Instance) (step : Step I) : ℕ → Mask I → Option (Result I)
  | fuel, s => match step s with
    | .inl q => some ⟨q, s, 0⟩
    | .inr p => match fuel with
      | 0 => none
      | k + 1 => (run I step k (s.erase p)).map (fun r => { r with deletions := r.deletions + 1 })

def eliminate (P : Preparation I mode) (step : Step P.prepared) : Option (Result P.prepared) :=
  run P.prepared step (initial P.prepared).card (initial P.prepared)

theorem working_erase_value (I : Instance) (s : Mask I) (p : Pair I) (i : I.Agent) (g : I.Good) :
    (working I (s.erase p)).v i g = if i = p.1 ∧ g = p.2 then 0 else (working I s).v i g := by
  rcases p with ⟨a, b⟩
  simp only [working, Finset.mem_erase]
  by_cases h : i = a ∧ g = b <;> simp [h]

private theorem working_initial_semantics (I : Instance) (w : I.Weights) :
    ((working I (initial I)).IsGreatestFeasible I.cap w ↔ I.IsGreatestFeasible I.cap w) ∧
    ∀ g, (working I (initial I)).price w g = I.price w g := by
  cases I with
  | mk n m hn v nonneg =>
    let I : Instance := ⟨n, m, hn, v, nonneg⟩
    let J := working I (initial I)
    let Table := {q : Fin n → Fin m → ℚ // ∀ i g, 0 ≤ q i g}
    let inst (q : Table) : Instance := ⟨n, m, hn, q.1, q.2⟩
    let a : Table := ⟨J.v, J.nonneg⟩
    let b : Table := ⟨v, nonneg⟩
    have heq : a = b := by
      apply Subtype.ext
      funext i g
      change J.v i g = v i g
      by_cases hv : 0 < v i g
      · have hm : (i, g) ∈ initial I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        change (if (i, g) ∈ initial I then v i g else 0) = _
        rw [ite_eq_left hm]
      · have hm : (i, g) ∉ initial I := fun h => hv (Finset.mem_filter.mp h).2
        change (if (i, g) ∈ initial I then v i g else 0) = _
        rw [ite_eq_right hm]
        exact le_antisymm (nonneg i g) (le_of_not_gt hv)
    constructor
    · change (inst a).IsGreatestFeasible I.cap w ↔ (inst b).IsGreatestFeasible I.cap w
      rw [heq]
    · intro g
      change (inst a).price w g = (inst b).price w g
      rw [heq]

theorem invariant_initial (P : Preparation I mode) (hP : P.IsPreparation) {w : I.Weights}
    (hw : P.prepared.IsGreatestFeasible P.prepared.cap w) : Invariant P (initial P.prepared) w := by
  refine ⟨fun _ hp => hp, ?_, ?_, hw, ?_, ?_⟩
  · intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change 0 < P.v i (P.auxiliaryColumn i)
    rw [hP.2.2.2 i i]
    norm_num
  · intro g
    obtain ⟨i, hi⟩ := P.prepared_positive_goods hP g
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · exact (working_initial_semantics P.prepared w).1.mpr hw
  · exact (working_initial_semantics P.prepared w).2

theorem invariant_erase (P : Preparation I mode) (hP : P.IsPreparation)
    (delete : DeletionSound P.prepared) {s : Mask P.prepared} {w : I.Weights}
    (h : Invariant P s w) (p : Pair P.prepared)
    (miss : (working P.prepared s).bid w p.1 p.2 < (working P.prepared s).price w p.2) :
    Invariant P (s.erase p) w := by
  let J := working P.prepared s
  have hw : J.Positive w := h.current.1.1
  obtain ⟨hnew, hprices⟩ := delete s p w h.current miss
  refine ⟨(Finset.erase_subset _ _).trans h.live, ?_, ?_, h.original, hnew,
    fun g => (hprices g).trans (h.prices g)⟩
  · intro i
    refine Finset.mem_erase.mpr ⟨?_, h.private_live i⟩
    intro hp
    rw [← hp] at miss
    apply (not_lt_of_ge ?_) miss
    apply ((J.highest_bidder_iff_bid_eq_price w i (P.auxiliaryColumn i)).mp ?_).ge
    intro j
    by_cases hj : j = i
    · subst j
      exact le_rfl
    · have hzero : J.v j (P.auxiliaryColumn i) = 0 := by
        change (if ((j, P.auxiliaryColumn i) : Pair P.prepared) ∈ s
          then P.v j (P.auxiliaryColumn i) else 0) = 0
        split
        · exact (hP.2.2.2 j i).trans (ite_eq_right hj)
        · rfl
      have hnonneg : 0 ≤ J.value i (P.auxiliaryColumn i) := by
        exact_mod_cast J.nonneg i (P.auxiliaryColumn i)
      change w j * (J.v j (P.auxiliaryColumn i) : ℝ) ≤ w i * J.value i (P.auxiliaryColumn i)
      rw [hzero, Rat.cast_zero, mul_zero]
      exact mul_nonneg (hw i).le hnonneg
  · intro g
    obtain ⟨i, hi⟩ := h.columns g
    have hiPos : 0 < J.v i g := by
      have hval := (Finset.mem_filter.mp (h.live hi)).2
      simpa [J, working, hi] using hval
    have hbid : 0 < J.bid w i g := mul_pos (hw i) (by exact_mod_cast hiPos)
    obtain ⟨j, hj⟩ := J.exists_highest_bidder w g
    have hprice := (J.highest_bidder_iff_bid_eq_price w j g).mp hj
    have hjLive : (j, g) ∈ s := by
      by_contra hjNo
      have hval : J.v j g = 0 := by
        change (if ((j, g) : Pair P.prepared) ∈ s then P.prepared.v j g else 0) = 0
        split
        · rename_i hmem
          exact (hjNo hmem).elim
        · rfl
      have hzero : J.bid w j g = 0 := by
        exact mul_eq_zero.mpr (.inr (Rat.cast_eq_zero.mpr hval))
      exact (lt_irrefl 0) (hzero ▸ hbid.trans_le (hj i))
    refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjLive⟩⟩
    intro hp
    rw [← hp] at miss
    exact (ne_of_lt miss) hprice

theorem run_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (delete : DeletionSound P.prepared) (step : Step P.prepared) (hs : StepSound P step)
    (fuel : ℕ) (s : Mask P.prepared) (w : I.Weights) (h : Invariant P s w) (bound : s.card ≤ fuel) :
    ∃ r, run P.prepared step fuel s = some r ∧ r.remaining ⊆ s ∧
      r.deletions + r.remaining.card = s.card ∧ Invariant P r.remaining (fun i => (r.weights i : ℝ)) := by
  induction fuel generalizing s with
  | zero =>
    cases he : step s with
    | inl q =>
      have hq := hs s w h
      rw [he] at hq
      have heq : (fun i => (q i : ℝ)) = w :=
        le_antisymm (h.current.2 hq.1) (hq.2 h.current.1)
      exact ⟨⟨q, s, 0⟩, by simp [run, he], fun _ hp => hp, Nat.zero_add _, heq.symm ▸ h⟩
    | inr p =>
      have hp := hs s w h
      rw [he] at hp
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨p, hp.1⟩
      omega
  | succ k ih =>
    cases he : step s with
    | inl q =>
      have hq := hs s w h
      rw [he] at hq
      have heq : (fun i => (q i : ℝ)) = w :=
        le_antisymm (h.current.2 hq.1) (hq.2 h.current.1)
      exact ⟨⟨q, s, 0⟩, by simp [run, he], fun _ hp => hp, Nat.zero_add _, heq.symm ▸ h⟩
    | inr p =>
      have hp := hs s w h
      rw [he] at hp
      have hcard := Finset.card_erase_add_one hp.1
      have hbound : (s.erase p).card ≤ k := by omega
      obtain ⟨r, hr, hsub, hnum, hinv⟩ := ih (s.erase p)
        (invariant_erase P hP delete h p hp.2) hbound
      refine ⟨{ r with deletions := r.deletions + 1 }, by simp [run, he, hr],
        hsub.trans (Finset.erase_subset _ _), ?_, hinv⟩
      change r.deletions + 1 + r.remaining.card = s.card
      omega

theorem eliminate_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (delete : DeletionSound P.prepared) (step : Step P.prepared) (hs : StepSound P step) :
    ∃ r, eliminate P step = some r ∧ r.deletions + r.remaining.card = (initial P.prepared).card ∧
      r.deletions ≤ P.prepared.n * P.prepared.m ∧
      Invariant P r.remaining (fun i => (r.weights i : ℝ)) := by
  have hpos : P.prepared.Positive P.prepared.cap := fun _ => by norm_num [Instance.cap]
  obtain ⟨w, hw, _, _⟩ := P.prepared.greatest_weights P.prepared.cap hpos (P.prepared_cap_covers hP)
  obtain ⟨r, hr, _, hcount, hinv⟩ := run_correct P hP delete step hs _ _ w
    (invariant_initial P hP hw) le_rfl
  have hdim : (initial P.prepared).card ≤ P.prepared.n * P.prepared.m := by
    simpa [Pair, Fintype.card_prod] using (initial P.prepared).card_le_univ
  exact ⟨r, hr, hcount, by omega, hinv⟩

end EF1FPO.V5Eliminate
