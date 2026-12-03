import EF1FPO.StronglyPolynomial.TrialModel
import EF1FPO.Core.Cutoff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Bool.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replay of spending tests on finite min–max expressions. The set of coordinates
that may increase together is pruned only at tight outputs. -/

set_option autoImplicit false

namespace EF1FPO.V5Replay

noncomputable section

open V5Trial
open scoped BigOperators Topology

variable {ι κ α : Type*}

def minMark [LinearOrder α] (a b : α) (m n : Bool) : Bool :=
  if a < b then m else if b < a then n else m && n

def maxMark [LinearOrder α] (a b : α) (m n : Bool) : Bool :=
  if a < b then n else if b < a then m else m || n

def mark [LinearOrder α] [Add α] (c : κ → α) (y : ι → α) (s : ι → Bool) : Expr ι κ → Bool
  | .leaf l => l.target.elim false s
  | .min a b => minMark (a.eval c y) (b.eval c y) (mark c y s a) (mark c y s b)
  | .max a b => maxMark (a.eval c y) (b.eval c y) (mark c y s a) (mark c y s b)

def bump (y : ι → ℝ) (s : ι → Bool) (δ : ℝ) (i : ι) : ℝ :=
  y i + if s i then δ else 0

def prune [DecidableEq ι] [LinearOrder α] [Add α] (G : System ι κ)
    (c : κ → α) (y : ι → α)
    (S : Finset ι) : Finset ι :=
  S.filter (fun i => y i ≠ G.eval c y i ∨ mark c y (fun j => decide (j ∈ S)) (G.expr i))

def survivors [Fintype ι] [DecidableEq ι] [LinearOrder α] [Add α]
    (G : System ι κ) (c : κ → α) (y : ι → α) :
    Finset ι := (prune G c y)^[Fintype.card ι] Finset.univ

def Pass [Fintype ι] [DecidableEq ι] (G : System ι κ) (c : κ → ℝ) (y : ι → ℝ) : Prop :=
  G.Feasible c y ∧ survivors G c y = ∅

def accepts [Fintype ι] [DecidableEq ι] [LinearOrder α] [Add α]
    (G : System ι κ) (c : κ → α) (y : ι → α) : Bool :=
  decide (Finset.univ.filter (fun i => ¬ y i ≤ G.eval c y i) = ∅) &&
    decide (survivors G c y = ∅)
def formValue (c : κ → ℝ) (p : List κ) : ℝ := (p.map c).sum

def leafForm (p : ι → List κ) (l : Leaf ι κ) : List κ :=
  l.cost :: l.target.elim [] p

def evalPair (c : κ → ℝ) (y : ι → ℝ) (s : ι → Bool) : Expr ι κ → ℝ ×ₗ Bool
  | .leaf l => toLex (l.eval c y, l.target.elim false s)
  | .min a b => min (evalPair c y s a) (evalPair c y s b)
  | .max a b => max (evalPair c y s a) (evalPair c y s b)

def SameOrders (k : ℕ) (c d : κ → ℝ) : Prop :=
  ∀ p q : List κ, p.length ≤ k + 1 → q.length ≤ k + 1 →
    (formValue c p ≤ formValue c q ↔ formValue d p ≤ formValue d q)
def comparison [DecidableEq κ] (p q : List κ) (e : κ) : ℤ :=
  (p.count e : ℤ) - (q.count e : ℤ)

theorem accepts_iff_pass [Fintype ι] [DecidableEq ι] (G : System ι κ) (c : κ → ℝ)
    (y : ι → ℝ) : accepts G c y = true ↔ Pass G c y := by
  simp [accepts, Pass, System.Feasible, Finset.filter_eq_empty_iff, Pi.le_def]
private theorem step_order {a b δ : ℝ} (m n : Bool) (hδ : 0 ≤ δ)
    (h : δ ≤ b - a) : a + (if m then δ else 0) ≤ b + (if n then δ else 0) := by
  cases m <;> cases n <;> simp <;> linarith

private theorem min_step (a b : ℝ) (m n : Bool) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), min (a + (if m then δ else 0)) (b + (if n then δ else 0)) =
      min a b + (if minMark a b m n then δ else 0) := by
  rcases lt_trichotomy a b with h | rfl | h
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with δ hδ
    rw [min_eq_left (step_order m n hδ.1.le hδ.2.le), min_eq_left h.le]
    simp [minMark, h]
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    cases m <;> cases n <;> simp [minMark, min_eq_left, min_eq_right, hδ.le]
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with δ hδ
    rw [min_eq_right (step_order n m hδ.1.le hδ.2.le), min_eq_right h.le]
    simp [minMark, h, not_lt_of_ge h.le]

private theorem max_step (a b : ℝ) (m n : Bool) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), max (a + (if m then δ else 0)) (b + (if n then δ else 0)) =
      max a b + (if maxMark a b m n then δ else 0) := by
  rcases lt_trichotomy a b with h | rfl | h
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with δ hδ
    rw [max_eq_right (step_order m n hδ.1.le hδ.2.le), max_eq_right h.le]
    simp [maxMark, h]
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    cases m <;> cases n <;> simp [maxMark, max_eq_left, max_eq_right, hδ.le]
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with δ hδ
    rw [max_eq_left (step_order n m hδ.1.le hδ.2.le), max_eq_left h.le]
    simp [maxMark, h, not_lt_of_ge h.le]

theorem mark_eventually (e : Expr ι κ) (c : κ → ℝ) (y : ι → ℝ) (s : ι → Bool) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      e.eval c (bump y s δ) = e.eval c y + (if mark c y s e then δ else 0) := by
  induction e with
  | leaf l =>
    filter_upwards with δ
    cases h : l.target <;> simp [Expr.eval, Leaf.eval, h, mark, bump] <;> ring
  | min a b ha hb =>
    filter_upwards [ha, hb, min_step (a.eval c y) (b.eval c y) (mark c y s a) (mark c y s b)]
      with δ hδa hδb hδ
    simp only [Expr.eval, hδa, hδb, mark]
    exact hδ
  | max a b ha hb =>
    filter_upwards [ha, hb, max_step (a.eval c y) (b.eval c y) (mark c y s a) (mark c y s b)]
      with δ hδa hδb hδ
    simp only [Expr.eval, hδa, hδb, mark]
    exact hδ

theorem mark_upper (e : Expr ι κ) (c : κ → ℝ) (x y : ι → ℝ) (s : ι → Bool)
    (δ : ℝ) (hδ : 0 < δ) (h : ∀ i, x i ≤ y i + δ)
    (hs : ∀ i, s i = false → x i < y i + δ) :
    e.eval c x ≤ e.eval c y + δ ∧
      (mark c y s e = false → e.eval c x < e.eval c y + δ) := by
  induction e with
  | leaf l =>
    cases hl : l.target with
    | none => simp [Expr.eval, Leaf.eval, hl, mark, hδ.le, hδ]
    | some i =>
      simp only [Expr.eval, Leaf.eval, hl, mark, Option.elim_some]
      exact ⟨by linarith [h i], fun hi => by linarith [hs i hi]⟩
  | min a b ha hb =>
    simp only [Expr.eval, mark]
    refine ⟨?_, ?_⟩
    · rcases le_total (a.eval c y) (b.eval c y) with ht' | ht'
      · rw [min_eq_left ht']; exact (min_le_left _ _).trans ha.1
      · rw [min_eq_right ht']; exact (min_le_right _ _).trans hb.1
    · intro hm
      rcases lt_trichotomy (a.eval c y) (b.eval c y) with ht | ht | ht
      · rw [min_eq_left ht.le]
        exact (min_le_left _ _).trans_lt (ha.2 (by simpa [minMark, ht] using hm))
      · rw [min_eq_left ht.le]
        simp only [minMark, ht, lt_self_iff_false, ite_false, Bool.and_eq_false_iff] at hm
        exact hm.elim (fun hm => (min_le_left _ _).trans_lt (ha.2 hm))
          (fun hm => (min_le_right _ _).trans_lt (by simpa only [← ht] using hb.2 hm))
      · rw [min_eq_right ht.le]
        exact (min_le_right _ _).trans_lt (hb.2 (by simpa [minMark, ht, not_lt_of_ge ht.le] using hm))
  | max a b ha hb =>
    simp only [Expr.eval, mark]
    refine ⟨max_le ((ha.1).trans (add_le_add_left (le_max_left _ _) δ))
      ((hb.1).trans (add_le_add_left (le_max_right _ _) δ)), ?_⟩
    intro hm
    rcases lt_trichotomy (a.eval c y) (b.eval c y) with ht | ht | ht
    · rw [max_eq_right ht.le]
      exact max_lt ((ha.1).trans_lt (add_lt_add_left ht δ))
        (hb.2 (by simpa [maxMark, ht] using hm))
    · rw [max_eq_left ht.ge]
      simp only [maxMark, ht, lt_self_iff_false, ite_false, Bool.or_eq_false_iff] at hm
      exact max_lt (ha.2 hm.1) (by simpa only [← ht] using hb.2 hm.2)
    · rw [max_eq_left ht.le]
      exact max_lt (ha.2 (by simpa [maxMark, ht, not_lt_of_ge ht.le] using hm))
        ((hb.1).trans_lt (add_lt_add_left ht δ))

private theorem prune_subset [DecidableEq ι] (G : System ι κ) (c : κ → ℝ)
    (y : ι → ℝ) (S : Finset ι) : prune G c y S ⊆ S := Finset.filter_subset _ _

private theorem iterate_fixed [DecidableEq ι] (G : System ι κ) (c : κ → ℝ) (y : ι → ℝ)
    (n : ℕ) (S : Finset ι) (hn : S.card ≤ n) :
    prune G c y ((prune G c y)^[n] S) = (prune G c y)^[n] S := by
  induction n generalizing S with
  | zero =>
      have h : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      simp [h, prune]
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      by_cases h : prune G c y S = S
      · rw [h, Function.iterate_fixed h n]
        exact h
      · exact ih _ (Nat.le_of_lt_succ ((Finset.card_lt_card
          (ssubset_of_subset_of_ne (prune_subset G c y S) h)).trans_le hn))

theorem survivors_fixed [Fintype ι] [DecidableEq ι] (G : System ι κ)
    (c : κ → ℝ) (y : ι → ℝ) :
    prune G c y (survivors G c y) = survivors G c y := by
  exact iterate_fixed G c y _ _ (by simp)

theorem survivor_increase [DecidableEq ι] [Finite ι] (G : System ι κ) (c : κ → ℝ)
    (y : ι → ℝ) (hy : G.Feasible c y) (S : Finset ι) (hS : prune G c y S = S) :
    ∃ δ > 0, G.Feasible c (bump y (fun i => decide (i ∈ S)) δ) := by
  let s : ι → Bool := fun i => decide (i ∈ S)
  have hpoint (i : ι) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), bump y s δ i ≤ G.eval c (bump y s δ) i := by
    by_cases hT : y i = G.eval c y i
    · filter_upwards [self_mem_nhdsWithin, mark_eventually (G.expr i) c y s] with δ
        (hδ : 0 < δ) hE
      change G.eval c (bump y s δ) i = G.eval c y i + _ at hE
      rw [hE, ← hT]
      by_cases hi : i ∈ S
      · have hm : y i ≠ G.eval c y i ∨ mark c y s (G.expr i) :=
          (Finset.mem_filter.mp (hS.symm ▸ hi : i ∈ prune G c y S)).2
        simp [hT] at hm
        have hs : s i = true := by simp [s, hi]
        simp [bump, hs, hm]
      · have hs : s i = false := by simp [s, hi]
        simp [bump, hs]
        split <;> linarith
    · have hslack : 0 < G.eval c y i - y i := sub_pos.mpr (lt_of_le_of_ne (hy i) hT)
      filter_upwards [Ioo_mem_nhdsGT hslack, mark_eventually (G.expr i) c y s] with δ hδ hE
      change G.eval c (bump y s δ) i = G.eval c y i + _ at hE
      rw [hE, bump]
      have hpos := hδ.1
      have hgap := hδ.2
      split <;> split <;> linarith
  have hall := Filter.eventually_all.mpr hpoint
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact Filter.Eventually.exists (Filter.Eventually.and hpos hall)

theorem positive_max_survives [Fintype ι] [DecidableEq ι] (G : System ι κ) (c : κ → ℝ)
    (x y : ι → ℝ) (hx : G.Feasible c x) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ i, x i ≤ y i + δ) :
    ∀ i, x i = y i + δ → i ∈ survivors G c y := by
  have step (S : Finset ι) (hS : ∀ i, x i = y i + δ → i ∈ S) :
      ∀ i, x i = y i + δ → i ∈ prune G c y S := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨hS i hi, Classical.or_iff_not_imp_left.mpr ?_⟩
    intro ht
    have hTie : y i = G.eval c y i := not_not.mp ht
    have hstrict (j : ι) (hj : decide (j ∈ S) = false) : x j < y j + δ :=
      lt_of_le_of_ne (h j) (fun he => by simp [hS j he] at hj)
    by_contra! hm
    have hsmall := (mark_upper (G.expr i) c x y _ δ hδ h hstrict).2 (Bool.eq_false_of_ne_true hm)
    change G.eval c x i < G.eval c y i + δ at hsmall
    linarith [hx i]
  have every (n : ℕ) : ∀ i, x i = y i + δ → i ∈ (prune G c y)^[n] Finset.univ := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
  exact every _

theorem pass_iff_greatest [Fintype ι] [DecidableEq ι] (G : System ι κ) (c : κ → ℝ)
    (y : ι → ℝ) : Pass G c y ↔ G.Greatest c y := by
  constructor
  · rintro ⟨hy, hS⟩
    refine ⟨hy, fun x hx i => ?_⟩
    by_contra! hi
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun j => x j - y j)
    have hbound (l : ι) := Finset.le_sup' (fun j => x j - y j) (Finset.mem_univ l)
    simp only [hj] at hbound
    have hpos : 0 < x j - y j := by linarith [hbound i]
    have hmem := positive_max_survives G c x y hx _ hpos (fun l => by linarith [hbound l])
      j (by ring)
    simp [hS] at hmem
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, Finset.not_nonempty_iff_eq_empty.mp ?_⟩
    rintro ⟨i, hi⟩
    obtain ⟨δ, hδ, h⟩ := survivor_increase G c y hy _ (survivors_fixed G c y)
    have hi' := hmax _ h i
    have hi'' : y i + δ ≤ y i := by simpa [bump, hi] using hi'
    linarith

theorem paired_cutoff {g : Type} [DecidableEq g] (goods : Finset g)
    (hgoods : goods.Nonempty) (level : g → ℝ ×ₗ Bool) (cost : Finset g → ℝ ×ₗ Bool)
    (anti : ∀ A B : Finset g, A.Nonempty → A ⊆ B → B ⊆ goods → cost B ≤ cost A)
    (hb : (goods.powerset.erase ∅).Nonempty) :
    (goods.powerset.erase ∅).inf' hb (EF1FPO.subsetScore level cost) =
      goods.inf' hgoods (fun i => max (cost (EF1FPO.cutoff goods level i)) (level i)) :=
  EF1FPO.cutoff_minimum goods hgoods level cost anti hb

theorem leaf_form_value (c : κ → ℝ) (p : ι → List κ) (l : Leaf ι κ) :
    formValue c (leafForm p l) = l.eval c (fun i => formValue c (p i)) := by
  cases h : l.target <;> simp [formValue, leafForm, Leaf.eval, h, add_comm]

private theorem sum_count_univ [Fintype κ] [DecidableEq κ] (p : List κ) :
    (∑ e : κ, p.count e) = p.length := by
  rw [← List.sum_toFinset_count_eq_length p]
  exact (Finset.sum_subset (Finset.subset_univ _) (by
    intro i _ hi; exact List.count_eq_zero.mpr (by simpa using hi))).symm

theorem comparison_spec [Fintype κ] [DecidableEq κ] (c : κ → ℝ) (p q : List κ) (k : ℕ)
    (hp : p.length ≤ k + 1) (hq : q.length ≤ k + 1) :
    (∑ e, (comparison p q e : ℝ) * c e) = formValue c p - formValue c q ∧
      (∑ e, (comparison p q e).natAbs) ≤ 2*k + 2 := by
  have hsum (l : List κ) : (∑ e : κ, (l.count e : ℝ) * c e) = formValue c l := by
    unfold formValue
    rw [Finset.sum_list_map_count]
    simp only [nsmul_eq_mul]
    exact (Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      simp [List.count_eq_zero.mpr (by simpa using hi : i ∉ l)])).symm
  constructor
  · simp only [comparison, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, hsum]
  · calc
      _ ≤ ∑ e : κ, (p.count e + q.count e) := by
        apply Finset.sum_le_sum
        intro e _
        simpa [comparison, sub_eq_add_neg] using Int.natAbs_add_le (p.count e : ℤ) (-(q.count e : ℤ))
      _ = p.length + q.length := by rw [Finset.sum_add_distrib, sum_count_univ, sum_count_univ]
      _ ≤ 2*k + 2 := by omega


private theorem min_pair (a b : ℝ) (m n : Bool) :
    min (toLex (a, m)) (toLex (b, n)) = toLex (min a b, minMark a b m n) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [min_eq_left (Prod.Lex.toLex_le_toLex.mpr (Or.inl h)), min_eq_left h.le]
    simp [minMark, h]
  · cases m <;> cases n <;>
      simp [minMark, min_eq_left, min_eq_right, Prod.Lex.toLex_le_toLex]
  · rw [min_eq_right (Prod.Lex.toLex_le_toLex.mpr (Or.inl h)), min_eq_right h.le]
    simp [minMark, h, not_lt_of_ge h.le]

private theorem max_pair (a b : ℝ) (m n : Bool) :
    max (toLex (a, m)) (toLex (b, n)) = toLex (max a b, maxMark a b m n) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [max_eq_right (Prod.Lex.toLex_le_toLex.mpr (Or.inl h)), max_eq_right h.le]
    simp [maxMark, h]
  · cases m <;> cases n <;>
      simp [maxMark, max_eq_left, max_eq_right, Prod.Lex.toLex_le_toLex]
  · rw [max_eq_left (Prod.Lex.toLex_le_toLex.mpr (Or.inl h)), max_eq_left h.le]
    simp [maxMark, h, not_lt_of_ge h.le]

theorem mark_pair (e : Expr ι κ) (c : κ → ℝ) (y : ι → ℝ) (s : ι → Bool) :
    evalPair c y s e = toLex (e.eval c y, mark c y s e) := by
  induction e with
  | leaf l => rfl
  | min a b ha hb => rw [evalPair, ha, hb, min_pair, Expr.eval, mark]
  | max a b ha hb => rw [evalPair, ha, hb, max_pair, Expr.eval, mark]

private theorem expression_replay (e : Expr ι κ) (c d : κ → ℝ) (p : ι → List κ)
    (P : List κ → Prop) (hleaf : ∀ l : Leaf ι κ, P (leafForm p l))
    (ho : ∀ u v, P u → P v → (formValue c u ≤ formValue c v ↔ formValue d u ≤ formValue d v))
    (s : ι → Bool) :
    ∃ f : List κ, P f ∧
      e.eval c (fun i => formValue c (p i)) = formValue c f ∧
      e.eval d (fun i => formValue d (p i)) = formValue d f ∧
      mark c (fun i => formValue c (p i)) s e = mark d (fun i => formValue d (p i)) s e := by
  induction e with
  | leaf l =>
    exact ⟨leafForm p l, hleaf l, (leaf_form_value c p l).symm, (leaf_form_value d p l).symm, rfl⟩
  | min a b ha hb =>
    obtain ⟨fa, hfa, hac, had, ham⟩ := ha
    obtain ⟨fb, hfb, hbc, hbd, hbm⟩ := hb
    have hab := ho fa fb hfa hfb
    have hba := ho fb fa hfb hfa
    have hab' := not_congr hba
    have hba' := not_congr hab
    simp only [not_le] at hab' hba'
    have hm : mark c (fun i => formValue c (p i)) s (.min a b) =
        mark d (fun i => formValue d (p i)) s (.min a b) := by
      simp only [mark, minMark, hac, had, hbc, hbd, ham, hbm, hab', hba']
    by_cases h : formValue c fa ≤ formValue c fb
    · exact ⟨fa, hfa, by simp [Expr.eval, hac, hbc, min_eq_left h],
        by simp [Expr.eval, had, hbd, min_eq_left (hab.mp h)], hm⟩
    · exact ⟨fb, hfb, by simp [Expr.eval, hac, hbc, min_eq_right (le_of_not_ge h)],
        by simp [Expr.eval, had, hbd, min_eq_right (le_of_not_ge (mt hab.mpr h))], hm⟩
  | max a b ha hb =>
    obtain ⟨fa, hfa, hac, had, ham⟩ := ha
    obtain ⟨fb, hfb, hbc, hbd, hbm⟩ := hb
    have hab := ho fa fb hfa hfb
    have hba := ho fb fa hfb hfa
    have hab' := not_congr hba
    have hba' := not_congr hab
    simp only [not_le] at hab' hba'
    have hm : mark c (fun i => formValue c (p i)) s (.max a b) =
        mark d (fun i => formValue d (p i)) s (.max a b) := by
      simp only [mark, maxMark, hac, had, hbc, hbd, ham, hbm, hab', hba']
    by_cases h : formValue c fa ≤ formValue c fb
    · exact ⟨fb, hfb, by simp [Expr.eval, hac, hbc, max_eq_right h],
        by simp [Expr.eval, had, hbd, max_eq_right (hab.mp h)], hm⟩
    · exact ⟨fa, hfa, by simp [Expr.eval, hac, hbc, max_eq_left (le_of_not_ge h)],
        by simp [Expr.eval, had, hbd, max_eq_left (le_of_not_ge (mt hab.mpr h))], hm⟩

/-- It suffices to preserve the orders of an explicit family containing all leaves and output forms. -/
theorem path_replay_on [Fintype ι] [DecidableEq ι] (G : System ι κ) (c d : κ → ℝ) (p : ι → List κ)
    (P : List κ → Prop) (hleaf : ∀ l : Leaf ι κ, P (leafForm p l)) (hpath : ∀ i, P (p i))
    (horder : ∀ u v, P u → P v → (formValue c u ≤ formValue c v ↔ formValue d u ≤ formValue d v)) :
    Pass G c (fun i => formValue c (p i)) ↔ Pass G d (fun i => formValue d (p i)) := by
  let yc : ι → ℝ := fun i => formValue c (p i)
  let yd : ι → ℝ := fun i => formValue d (p i)
  have checks (i : ι) (s : ι → Bool) :
      (yc i ≤ G.eval c yc i ↔ yd i ≤ G.eval d yd i) ∧
      (yc i = G.eval c yc i ↔ yd i = G.eval d yd i) ∧
      mark c yc s (G.expr i) = mark d yd s (G.expr i) := by
    obtain ⟨f, hf, hc, hd, hm⟩ := expression_replay (G.expr i) c d p P hleaf horder s
    change G.eval c yc i = formValue c f at hc
    change G.eval d yd i = formValue d f at hd
    refine ⟨?_, ?_, hm⟩
    · rw [hc, hd]
      exact horder _ _ (hpath i) hf
    · rw [hc, hd, le_antisymm_iff, le_antisymm_iff]
      exact and_congr (horder _ _ (hpath i) hf) (horder _ _ hf (hpath i))
  have hfeas : G.Feasible c yc ↔ G.Feasible d yd :=
    forall_congr' fun i => (checks i (fun _ => false)).1
  have hprune : prune G c yc = prune G d yd := by
    funext S
    ext i
    obtain ⟨_, ht, hm⟩ := checks i (fun j => decide (j ∈ S))
    simp only [prune, Finset.mem_filter, ne_eq, ht, hm]
  unfold Pass survivors
  exact and_congr hfeas (by rw [hprune])

theorem path_replay [Fintype ι] [DecidableEq ι] (G : System ι κ) (c d : κ → ℝ)
    (p : ι → List κ) (k : ℕ) (hp : ∀ i, (p i).length ≤ k) (horder : SameOrders k c d) :
    Pass G c (fun i => formValue c (p i)) ↔ Pass G d (fun i => formValue d (p i)) := by
  refine path_replay_on G c d p (fun f => f.length ≤ k + 1) ?_
    (fun i => (hp i).trans (Nat.le_succ k)) horder
  intro l
  cases h : l.target with
  | none => simp [leafForm, h]
  | some i => simpa [leafForm, h] using Nat.succ_le_succ (hp i)

theorem differing_replay_comparison [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : System ι κ) (c d : κ → ℝ) (p : ι → List κ) (k : ℕ)
    (hp : ∀ i, (p i).length ≤ k)
    (h : ¬ (Pass G c (fun i => formValue c (p i)) ↔ Pass G d (fun i => formValue d (p i)))) :
    ∃ a : κ → ℤ, (∑ e, (a e).natAbs) ≤ 2*k + 2 ∧
      ¬ ((∑ e, (a e : ℝ) * c e) ≤ 0 ↔ (∑ e, (a e : ℝ) * d e) ≤ 0) := by
  have ho : ¬ SameOrders k c d := fun ho => h (path_replay G c d p k hp ho)
  simp only [SameOrders, not_forall] at ho

  obtain ⟨u, v, hu, hv, hbad⟩ := ho
  obtain ⟨hc, hb⟩ := comparison_spec c u v k hu hv
  obtain ⟨hd, _⟩ := comparison_spec d u v k hu hv
  exact ⟨comparison u v, hb, by simpa only [hc, hd, sub_nonpos] using hbad⟩

end

end EF1FPO.V5Replay
