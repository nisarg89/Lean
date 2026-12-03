import EF1FPO.StronglyPolynomial.Localize
import EF1FPO.StronglyPolynomial.Cutoff
import EF1FPO.StronglyPolynomial.TrialModel
import EF1FPO.StronglyPolynomial.Parametric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.DeriveFintype

/-! The fixed-parameter structural expansion for the clipped problem. Only the
active bundles depend on the trial parameter. Executable row evaluation is separate. -/

set_option autoImplicit false
open scoped BigOperators

namespace EF1FPO.V5DecisionSystem

open V5Localize V5Trial

inductive Primitive (I : Instance) where
  | floor | ceiling | gain (a j : I.Agent) (g : I.Good)
  deriving Fintype

variable {I : Instance}

private abbrev E (I : Instance) := Expr I.Agent (Primitive I)

private def terminal (p : Primitive I) : E I := .leaf ⟨none, p⟩

private def edge (a : I.Agent) (k : I.Agent × I.Good) : E I :=
  .leaf ⟨some k.1, .gain a k.1 k.2⟩

def psi (f : Factors I) : ℝ := max 2 (f.phi ^ 2)

noncomputable def zeta (f : Factors I) : ℝ := (psi f ^ (2 * I.n))⁻¹

noncomputable def trueCost (f : Factors I) : Primitive I → ℝ
  | .floor => Real.log (zeta f)
  | .ceiling => 0
  | .gain a j g => Real.log ((clauses f 0).gain a (j, g))

private noncomputable def bundle (f : Factors I) (a : I.Agent) (S : Finset I.Good) : E I := by
  classical
  exact (Finset.univ.filter ((clauses f 0).edge a S)).toList.foldr
    (fun k r => .max (edge a k) r) (terminal .floor)

/-- Finite proof model: no qualifying bundle gives the upper clip, and a
qualifying bundle with no rival gives the lower clip. -/
noncomputable def decisionSystem (f : Factors I) (t : ℝ) : System I.Agent (Primitive I) := by
  classical
  exact ⟨fun _ => .floor, fun _ => .ceiling, fun a =>
    (Finset.univ.filter ((clauses f t).active a)).toList.foldr
      (fun S r => .min (bundle f a S) r) (terminal .ceiling)⟩

private theorem le_fold_min {D : Type} (l : List D) (b : D → E I) (s : E I)
    (c : Primitive I → ℝ) (y : I.Weights) (x : ℝ) :
    x ≤ (l.foldr (fun d r => .min (b d) r) s).eval c y ↔
      x ≤ s.eval c y ∧ ∀ d ∈ l, x ≤ (b d).eval c y := by
  induction l with
  | nil => simp
  | cons d l ih => simp [Expr.eval, ih, and_left_comm]

private theorem le_fold_max {D : Type} (l : List D) (b : D → E I) (s : E I)
    (c : Primitive I → ℝ) (y : I.Weights) (x : ℝ) :
    x ≤ (l.foldr (fun d r => .max (b d) r) s).eval c y ↔
      x ≤ s.eval c y ∨ ∃ d ∈ l, x ≤ (b d).eval c y := by
  induction l with
  | nil => simp
  | cons d l ih => simp [Expr.eval, le_max_iff, ih, or_left_comm]

private theorem zeta_pos (f : Factors I) : 0 < zeta f :=
  inv_pos.mpr (pow_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)) _)

private theorem zeta_le_one (f : Factors I) : zeta f ≤ 1 := by
  have h : 1 ≤ psi f := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

private theorem gain_pos (f : Factors I) {t : ℝ} {a : I.Agent} {S : Finset I.Good}
    {k : I.Agent × I.Good} (hk : (clauses f t).edge a S k) :
    0 < (clauses f t).gain a k :=
  div_pos (mul_pos (f.rho_pos _) hk.2.2.2) (mul_pos (f.rho_pos _) hk.2.2.1)

private theorem le_bundle (f : Factors I) (t : ℝ) (y : I.Weights) (a : I.Agent)
    (S : Finset I.Good) :
    y a ≤ (bundle f a S).eval (trueCost f) y ↔
      Real.exp (y a) ≤ zeta f ∨ Holds (clauses f t) (fun j => Real.exp (y j)) a S := by
  classical
  rw [bundle, le_fold_max]
  change y a ≤ Real.log (zeta f) ∨ _ ↔ _
  rw [← @Real.exp_le_exp (y a) (Real.log (zeta f)), Real.exp_log (zeta_pos f)]
  apply or_congr Iff.rfl
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Holds]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  change y a ≤ y k.1 + Real.log ((clauses f t).gain a k) ↔
    Real.exp (y a) ≤ (clauses f t).gain a k * Real.exp (y k.1)
  have hg : 0 < (clauses f t).gain a k := gain_pos f (t := t) hk
  rw [← @Real.exp_le_exp (y a) (y k.1 + _), Real.exp_add, Real.exp_log hg, mul_comm]

-- Subsolutions need not be above the floor; a greatest subsolution must be.
private theorem trialFeasible_iff (f : Factors I) (t : ℝ) (y : I.Weights) :
    (decisionSystem f t).Feasible (trueCost f) y ↔
      (∀ a, Real.exp (y a) ≤ 1) ∧ ∀ a S, (clauses f t).active a S →
        (Real.exp (y a) ≤ zeta f ∨ Holds (clauses f t) (fun j => Real.exp (y j)) a S) := by
  classical
  change (∀ a, y a ≤ (decisionSystem f t).eval (trueCost f) y a) ↔ _
  have row (a : I.Agent) : y a ≤ (decisionSystem f t).eval (trueCost f) y a ↔
      Real.exp (y a) ≤ 1 ∧ ∀ S, (clauses f t).active a S →
        Real.exp (y a) ≤ zeta f ∨ Holds (clauses f t) (fun j => Real.exp (y j)) a S := by
    change y a ≤ min 0 (max (Real.log (zeta f))
      (((Finset.univ.filter ((clauses f t).active a)).toList.foldr
        (fun S r => .min (bundle f a S) r) (terminal .ceiling)).eval (trueCost f) y)) ↔ _
    simp only [le_min_iff, le_max_iff, le_fold_min, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and, le_bundle f t]
    change (y a ≤ 0 ∧ (y a ≤ Real.log (zeta f) ∨ y a ≤ 0 ∧ _)) ↔ _
    rw [← @Real.exp_le_exp (y a) 0, Real.exp_zero,
      ← @Real.exp_le_exp (y a) (Real.log (zeta f)), Real.exp_log (zeta_pos f)]
    exact ⟨fun ⟨hu, h⟩ => ⟨hu, fun S hS => h.elim Or.inl (fun h' => h'.2 S hS)⟩,
      fun ⟨hu, h⟩ => ⟨hu, Or.inr ⟨hu, h⟩⟩⟩
  exact ⟨fun h => ⟨fun a => ((row a).mp (h a)).1, fun a => ((row a).mp (h a)).2⟩,
    fun ⟨hu, h⟩ a => (row a).mpr ⟨hu a, h a⟩⟩

/-- Exponentiation carries greatest additive subsolutions to greatest clipped
multiplicative subsolutions, and conversely. -/
theorem trial_greatest_iff (f : Factors I) (t : ℝ) (y : I.Weights) :
    (decisionSystem f t).Greatest (trueCost f) y ↔
      IsGreatest {u | Clipped (clauses f t) (zeta f) u} (fun a => Real.exp (y a)) := by
  have log_feasible (u : I.Weights) (hu : Clipped (clauses f t) (zeta f) u) :
      (decisionSystem f t).Feasible (trueCost f) (fun a => Real.log (u a)) := by
    have hlog (a : I.Agent) : Real.exp (Real.log (u a)) = u a :=
      Real.exp_log ((zeta_pos f).trans_le (hu.1 a).1)
    have he : (fun a => Real.exp (Real.log (u a))) = u := funext hlog
    apply (trialFeasible_iff f t _).mpr
    simpa only [he, hlog] using And.intro (fun a => (hu.1 a).2) hu.2
  constructor
  · intro hy
    obtain ⟨hu, h⟩ := (trialFeasible_iff f t y).mp hy.1
    have hfloor : Clipped (clauses f t) (zeta f) (fun _ => zeta f) :=
      ⟨fun _ => ⟨le_rfl, zeta_le_one f⟩, fun _ _ _ => Or.inl le_rfl⟩
    refine ⟨⟨fun a => ⟨?_, hu a⟩, h⟩, ?_⟩
    · simpa only [Real.exp_log (zeta_pos f)] using
        Real.exp_le_exp.mpr (hy.2 _ (log_feasible _ hfloor) a)
    · intro u hu a
      simpa only [Real.exp_log ((zeta_pos f).trans_le (hu.1 a).1)] using
        Real.exp_le_exp.mpr (hy.2 _ (log_feasible u hu) a)
  · intro hy
    refine ⟨(trialFeasible_iff f t y).mpr ⟨fun a => (hy.1.1 a).2, hy.1.2⟩, ?_⟩
    intro x hx a
    obtain ⟨hu, h⟩ := (trialFeasible_iff f t x).mp hx
    let u : I.Weights := fun j => max (zeta f) (Real.exp (x j))
    have hclip : Clipped (clauses f t) (zeta f) u := by
      refine ⟨fun j => ⟨le_max_left _ _, max_le (zeta_le_one f) (hu j)⟩, ?_⟩
      intro j S hS
      rcases h j S hS with hj | ⟨k, hk, hle⟩
      · exact Or.inl (max_le le_rfl hj)
      · by_cases hj : Real.exp (x j) ≤ zeta f
        · exact Or.inl (max_le le_rfl hj)
        · exact Or.inr ⟨k, hk, (max_eq_right (le_of_not_ge hj)).le.trans
            (hle.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (gain_pos f hk).le))⟩
    exact Real.exp_le_exp.mp ((le_max_right (zeta f) (Real.exp (x a))).trans (hy.2 hclip a))

/-- On a fixed cutoff set, the positive rational total gives a strict root;
zero total makes the gate false for every trial parameter. -/
theorem strict_cutoff_root {G : Type} (S : Finset G) (a : G → ℚ) (scale : ℚ)
    (hs : 0 < scale) (hv : 0 ≤ ∑ g ∈ S, a g) :
    (∀ t : ℝ, ¬ V5Cutoff.bundleTest true (fun g => (scale : ℝ) * t * (a g : ℝ)) 1 S) ∨
      (0 < V5Parametric.positiveSumRoot scale (∑ g ∈ S, a g) ∧ ∀ t : ℝ,
        V5Cutoff.bundleTest true (fun g => (scale : ℝ) * t * (a g : ℝ)) 1 S ↔
          (V5Parametric.positiveSumRoot scale (∑ g ∈ S, a g) : ℝ) < t) := by
  have gate (t : ℝ) :
      V5Cutoff.bundleTest true (fun g => (scale : ℝ) * t * (a g : ℝ)) 1 S ↔
        1 < (scale : ℝ) * t * ((∑ g ∈ S, a g : ℚ) : ℝ) := by
    simp [V5Cutoff.bundleTest, Rat.cast_sum, Finset.mul_sum]
  rcases hv.eq_or_lt with hz | hp
  · exact Or.inl fun t => by simp [gate, ← hz]
  · have hpos : 0 < (scale : ℝ) * ((∑ g ∈ S, a g : ℚ) : ℝ) :=
      mul_pos (by exact_mod_cast hs) (by exact_mod_cast hp)
    refine Or.inr ⟨(V5Parametric.strictPositiveSum scale _ 0 hs hp).1, fun t => ?_⟩
    rw [gate, V5Parametric.positiveSumRoot, Rat.cast_inv, Rat.cast_mul,
      inv_lt_iff_one_lt_mul₀' hpos, mul_right_comm (scale : ℝ)]

end EF1FPO.V5DecisionSystem
