import EF1FPO.Core.RationalBounds
import EF1FPO.StronglyPolynomial.TrialModel

/-! The final limit of a fixed path-name replay, and exact rational readout. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace EF1FPO.V5SolverLimit

variable {ι κ : Type*}

noncomputable def pathSums (p : ι → List κ) (c : κ → ℝ) (i : ι) : ℝ := (p i |>.map c).sum

noncomputable def perturb (c v : κ → ℝ) (ε : ℝ) (e : κ) : ℝ := c e + ε * v e

theorem continuous_pathSums (p : ι → List κ) : Continuous (pathSums p) := by
  have h (l : List κ) : Continuous (fun c : κ → ℝ => (l.map c).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons e l ih => exact (continuous_apply e).add ih
  exact continuous_pi fun i => h (p i)

theorem greatest_of_positive_replay
    (F : (κ → ℝ) → (ι → ℝ) → (ι → ℝ))
    (hmono : ∀ x, Monotone (fun c => F c x))
    (hcont : ∀ i, Continuous (fun z : (κ → ℝ) × (ι → ℝ) => F z.1 z.2 i))
    (p : ι → List κ) (c v : κ → ℝ) (hv : ∀ e, 0 ≤ v e)
    (hreplay : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsGreatest {x | x ≤ F (perturb c v ε) x} (pathSums p (perturb c v ε))) :
    IsGreatest {x | x ≤ F c x} (pathSums p c) := by
  have hperturb : Continuous (perturb c v) := continuous_pi fun e =>
    continuous_const.add (continuous_id.mul continuous_const)
  have hzero : perturb c v 0 = c := funext fun e => by simp [perturb]
  have hc : Tendsto (perturb c v) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa only [hzero] using (show Tendsto (perturb c v) (𝓝[>] (0 : ℝ))
      (𝓝 (perturb c v 0)) from hperturb.continuousWithinAt)
  have hy := (continuous_pathSums p).continuousAt.tendsto.comp hc
  have hcoord (i : ι) := (continuous_apply i).continuousAt.tendsto.comp hy
  refine ⟨?_, ?_⟩
  · intro i
    apply le_of_tendsto_of_tendsto (hcoord i) ((hcont i).continuousAt.tendsto.comp (hc.prodMk_nhds hy))
    filter_upwards [hreplay] with ε hε using hε.1 i
  · intro x hx i
    apply ge_of_tendsto (hcoord i)
    filter_upwards [hreplay, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε hεpos
    have hle : c ≤ perturb c v ε := fun e =>
      le_add_of_nonneg_right (mul_nonneg (Set.mem_Ioi.mp hεpos).le (hv e))
    exact hε.2 (le_trans hx (hmono x hle)) i

theorem exp_pathSums_eq_rat_product (p : ι → List κ) (r : κ → ℚ) (hr : ∀ e, 0 < r e)
    (i : ι) :
    Real.exp (pathSums p (fun e => Real.log (r e : ℝ)) i) = ((p i |>.map r).prod : ℝ) := by
  unfold pathSums
  rw [Real.exp_list_sum]
  change _ = Rat.castHom ℝ ((p i |>.map r).prod)
  rw [map_list_prod, List.map_map, List.map_map]
  have h : (Real.exp ∘ fun e => Real.log (r e : ℝ)) = Rat.castHom ℝ ∘ r :=
    funext fun e => Real.exp_log (by exact_mod_cast hr e)
  rw [h]

theorem rat_path_product_bounds (p : ι → List κ) (r : κ → ℚ) (B : ℕ)
    (hr : ∀ e, 0 < r e ∧ (r e).num.natAbs ≤ B ∧ (r e).den ≤ B) (i : ι) :
    let q := (p i |>.map r).prod
    0 < q ∧ q.num.natAbs ≤ B ^ (p i).length ∧ q.den ≤ B ^ (p i).length := by
  have h (l : List κ) : RationalBounds.PositiveRatio (B ^ l.length) ((l.map r).prod : ℝ) := by
    induction l with
    | nil => exact ⟨1, 1, by decide, by decide, le_rfl, le_rfl, by simp⟩
    | cons e l ih =>
      obtain ⟨he, hn, hd⟩ := hr e
      rw [List.map_cons, List.prod_cons, Rat.cast_mul, List.length_cons, pow_succ']
      exact RationalBounds.mul_ratio (RationalBounds.of_rat B (r e) he hn hd) ih
  obtain ⟨q, heq, hpos, hnum, hden⟩ := RationalBounds.to_rat _ _ (h (p i))
  have hq : (p i |>.map r).prod = q := by exact_mod_cast heq
  simpa only [hq] using And.intro hpos (And.intro hnum hden)

private theorem trial_expr_monotone_cost (e : V5Trial.Expr ι κ) (x : ι → ℝ) :
    Monotone (fun c : κ → ℝ => e.eval c x) := by
  intro c d h
  induction e with
  | leaf l =>
    cases htarget : l.target with
    | none => simpa [V5Trial.Expr.eval, V5Trial.Leaf.eval, htarget] using h l.cost
    | some j =>
      simpa [V5Trial.Expr.eval, V5Trial.Leaf.eval, htarget] using add_le_add_left (h l.cost) (x j)
  | min a b ha hb => exact min_le_min ha hb
  | max a b ha hb => exact max_le_max ha hb

private theorem trial_expr_continuous (e : V5Trial.Expr ι κ) :
    Continuous (fun z : (κ → ℝ) × (ι → ℝ) => e.eval z.1 z.2) := by
  induction e with
  | leaf l =>
    have hc : Continuous (fun z : (κ → ℝ) × (ι → ℝ) => z.1 l.cost) :=
      (continuous_apply l.cost).comp continuous_fst
    cases htarget : l.target with
    | none => simpa [V5Trial.Expr.eval, V5Trial.Leaf.eval, htarget] using hc
    | some j =>
      have hx : Continuous (fun z : (κ → ℝ) × (ι → ℝ) => z.2 j) :=
        (continuous_apply j).comp continuous_snd
      have hadd : Continuous (fun z : (κ → ℝ) × (ι → ℝ) => z.2 j + z.1 l.cost) := hx.add hc
      simpa [V5Trial.Expr.eval, V5Trial.Leaf.eval, htarget] using hadd
  | min a b ha hb => exact ha.min hb
  | max a b ha hb => exact ha.max hb

theorem trial_greatest_of_positive_replay
    (G : V5Trial.System ι κ) (p : ι → List κ) (c v : κ → ℝ) (hv : ∀ e, 0 ≤ v e)
    (hreplay : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      G.Greatest (perturb c v ε) (pathSums p (perturb c v ε))) :
    G.Greatest c (pathSums p c) := by
  have h := greatest_of_positive_replay (fun d x => G.eval d x)
    (fun x _ _ hcd i => trial_expr_monotone_cost (G.expr i) x hcd)
    (fun i => trial_expr_continuous (G.expr i)) p c v hv
    (hreplay.mono fun _ hy => ⟨hy.1, fun _ hx => hy.2 _ hx⟩)
  exact ⟨h.1, fun _ hx => h.2 hx⟩

end EF1FPO.V5SolverLimit
