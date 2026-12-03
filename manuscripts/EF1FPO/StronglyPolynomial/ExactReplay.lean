import EF1FPO.StronglyPolynomial.Replay
import EF1FPO.StronglyPolynomial.SolverLimit
import EF1FPO.StronglyPolynomial.SignSearch

/-! Mathematical transfer of short trial paths to exact rational products. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace EF1FPO.V5ExactReplay

open V5SolverLimit (pathSums perturb)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- A fixed path formula accepted eventually along a nonnegative perturbation
has an exact rational readout at the true costs. -/
theorem exact_of_eventual_replay (G : V5Trial.System ι κ) (p : ι → List κ) (r : κ → ℚ)
    (hr : ∀ e, 0 < r e) (v : κ → ℝ) (hv : ∀ e, 0 ≤ v e)
    (hreplay : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let d := V5SolverLimit.perturb (fun e => Real.log (r e : ℝ)) v ε
      V5Replay.Pass G d (pathSums p d)) :
    G.Greatest (fun e => Real.log (r e : ℝ)) (pathSums p (fun e => Real.log (r e : ℝ))) ∧
      ∀ i, Real.exp (pathSums p (fun e => Real.log (r e : ℝ)) i) = ((p i |>.map r).prod : ℝ) := by
  refine ⟨V5SolverLimit.trial_greatest_of_positive_replay G p _ v hv ?_,
    V5SolverLimit.exp_pathSums_eq_rat_product p r hr⟩
  exact hreplay.mono fun _ he => (V5Replay.pass_iff_greatest G _ _).mp he

variable [Fintype κ] [DecidableEq κ]

/-- A fixed short trial formula transfers to actual log costs if all bounded
nonpositivity tests agree eventually along a nonnegative perturbation. -/
theorem exact_of_bounded_replay (G : V5Trial.System ι κ) (p : ι → List κ) (k : ℕ)
    (r : κ → ℚ) (hr : ∀ e, 0 < r e) (trial v : κ → ℝ) (hv : ∀ e, 0 ≤ v e)
    (hp : ∀ i, (p i).length ≤ k) (ht : G.Greatest trial (pathSums p trial))
    (hagree : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a : κ → ℤ, (∑ e, (a e).natAbs) ≤ 2 * k + 2 →
      ((∑ e, (a e : ℝ) * trial e) ≤ 0 ↔
        (∑ e, (a e : ℝ) * perturb (fun e => Real.log (r e : ℝ)) v ε e) ≤ 0)) :
    G.Greatest (fun e => Real.log (r e : ℝ)) (pathSums p (fun e => Real.log (r e : ℝ))) ∧
      ∀ i, Real.exp (pathSums p (fun e => Real.log (r e : ℝ)) i) = ((p i |>.map r).prod : ℝ) := by
  let c : κ → ℝ := fun e => Real.log (r e : ℝ)
  apply exact_of_eventual_replay G p r hr v hv
  have hpass := (V5Replay.pass_iff_greatest G trial (pathSums p trial)).mpr ht
  filter_upwards [hagree] with ε hε
  let d := perturb c v ε
  by_contra hbad
  obtain ⟨a, ha, hmismatch⟩ := V5Replay.differing_replay_comparison G trial d p k hp
    (fun h => hbad (h.mp hpass))
  exact hmismatch (hε a ha)

/-- Specialization to the actual symbolic comparator at a rational trial. -/
theorem exact_of_symbolic_replay {D : ℕ} (G : V5Trial.System ι (Fin D))
    (p : ι → List (Fin D)) (k : ℕ) (r q : Fin D → ℚ) (hr : ∀ e, 0 < r e)
    (hp : ∀ i, (p i).length ≤ k)
    (ht : G.Greatest (fun e => (q e : ℝ)) (pathSums p (fun e => (q e : ℝ))))
    (hagree : ∀ a, V5SignSearch.Bounded (2 * k + 2) a →
      V5SignSearch.sign r a = compare 0 (V5SignSearch.rationalDot a q)) :
    G.Greatest (V5SignSearch.logs r) (pathSums p (V5SignSearch.logs r)) ∧
      ∀ i, Real.exp (pathSums p (V5SignSearch.logs r) i) = ((p i |>.map r).prod : ℝ) := by
  refine exact_of_bounded_replay G p k r hr (fun e => (q e : ℝ))
    (V5SignSearch.direction (2 * k + 2)) ?_ hp ht ?_
  · intro e
    unfold V5SignSearch.direction
    positivity
  · filter_upwards [V5SignSearch.eventual_all_signs (M := 2 * k + 2) r hr] with ε hε
    intro a ha
    have hcmp := (hagree a ha).symm.trans (hε a ha)
    have hpos : 0 < V5SignSearch.rationalDot a q ↔
        0 < V5SignSearch.dot a (V5SignSearch.perturb (2 * k + 2) r ε) := by
      rw [← compare_lt_iff_lt, ← compare_lt_iff_lt, hcmp]
    change V5SignSearch.dot a (fun e => (q e : ℝ)) ≤ 0 ↔
      V5SignSearch.dot a (V5SignSearch.perturb (2 * k + 2) r ε) ≤ 0
    rw [← V5SignSearch.rationalDot_cast]
    simp only [← not_lt]
    exact not_congr (Rat.cast_pos.trans hpos)

end EF1FPO.V5ExactReplay
