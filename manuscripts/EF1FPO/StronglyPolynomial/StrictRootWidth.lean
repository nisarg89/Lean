import EF1FPO.StronglyPolynomial.StrictOracleDialogue
import EF1FPO.StronglyPolynomial.ParametricBracket

/-! The comparison roots involve only a forest factor and an original bundle
sum. Neither the short controller inputs nor the actual probe enter their height. -/

set_option autoImplicit false
namespace EF1FPO.StrictEvaluator

open OAI.Optimization.LinearProgramming OracleSpec
open V5DecisionSystem (Primitive)
open V5RamSize (Height)
open scoped BigOperators

theorem mass_height {I : Instance} (i : I.Agent) (c : Primitive I → ℚ) (x : I.Agent → ℚ)
    (sentinel : ℚ) (V : ℕ) (bounded : ∀ g, Height V (I.v i g)) (g : ℕ) :
    Height (V*(I.m+1)+I.m) (massAt i c x sentinel g) := by
  unfold massAt
  let S := Finset.range I.m
  have hvalues (j : ℕ) (hj : j∈S) :
      0 ≤ (if levelAt i c x sentinel j ≤ levelAt i c x sentinel g then weightAt i j else 0) ∧
      Height V (if levelAt i c x sentinel j ≤ levelAt i c x sentinel g then weightAt i j else 0) := by
    have hj' : j < I.m := Finset.mem_range.mp hj
    split
    · simpa only [weightAt,dite_eq_left hj'] using
        And.intro (I.nonneg i ⟨j,hj'⟩) (bounded ⟨j,hj'⟩)
    · exact ⟨le_refl (0:ℚ),(show Height 0 (0:ℚ) by unfold Height; decide).mono (Nat.zero_le _)⟩
  simpa only [S,Finset.card_range] using V5RamSize.height_sum_nonneg S _ hvalues

theorem roots_height {I : Instance} (d : V5DecisionAlgorithm.Input I) (i : I.Agent)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (sentinel : ℚ) (A V : ℕ)
    (rho : 0 < d.rho i) (hρ : Height A (d.rho i)) (bounded : ∀ g, Height V (I.v i g))
    (r : ℚ) (member : r ∈ rootsAt d c x i sentinel) :
    0 < r ∧ Height (A+(V*(I.m+1)+I.m)) r := by
  obtain ⟨j,_,proof⟩ := List.mem_filterMap.mp member
  let total := massAt i c x sentinel j
  have h : (if 0<total then some (V5Parametric.positiveSumRoot (d.rho i) total) else none) = some r :=
    proof
  split at h
  · rename_i positive
    rw [← Option.some.inj h]
    exact ⟨inv_pos.mpr (mul_pos rho positive),
      V5ParametricBracket.positive_root_height _ _ A _ hρ (mass_height i c x sentinel V bounded j)⟩
  · simp at h

theorem strictRoots_height {I : Instance} (d : V5DecisionAlgorithm.Input I)
    (C : ℕ) (c : Primitive I → ℤ) (sentinel : ℚ) (request : V5BoundedNativeTrial.Request I.n)
    (A V : ℕ) (rho : ∀ i, 0 < d.rho i) (hρ : ∀ i, Height A (d.rho i))
    (hv : ∀ i g, Height V (I.v i g))
    (r : ℚ) (member : r ∈ V5StrictRecorder.Dialogue.Controller.strictRoots d C c sentinel request) :
    0 < r ∧ Height (A+(V*(I.m+1)+I.m)) r := by
  obtain ⟨i,_,one⟩ := List.mem_flatMap.mp member
  exact roots_height d i _ _ sentinel A V (rho i) (hρ i) (hv i) r one

end EF1FPO.StrictEvaluator
