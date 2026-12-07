import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSignFeasibility
import Mathlib.Analysis.Convex.Basic

/-!
# Convexity of arrangement sign fibers

The zero sign for a newly inserted affine comparison occurs between any
points of an old sign fiber with opposite new strict signs. This supplies
the geometric premise of `ArrangementPatternFiber`.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A strict sign, or an equality, persists in the interior of a line
segment when both endpoints have that sign. -/
theorem holdsSign_lineMap_interior (s : Ordering) (a b t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1)
    (ha : HoldsSign s a) (hb : HoldsSign s b) :
    HoldsSign s (AffineMap.lineMap a b t) := by
  have hleft : 0 < 1 - t := by linarith
  cases s with
  | lt =>
      change a < 0 at ha
      change b < 0 at hb
      change AffineMap.lineMap a b t < 0
      rw [AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      have hA : 0 < (1 - t) * (-a) := mul_pos hleft (by linarith)
      have hB : 0 < t * (-b) := mul_pos ht0 (by linarith)
      nlinarith
  | eq =>
      change a = 0 at ha
      change b = 0 at hb
      simp [HoldsSign, ha, hb, AffineMap.lineMap_apply_module]
  | gt =>
      change 0 < a at ha
      change 0 < b at hb
      change 0 < AffineMap.lineMap a b t
      rw [AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      have hA : 0 < (1 - t) * a := mul_pos hleft ha
      have hB : 0 < t * b := mul_pos ht0 hb
      linarith

/-- A real affine segment from a negative value to a positive value has a
zero at an interior parameter. -/
theorem exists_lineMap_zero_between (a b : ℝ)
    (ha : a < 0) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap a b t = 0 := by
  let t : ℝ := -a / (b - a)
  have hden : 0 < b - a := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  have htd : t * (b - a) = -a := by
    dsimp [t]
    field_simp [ne_of_gt hden]
  have hz : AffineMap.lineMap a b t = 0 := by
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    nlinarith
  exact ⟨t, ht0, ht1, hz⟩

/-- The negative and positive extensions of the same old sign face force
its zero extension, even inside an arbitrary convex search region. -/
theorem exists_zero_in_convex_sign_fiber
    {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) (hC : Convex ℝ C)
    (old : I → V →ᵃ[ℝ] ℝ) (new : V →ᵃ[ℝ] ℝ)
    (s : I → Ordering) (x y : V)
    (hxC : x ∈ C) (hyC : y ∈ C)
    (hx : ∀ i, HoldsSign (s i) (old i x))
    (hy : ∀ i, HoldsSign (s i) (old i y))
    (hneg : new x < 0) (hpos : 0 < new y) :
    ∃ z ∈ C, (∀ i, HoldsSign (s i) (old i z)) ∧ new z = 0 := by
  obtain ⟨t, ht0, ht1, hzero⟩ :=
    exists_lineMap_zero_between (new x) (new y) hneg hpos
  refine ⟨AffineMap.lineMap x y t,
    hC.lineMap_mem hxC hyC ⟨le_of_lt ht0, le_of_lt ht1⟩,
    ?_, ?_⟩
  · intro i
    rw [AffineMap.apply_lineMap]
    exact holdsSign_lineMap_interior (s i) (old i x) (old i y) t
      ht0 ht1 (hx i) (hy i)
  · simpa only [AffineMap.apply_lineMap] using hzero

end FairDivision.FE
