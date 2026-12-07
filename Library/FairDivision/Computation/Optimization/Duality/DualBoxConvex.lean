import FairDivision.Computation.Optimization.Duality.DualBox

/-!
# Convexity of the boxed dual feasible set

The price and potential bounds are coordinate intervals, and the dual
inequalities are affine. Their intersection is convex.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The feasible part of a dual box is convex. -/
theorem dualFeasibleBox_convex {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) (M : ℝ) :
    Convex ℝ (dualFeasibleBox v α M) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxξ, hxp, hxd⟩ := hx
  obtain ⟨hyξ, hyp, hyd⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change |a * x.1 i + b * y.1 i| ≤ M
    obtain ⟨hxlo, hxhi⟩ := abs_le.mp (hxξ i)
    obtain ⟨hylo, hyhi⟩ := abs_le.mp (hyξ i)
    apply abs_le.mpr
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hxlo ha
      have h2 := mul_le_mul_of_nonneg_left hylo hb
      nlinarith
    · have h1 := mul_le_mul_of_nonneg_left hxhi ha
      have h2 := mul_le_mul_of_nonneg_left hyhi hb
      nlinarith
  · intro g
    change |a * x.2 g + b * y.2 g| ≤ M
    obtain ⟨hxlo, hxhi⟩ := abs_le.mp (hxp g)
    obtain ⟨hylo, hyhi⟩ := abs_le.mp (hyp g)
    apply abs_le.mpr
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hxlo ha
      have h2 := mul_le_mul_of_nonneg_left hylo hb
      nlinarith
    · have h1 := mul_le_mul_of_nonneg_left hxhi ha
      have h2 := mul_le_mul_of_nonneg_left hyhi hb
      nlinarith
  · intro i g
    change α i * v i g ≤
      (a * x.1 i + b * y.1 i) +
        (a * x.2 g + b * y.2 g)
    have h1 := mul_le_mul_of_nonneg_left (hxd i g) ha
    have h2 := mul_le_mul_of_nonneg_left (hyd i g) hb
    calc
      α i * v i g = (a + b) * (α i * v i g) := by rw [hab]; ring
      _ = a * (α i * v i g) + b * (α i * v i g) := by ring
      _ ≤ a * (x.1 i + x.2 g) + b * (y.1 i + y.2 g) :=
        add_le_add h1 h2
      _ = (a * x.1 i + b * y.1 i) +
            (a * x.2 g + b * y.2 g) := by ring

end FairDivision.Optimization
