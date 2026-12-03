import EF1FPO.StronglyPolynomial.GridGainsRAM
import EF1FPO.StronglyPolynomial.DecisionAlgorithm

/-! The strict decision uses the uniform gain scan at exponent one. -/
set_option autoImplicit false

namespace EF1FPO.StrictGains

open OAI.Optimization.LinearProgramming RAM RAM.Callable

def scaled (I : Instance) (d : V5DecisionAlgorithm.Input I) (positive : ∀ i, 0 < d.rho i) : Instance :=
  ⟨I.n, I.m, I.hn, fun i g => d.rho i * I.v i g, fun i g => mul_nonneg (positive i).le (I.nonneg i g)⟩

theorem strict_factor (I : Instance) (d : V5DecisionAlgorithm.Input I) (positive : ∀ i, 0 < d.rho i)
    (i j : I.Agent) (g : I.Good) :
    V5GridGainsRAM.primitiveAt (scaled I d positive) 0 (i,j,g) = V5DecisionAlgorithm.factors d (.gain i j g) := by
  let x := d.rho i * I.v i g
  let y := d.rho j * I.v j g
  change (if i ≠ j ∧ 0 < x ∧ 0 < y then (y / x)^1 else 1) = (if 0 < y / x then y / x else 1)
  rw [pow_one]
  by_cases e : i = j
  · subst j
    by_cases hx : x = 0
    · simp [show y = x from rfl, hx]
    · simp [show y = x from rfl, div_self hx]
  have xn : 0 ≤ x := (scaled I d positive).nonneg i g
  have yn : 0 ≤ y := (scaled I d positive).nonneg j g
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · simp [e, hx, hy, div_pos hy hx]
    · have hy0 : y = 0 := yn.antisymm (le_of_not_gt hy) |>.symm
      simp [hy0]
  · have hx0 : x = 0 := xn.antisymm (le_of_not_gt hx) |>.symm
    simp [hx0]

end EF1FPO.StrictGains
