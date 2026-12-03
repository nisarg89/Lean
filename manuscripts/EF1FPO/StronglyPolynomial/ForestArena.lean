import EF1FPO.StronglyPolynomial.GeometryArena
import EF1FPO.StronglyPolynomial.TrialBudget
import EF1FPO.StronglyPolynomial.AmbientEndpointPass

/-! Choose the common preparation arena before either solver chooses its ROM
or work budget. Reuse the audited dimension-only native geometry bound. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.ForestArena
open OAI.Optimization.LinearProgramming RAM
open RuntimeWorkspace (dimension limitCap)

theorem exists_reserve :
    ∃ C E : ℕ, ∀ N M n m : ℕ, n+m ≤ 2*(N+M+1) → ∀ grid : Bool,
      limitCap (dimension grid n m) n < RAM.polyBound C E (N+M) := by
  let P := GeometryArena.reserved.comp TrialBudget.dimensions
  obtain ⟨C,E,sizing⟩ := EndpointPass.Ambient.polynomial_twice P
  refine ⟨C,E,?_⟩
  intro N M n m h grid
  let D := dimension grid n m
  let M₀ := 2*n+2
  let z := TrialBudget.dimensions.eval (2*(N+M+1))
  obtain ⟨d,a,b⟩ := TrialBudget.dimensions_le grid n m
  have δ : TrialBudget.dimensions.eval (n+m) ≤ z := TrialBudget.monotone _ h
  have bound := GeometryArena.cap_lt D M₀ n (V5EllipsoidNativeSearch.limit D M₀) z
    (d.trans δ) (b.trans δ) (a.trans δ) le_rfl
  have fit : GeometryArena.reserved.eval z ≤ RAM.polyBound C E (N+M) := by
    simpa only [P,Polynomial.eval_comp,z] using sizing (N+M)
  exact bound.trans_le fit

end EF1FPO.StronglyPolynomial.ForestArena
