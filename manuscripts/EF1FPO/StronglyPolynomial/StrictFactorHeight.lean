import EF1FPO.StronglyPolynomial.StrictCall
import EF1FPO.StronglyPolynomial.StrictFactorWidth

/-! Height for the materialized primitive factors and exact path products. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictFactorHeight

open V5RamSize (Height)
open StrictCall (factors)
open StrictFactorWidth (heightBound)
open NativePrimitiveNames (strictCount)

theorem factors_height (J : Instance) (d : V5DecisionAlgorithm.Input J) (V : ℕ)
    (vals : ∀ i g, Height V (J.v i g)) (rho : ∀ i, Height V (d.rho i))
    (phi : Height V d.phi) :
    ∀ e : Fin (strictCount J), Height (heightBound J.n V) (factors d e) := by
  have one : Height 0 (1:ℚ) := by unfold Height; decide
  have two : Height 1 (2:ℚ) := by unfold Height; decide
  have w : 4*V ≤ heightBound J.n V := by unfold heightBound; omega
  intro e
  unfold factors
  generalize (NativePrimitiveNames.strictNames J).decode e=k
  cases k with
  | floor =>
    have base : Height (2*V+1) (V5DecisionAlgorithm.base d) := by
      unfold V5DecisionAlgorithm.base
      by_cases h : d.phi^2 ≤ (2:ℚ)
      · rw [max_eq_left h]
        exact two.mono (by omega)
      · rw [max_eq_right (le_of_not_ge h)]
        have a := phi.pow 2
        apply a.mono
        omega
    exact ((base.pow (2*J.n)).inv).mono (by unfold heightBound; omega)
  | ceiling => exact one.mono (Nat.zero_le _)
  | gain i j g =>
    let ratio := d.rho j*J.v j g/(d.rho i*J.v i g)
    change Height _ (if 0<ratio then ratio else 1)
    split
    · have ht : Height ((V+V)+(V+V)) ratio :=
        ((rho j).mul (vals j g)).div ((rho i).mul (vals i g))
      exact ht.mono (by omega)
    · exact one.mono (Nat.zero_le _)

theorem list_height {D V : ℕ} (p : List (Fin D)) (r : Fin D → ℚ)
    (height : ∀ e, Height V (r e)) :
    Height (V*p.length) ((p.map r).prod) := by
  induction p with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.length_nil,Nat.mul_zero]
    unfold Height
    decide
  | cons e p ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_succ]
    simpa only [Nat.add_comm] using ((height e).mul ih)

end EF1FPO.StronglyPolynomial.StrictFactorHeight
