import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.ParameterInputs
import ArithmeticPrograms.Rational.RationalWordFormulaFP

/-! The exact lower weight, tolerances and mesh as fixed rational field formulas. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FairDivision.FE.MixedManna.Interval.ParameterFormula
open FairDivision.Optimization Complexity RationalWordOpsFP RationalWordFormulaFP
abbrev W := List Bool
abbrev F := RationalWordFormulaFP.Expr ParameterInputs.Param
local instance : Add F := ⟨.add⟩
local instance : Mul F := ⟨.mul⟩
local instance : Div F := ⟨fun a b=>.mul a (.inv b)⟩
local instance (k : ℕ) : OfNat F k := ⟨.lit (k:ℚ)⟩
private def n : F:=.var .n
private def m : F:=.var .m
private def H : F:=.var .h
private def V : F:=.var .v
private def γ : F:=.lit (1/4)
def rho : F:=γ/(4*n*(γ+n*(2*m*V)))
def delta : F:=.min 1 (.min (γ/(4*n*(n+2))) (.min (rho/12) (rho/(.var .gap))))
def lam : F:=delta/(4*(1+(n+m)*(4*V+1)*(4*V+1)))
def eta : F:=delta/(4*(1+2*n*(H*H)*(4*V+1)))
private def kappa : F:=eta*delta/4
private def chi : F:=delta/n
private def M : F:=4*V+1
private def repair : F:=2*M*(n*m*V)
private def obj : F:=m+n*H+2*lam*M*(n+m)
private def welfare : F:=m*V
private def bonus : F:=eta*(2*n*(H*H))
private def divergence : F:=2*n*(2*m*V+2*γ)
private def e : F:=kappa/(4*(1+bonus))
def rad : F:=.min (e/(2*(1+repair))) (.min (lam*((e/2)*(e/2))/(4*(1+obj)*(1+repair)))
  (.min (kappa/(4*(1+welfare))) (chi/(2*(1+divergence)))))
noncomputable def compute (f : F) := RationalWordFormulaFP.word ParameterInputs.field f
noncomputable def mesh (z : W) := RationalWordFieldFP.denominator (compute rad z)
theorem poly (f:F) : compute f∈FP := by
  exact RationalWordFormulaFP.poly ParameterInputs.field ParameterInputs.field_fp f
theorem mesh_fp : mesh∈FP := by
  exact mem_FP_comp (poly rad) RationalWordFieldFP.physical.2
theorem correct (N M₀ H₀ V₀ : ℕ) :
    let z:=ParameterInputs.source N M₀ H₀ V₀
    compute rho z=rat (floorRat N M₀ V₀) ∧ compute delta z=rat (deltaRat N M₀ V₀) ∧
    compute lam z=rat (lambdaRat N M₀ V₀) ∧ compute eta z=rat (etaRat N M₀ H₀ V₀) ∧
    mesh z=rat (exactMesh N M₀ H₀ V₀:ℚ) := by
  let z:=ParameterInputs.source N M₀ H₀ V₀
  let val:=ParameterInputs.value N M₀ H₀ V₀
  let ev:=RationalWordFormulaFP.eval val
  have read (x : F) : compute x z=rat (ev x) := RationalWordFormulaFP.correct _ _ x z (ParameterInputs.field_exact N M₀ H₀ V₀)
  have plus (a b : F) : ev (a+b)=ev a+ev b:=rfl
  have times (a b : F) : ev (a*b)=ev a*ev b:=rfl
  have quot (a b : F) : ev (a/b)=ev a/ev b:=by change _*_⁻¹=_; rw [div_eq_mul_inv]
  have num (k : ℕ) : ev (OfNat.ofNat k)=k:=rfl
  have em (a b:F) : ev (.min a b)=min (ev a) (ev b):=rfl
  have n' : ev n = N :=rfl
  have m' : ev m = M₀ :=rfl
  have h' : ev H = H₀ :=rfl
  have v' : ev V = V₀ :=rfl
  have gam : ev γ=1/4:=rfl
  have gap : ev (.var .gap)=paretoDen N M₀ V₀:=rfl
  have R : ev rho=floorRat N M₀ V₀ := by simp only [rho,floorRat,quot,times,plus,gam,n',m',v',num] <;> norm_num
  have D : ev delta=deltaRat N M₀ V₀ := by simp only [delta,deltaRat,em,quot,times,plus,gam,n',num,R,gap] <;> norm_num
  have L : ev lam=lambdaRat N M₀ V₀ := by simp [lam,lambdaRat,quot,times,plus,D,n',m',v',num,mul_assoc,pow_two]
  have E : ev eta=etaRat N M₀ H₀ V₀ := by simp [eta,etaRat,quot,times,plus,D,n',h',v',num,mul_assoc,pow_two]
  have A : ev rad=(labelSlopes N M₀ H₀ V₀ (lambdaRat N M₀ V₀) (etaRat N M₀ H₀ V₀) (1/4)).radius
      (lambdaRat N M₀ V₀) (kappaRat N M₀ H₀ V₀) (chiRat N M₀ V₀) := by
    simp [rad,e,kappa,chi,repair,obj,welfare,bonus,divergence,M,LabelSlopes.radius,LabelSlopes.priceError,labelSlopes,
      kappaRat,chiRat,quot,times,plus,em,gam,L,E,D,n',m',h',v',num,mul_assoc,pow_two]
  change compute rho z=_ ∧ compute delta z=_ ∧ compute lam z=_ ∧ compute eta z=_ ∧ mesh z=_
  simp only [mesh,read,R,D,L,E,A,RationalWordFieldFP.denominator_exact,exactMesh,LabelSlopes.mesh]
  simp
end FairDivision.FE.MixedManna.Interval.ParameterFormula
