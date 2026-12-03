import EF1FPO.StronglyPolynomial.RuntimeWorkspace
import EF1FPO.StronglyPolynomial.FactorLoader
import EF1FPO.StronglyPolynomial.GridFactors

/-! Exact retained scalar inputs into the already verified factor loaders. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.FactorPlacement
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open RuntimeWorkspace
open V5NativeSearchSetup (Mem)

structure Outer (J : Instance) (root val rho center : ℕ) : Prop where
  high : 64 ≤ root ∧ 64 ≤ val ∧ 64 ≤ rho ∧ 64 ≤ center
  valuesBefore : val+J.n*J.m ≤ root
  rootsBefore : rho+J.n ≤ root
  centerBefore : center+J.n ≤ root

theorem data_eq {grid : Bool} {n m root val rho center X : ℕ} {s a : Mem}
    (physical : Placement grid n m root val rho center X s a) (saved : s.data (root+n)=s.data 6) :
    a.data=s.data := by
  funext i
  by_cases eq : i=root+n
  · subst i
    exact physical.phi.trans saved.symm
  · exact physical.data i eq

theorem strict_setup (J : Instance) (d : V5DecisionAlgorithm.Input J) (root val rho center X : ℕ) (s a : Mem)
    (outer : Outer J root val rho center) (physical : Placement false J.n J.m root val rho center X s a)
    (phi : s.data 6=d.phi) (raw : ∀ (i : J.Agent) (g : J.Good), s.data (val+i.val*J.m+g.val)=J.v i g)
    (roots : ∀ i : J.Agent, s.data (rho+i.val)=d.rho i) : FactorLoader.StrictSetup J d a := by
  have f : 32 ≤ factorBase root J.n := by have := outer.high.1; unfold factorBase; omega
  have hscale : 32 ≤ a.index 682 := by
    rw [physical.scaledMat]
    unfold scaled costs
    omega
  have valEnd := outer.valuesBefore
  have rootEnd := outer.rootsBefore
  have phiHigh : 32 ≤ a.index 560 := by rw [physical.phiReg]; have := outer.high.1; omega
  have length : dimension false J.n J.m=2+J.n*J.n*J.m := by simp [dimension,levelCount]
  refine ⟨⟨physical.agents,physical.goods,by decide,?_,?_,hscale⟩,?_,⟨phiHigh,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [physical.valuations,physical.scaledMat]
    have hv := outer.high.2.1
    unfold scaled costs factorBase
    omega
  · rw [physical.ratios,physical.scaledMat]
    have hρ := outer.high.2.2.1
    unfold scaled costs factorBase
    omega
  · rw [physical.phiReg,physical.phi,phi]
  · rw [physical.phiReg,physical.scaledMat]
    unfold factorBase scaled costs
    omega
  · intro i g
    rw [physical.valuations,physical.data _ (by
      have h := V5GridGainsRAM.flatten_lt i.isLt g.isLt
      omega)]
    exact raw i g
  · intro i
    rw [physical.ratios,physical.data _ (by have h := i.isLt; omega)]
    exact roots i
  · rw [physical.factors]
    exact f
  · rw [physical.gainTrue,physical.factors]
    simp [levelCount]
  · rw [physical.factors,physical.scaledMat,length]
    unfold scaled costs
    omega

theorem grid_setup (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (root val rho center X : ℕ) (s a : Mem)
    (outer : Outer J root val rho center) (physical : Placement true J.n J.m root val rho center X s a)
    (phiAt : s.data 6=phi) (centerAt : s.index 564=center)
    (raw : ∀ (i : J.Agent) (g : J.Good), s.data (val+i.val*J.m+g.val)=J.v i g)
    (points : ∀ i : J.Agent, s.data (center+i.val)=b i) : GridFactors.Setup J b phi a := by
  have span : levelCount true J.n=V5GridLevelsRAM.span J.n := by
    simp [levelCount,V5GridLevelsRAM.span,V5Grid.radius,V5Grid.exponent]
    ring
  have cen : a.index 564=center := (physical.index 564 (by decide)).trans centerAt
  have f : 32 ≤ factorBase root J.n := by have := outer.high.1; unfold factorBase; omega
  have valEnd := outer.valuesBefore
  have centerEnd := outer.centerBefore
  refine ⟨physical.agents,physical.goods,physical.count.trans span,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [physical.phiReg,physical.phi,phiAt]
  · intro i
    rw [cen,physical.data _ (by have h := i.isLt; omega)]
    exact points i
  · intro i g
    rw [physical.valuations,physical.data _ (by
      have h := V5GridGainsRAM.flatten_lt i.isLt g.isLt
      omega)]
    exact raw i g
  · rw [physical.factors,cen,physical.valuations,physical.phiReg]
    obtain ⟨r,v,_,c⟩ := outer.high
    exact ⟨f,by omega,by omega,by omega⟩
  · rw [cen,physical.factors]; unfold factorBase; omega
  · rw [physical.valuations,physical.factors]; unfold factorBase; omega
  · rw [physical.phiReg,physical.factors]; unfold factorBase; omega
  · rw [physical.levTrue,physical.factors]
  · rw [physical.gainTrue,physical.factors,span]

end EF1FPO.StronglyPolynomial.FactorPlacement
