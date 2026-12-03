import EF1FPO.StronglyPolynomial.ForestEndpointPass
import EF1FPO.StronglyPolynomial.ForestStrictAnchor

/-! Supply the actual forest endpoint pass once the fixed raw strict solver
and its original-dimension bounds have been supplied. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.ForestEndpointPass

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate (Invariant Mask working)
open V5EndpointRAM (Mem)
open V5RamSize (Height)
open StrictEndpointService (Callback Law)
open ForestPlacement (held protectedData Ready)
open EndpointPass (BackupAt)
open V5ParametricBudgetRAM (D0)
open NativePrimitiveNames (strictCount)
open RuntimeWorkspace (limitCap)

structure Resources (J : Instance) (N M W C e D arena rootBase : ℕ) where
  cap : ℕ
  B : ℕ
  height : ℕ
  factorHeight : ℕ
  valueHeight : ℕ
  elapsed : ℕ
  capLow : 1024 ≤ cap
  capFit : limitCap (strictCount J) J.n ≤ cap
  reserve : cap < arena
  bound : TrialBudget.Bound (strictCount J) J.n B ExactController.coefficient ExactController.degree
  raw : Law (matched_input J (V5ForestBuild.factors J)) N M cap B height W C e elapsed rootBase
  factor : ∀ i, Height factorHeight ((V5ForestBuild.factors J).rho i)
  values : ∀ i g, Height valueHeight (J.v i g)
  rootHeight : factorHeight+(valueHeight*(J.m+1)+J.m) ≤ height
  width : 4*height+7 ≤ W
  time : elapsed+37 ≤ D
  depth : StrictEndpointService.depthPolynomial.eval B ≤ D

theorem from_forest {I : Instance} (P : Preparation I true) (hP : P.IsPreparation)
    (orig booted : Mem) (W C e co ex : ℕ)
    (boot : V5NativeProducer.BootAt P orig booted)
    (originalN : booted.index 41=I.n) (originalM : booted.index 42=I.m)
    (hyp : ∀ s w m, Invariant P s w → Ready booted m → V5ParametricBracketRAM.Safe W m →
      let J := working P.prepared s
      V5ImbalanceRAM.Input (V5ForestBuild.factors J) m →
      Nonempty (Resources J I.n I.m W C e (D0 co ex I.n I.m) (booted.index 44) (booted.index 46))) :
    EndpointPass.Ambient.Supplier P (protectedData booted) held (Ready booted) W co ex
      (Callback C e) SemanticWitness.endpoints := by
  apply ambient_supplier P hP booted W C e co ex originalN originalM
  intro s w m u t inv ready safe zero
  dsimp only
  intro input phi backup setup
  have hit := hyp s w m inv ready safe
  dsimp only at hit
  obtain ⟨r⟩ := hit input
  obtain ⟨atCall,frame,rootEq⟩ := ForestStrictAnchor.reach P hP s w inv orig booted m u t co ex r.cap
    boot ready originalN originalM input phi zero backup setup r.capLow r.capFit r.reserve
  exact ⟨⟨r.cap,r.B,r.height,r.factorHeight,r.valueHeight,r.elapsed,atCall,frame,
    r.bound,rootEq.symm ▸ r.raw,r.factor,r.values,r.rootHeight,r.width,r.time,r.depth⟩⟩

end EF1FPO.StronglyPolynomial.ForestEndpointPass
