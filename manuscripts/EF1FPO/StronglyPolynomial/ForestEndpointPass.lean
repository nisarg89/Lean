import EF1FPO.StronglyPolynomial.ForestStrictSite
import EF1FPO.StronglyPolynomial.AmbientEndpointPass

/-! Close the endpoint pass at the original input dimensions, using the
retained forest tables as the immutable entry for each raw strict call. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.ForestEndpointPass

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate (Invariant Mask working)
open V5EndpointRAM (Mem)
open V5CeilingPassRAM (staysIndex)
open V5RamSize (Height)
open StrictEndpointService (Callback Law)
open ForestPlacement (held protectedData Ready)
open EndpointPass (BackupAt)
open V5ParametricBudgetRAM (D0)
open NativePrimitiveNames (strictCount)

def decisionInput (J : Instance) (f : V5Forest.Factors J) : V5DecisionAlgorithm.Input J :=
  ⟨f.rho,f.phi⟩

theorem matched_input (J : Instance) (f : V5Forest.Factors J) :
    (decisionInput J f).Matches (V5CeilingStep.asLocalize f) :=
  ⟨fun _ => rfl,rfl⟩

structure MaskPhase (J : Instance) (f : V5Forest.Factors J) (Dset : Set ℕ)
    (N M W C e D : ℕ) (anchor : Mem) where
  cap : ℕ
  B : ℕ
  height : ℕ
  factorHeight : ℕ
  valueHeight : ℕ
  elapsed : ℕ
  atCall : ForestStrictSite.At J (decisionInput J f) N M cap anchor
  retained : ∀ j ∈ Dset, cap < j ∧ j < anchor.index 45
  bound : TrialBudget.Bound (strictCount J) J.n B ExactController.coefficient ExactController.degree
  raw : Law (matched_input J f) N M cap B height W C e elapsed (anchor.index 46)
  factor : ∀ i, Height factorHeight (f.rho i)
  values : ∀ i g, Height valueHeight (J.v i g)
  rootHeight : factorHeight + (valueHeight*(J.m+1)+J.m) ≤ height
  width : 4*height+7 ≤ W
  time : elapsed+37 ≤ D
  depth : StrictEndpointService.depthPolynomial.eval B ≤ D

theorem of_phase {I : Instance} (P : Preparation I true) (s : Mask P.prepared)
    (Dset : Set ℕ) (W C e D : ℕ) (anchor : Mem)
    (priv : V5Localize.PrivateCap (working P.prepared s) (working P.prepared s).cap)
    (phase : MaskPhase (working P.prepared s) (V5ForestBuild.factors (working P.prepared s))
      Dset I.n I.m W C e D anchor) :
    Nonempty (EndpointPass.Supply P s anchor Dset held W D (Callback C e) SemanticWitness.endpoints) := by
  let J := working P.prepared s
  let f := V5ForestBuild.factors J
  let d := decisionInput J f
  have matched := matched_input J f
  have theory := StrictEndpointService.theory matched phase.B phase.height phase.factorHeight phase.valueHeight
    phase.bound phase.factor phase.values phase.rootHeight
  exact StrictEndpointService.supply P s Dset held I.n I.m phase.cap phase.B phase.height W C e phase.elapsed D
    phase.valueHeight phase.factorHeight anchor d matched priv phase.raw theory
    (ForestStrictSite.callSite phase.atCall)
    (ForestStrictSite.placement phase.atCall Dset phase.retained)
    ((StrictEndpointService.depth_le J phase.B phase.bound).trans phase.depth) phase.time phase.width
    phase.factor phase.values phase.rootHeight

theorem private_cap {I : Instance} (P : Preparation I true) (hP : P.IsPreparation)
    (s : Mask P.prepared) (w : I.Weights) (inv : Invariant P s w) :
    V5Localize.PrivateCap (working P.prepared s) (working P.prepared s).cap := by
  let J := working P.prepared s
  intro i
  obtain ⟨g,hVal,hOthers⟩ := V5CeilingStep.privateGoods P hP inv i
  have hv : J.value i g = (1 : ℝ) / 4 := by
    change (J.v i g : ℝ) = _
    rw [hVal]
    norm_num
  exact ⟨g,by rw [hv]; norm_num,fun j hj => Rat.cast_eq_zero.mpr (hOthers j hj),
    by rw [hv]; norm_num [Instance.cap]⟩

theorem ambient_supplier {I : Instance} (P : Preparation I true) (hP : P.IsPreparation)
    (booted : Mem) (W C e co ex : ℕ)
    (originalN : booted.index 41 = I.n) (originalM : booted.index 42 = I.m)
    (provide : ∀ s w m u t, Invariant P s w → Ready booted m → V5ParametricBracketRAM.Safe W m →
      m.data 7 = 0 →
      let J := working P.prepared s
      let f := V5ForestBuild.factors J
      V5ImbalanceRAM.Input f m → m.data 6 = f.phi →
      BackupAt J.n m u → V5ParametricBudgetRAM.Ready EndpointPass.Ambient.budgetPorts co ex I.n I.m u t →
      Nonempty (MaskPhase J f (protectedData booted) I.n I.m W C e (D0 co ex I.n I.m) t)) :
    EndpointPass.Ambient.Supplier P (protectedData booted) held (Ready booted) W co ex
      (Callback C e) SemanticWitness.endpoints := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have low := (ForestStrictSite.protected_header hj).1
    change j < 512 ∧ j ≠ 502 ∧ j ≠ 484 ∧ j ≠ 488
    omega
  · intro m hm
    exact ⟨(hm 41 (by simp [staysIndex,held]) (by decide)).trans originalN,
      (hm 42 (by simp [staysIndex,held]) (by decide)).trans originalM⟩
  · intro s w m u t inv ready safe zero
    dsimp only
    intro geometry phi save budget
    obtain ⟨phase⟩ := provide s w m u t inv ready safe zero geometry phi save budget
    exact of_phase P s _ W C e _ t (private_cap P hP s w inv) phase

end EF1FPO.StronglyPolynomial.ForestEndpointPass
