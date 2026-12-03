import EF1FPO.StronglyPolynomial.StrictTrialRows

/-! Thread the encoded strict root count and capture across real dyadic callbacks. -/
set_option autoImplicit false
namespace EF1FPO.StrictTrackedCallback

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5DecisionSystem (Primitive decisionSystem)
open V5NativeCallback (Layout)
open V5RamSize (Height)
open StrictTrialRows (reference rowHistory rowRoots)
abbrev Mem := Memory ℚ

def timeline (old : List ℚ) (rootsWord : Word → List ℚ) (h : Transcript) : List ℚ :=
  old ++ h.reverse.flatMap (rootsWord ∘ Prod.fst)

def stored (base : Mem) (slot : Option ℕ) (old : List ℚ) (rootsWord : Word → List ℚ)
    (h : Transcript) : Mem :=
  reference base slot (timeline old rootsWord h)

theorem run (I : Instance) (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I) (q : ℚ)
    (c : Primitive I → ℚ) (L : Layout) (base : Mem) (slot : Option ℕ) (old : List ℚ)
    (rootsWord : Word → List ℚ) (B C Lcap N U H Hg W factor : ℕ)
    (place : StrictTrialRows.Placement I L base)
    (rows : ∀ h, ShortRows.Setup L (stored base slot old rootsWord h) I.n B C Lcap N U H W)
    (setup : ∀ hs, StrictCell.Setup I d q c L (reference base slot hs) C Hg W)
    (roots : ∀ p s (a : GridNumerator I.n),
      rootsWord (dyadicQuery p s a) = (List.finRange I.n).flatMap (rowRoots d c C (V5TrialDriver.trialInput C p a)))
    (matched : d.Matches f) (pos : 0 < q)
    (ordinal : ∀ k, slot=some k → base.index 700=k)
    (mode : base.index 702 = if slot.isSome then 1 else 0)
    (term : ∀ p, Height H (c p))
    (leaf : ∀ z, -(C:ℚ) ≤ z → z ≤ C → Height U z → ∀ p, Height H (z+c p))
    (wide : 3+2*H ≤ W) (time : StrictTrialRows.clock I N ≤ factor) :
    V5BoundedNativeTrial.Trajectory.TrackedRows
      (V5TrialDriver.replyGrid ((decisionSystem f (q : ℝ)).eval c) C (V5TrialDriver.biasBits I.n C))
      StrictTrialRows.fragment B W L (stored base slot old rootsWord) factor := by
  constructor
  intro h p s a cube len m persist safe hp hs raw
  let x := V5TrialDriver.trialInput C p a
  let hist := timeline old rootsWord h
  let ref := fun j => reference base slot (rowHistory d c C x hist j)
  let F := (decisionSystem f (q : ℝ)).eval c
  let R := V5TrialDriver.replyGrid F C (V5TrialDriver.biasBits I.n C)
  have entry : ref 0 = stored base slot old rootsWord h := by
    simp [ref,rowHistory,stored,hist]
  have done : ref I.n = stored base slot old rootsWord (V5BoundedNativeTrial.Trajectory.extend R h p s a) := by
    unfold ref stored V5BoundedNativeTrial.Trajectory.extend timeline rowHistory hist
    have all : (List.finRange I.n).take I.n = List.finRange I.n := by simp
    rw [all]
    simp [timeline,roots,x,List.append_assoc]
  have stable (j : ℕ) : TrackedRows.Pinned (ref 0) (ref j) := by
    constructor
    · have nz : 64 ≠ base.index 690 := by have := place.capture; omega
      exact (StrictTrialRows.data_reference base _ _ _ nz).trans
        (StrictTrialRows.data_reference base _ _ _ nz).symm
    · intro r hr
      have h₁ : r ≠ 686 := by simp at hr; omega
      have h₂ : r ≠ 688 := by simp at hr; omega
      exact (StrictTrialRows.index_reference base _ _ _ h₁ h₂).trans
        (StrictTrialRows.index_reference base _ _ _ h₁ h₂).symm
  have runs := TrackedRows.run F StrictTrialRows.cellFragment L ref (entry.symm ▸ rows h) stable
    p s a cube (StrictTrialRows.cell I d f q c x L base slot hist C U H Hg W place
      (fun j => setup (rowHistory d c C x hist j)) matched pos ordinal mode term leaf wide)
    time len m (entry.symm ▸ persist) safe hp hs (entry.symm ▸ raw)
  simpa only [done,StrictTrialRows.fragment] using runs

end EF1FPO.StrictTrackedCallback
