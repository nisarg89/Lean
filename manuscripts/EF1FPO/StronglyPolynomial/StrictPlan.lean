import EF1FPO.StronglyPolynomial.StrictReference
import EF1FPO.StronglyPolynomial.StrictTrackedCallback
import EF1FPO.StronglyPolynomial.TrackedCenter
import EF1FPO.StronglyPolynomial.ExactController
import EF1FPO.StronglyPolynomial.StrictSearchDialogue

/-! The exact same bit computation supplies both the native short point and its
ghost trace. Mutable recorder words are the only changed snapshot components. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictPlan

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec RAM.Tape BitRAM
open NativePrimitiveNames (strictCount strictIndex strictNames)
open V5DecisionSystem (Primitive decisionSystem)
open V5NativeExactReadout (reindex)
open V5NativeShortPoint (Workspace ScaledEntry Mem rationalMap realMap)
open V5NativeCallback (Layout)
open V5RamSize (Height)
open StrictTrialRows (reference index_reference data_reference)
open StrictTrackedCallback (stored timeline)

noncomputable def G {J : Instance} (f : V5Localize.Factors J) (q : ℚ) :=
  reindex (strictNames J) (decisionSystem f (q : ℝ))

def costs {J : Instance} (z : Fin (strictCount J) → ℤ) : Primitive J → ℚ :=
  fun e => (z (strictIndex e) : ℚ)

def ReplayPost {J : Instance} (p : BitProgram) (f : V5Localize.Factors J) (q : ℚ)
    (z : Fin (strictCount J) → ℤ) (C B : ℕ) (y : GridNumerator J.n) (h : Transcript) (w : Word) : Prop :=
  V5BoundedNativeTrial.Recovered C y w ∧
    ExactController.Visited (p:=p) (ExactController.replies (realMap (G f q) z) C)
      (ExactController.input J.n C) B h w

theorem build (J : Instance) (d : V5DecisionAlgorithm.Input J) (f : V5Localize.Factors J)
    (p : BitProgram) (A e j pow W factor N U H Hg : ℕ) (ctrl : ExactController.Verified p A e)
    (q : ℚ) (pos : 0<q) (matched : d.Matches f)
    (slot : Option ℕ) (old : List ℚ) (L : Layout) (m v : Mem) (z : Fin (strictCount J) → ℤ)
    (sc : V5ShortScaleRAM.Output z m v j pow J.n)
    (capPointer : m.index 690=v.index 690) (state : ScaledEntry v J.n pow (V5ShortScaleRAM.capExp (strictCount J) j pow))
    (place : StrictTrialRows.Placement J L v)
    (present : RecordedRivals.External v slot old)
    (captured : v.data (v.index 690)=(V5StrictRecorder.rootAt old slot).getD 0)
    (ordinal : ∀ k, slot=some k → v.index 700=k)
    (mode : v.index 702 = if slot.isSome then 1 else 0)
    (cApart : m.index 82+strictCount J ≤ m.index 690)
    (dataLo : L.dataLo=64) :
    let b := V5ShortScaleRAM.capExp (strictCount J) j pow
    let C := 2^b
    let B := ExactController.budget A e J.n C
    Workspace L v J.n B →
    (∀ e, |(z e : ℝ)| ≤ (C:ℝ)) →
    (∀ hs, StrictCell.Setup J d q (costs z) L (reference v slot hs) C Hg W) →
    (∀ hs, ShortRows.Setup L (reference v slot hs) J.n B C b N U H W) →
    (∀ e, Height H (costs z e)) →
    (∀ x, -(C:ℚ) ≤ x → x ≤ C → Height U x → ∀ e, Height H (x+costs z e)) →
    3+2*H ≤ W → StrictTrialRows.clock J N ≤ factor →
    ∃ y, ∃ plan : TrackedCenter.Plan p StrictTrialRows.fragment (G f q) id z L m v pow b B W factor
      (ReplayPost p f q z C B y), plan.target=y ∧
      let roots := (V5StrictRecorder.Dialogue.Search.Strict.bats matched C (fun e => z (strictIndex e))).roots
      plan.ref=stored v slot old roots ∧ plan.entry=stored m slot old roots := by
  intro b C B workspace bound strict short term leaf wide time
  let intCost (e : Primitive J) : ℤ := z (strictIndex e)
  let sentinel := V5StrictRecorder.Dialogue.Search.Strict.sentinel C
  have low : sentinel ≤ (intCost .floor : ℚ) :=
    V5StrictRecorder.Dialogue.Search.Strict.floor_of_bound C z bound
  let rootsWord := (V5StrictRecorder.Dialogue.Search.Strict.bats matched C intCost).roots
  have roots (u s : ℕ) (a : GridNumerator J.n) :
      rootsWord (dyadicQuery u s a) = (List.finRange J.n).flatMap
        (StrictTrialRows.rowRoots d (costs z) C (V5TrialDriver.trialInput C u a)) := by
    have h := V5StrictRecorder.Dialogue.Search.Strict.bats_roots matched C intCost low (u,s,a)
    exact h
  obtain ⟨y,great,source⟩ := ExactController.run p A e ctrl (G f q) z C J.hn
    (by dsimp only [C]; positivity) bound
  let ref := stored v slot old rootsWord
  let logical := stored m slot old rootsWord
  obtain ⟨words,_,_,_,_,_,df,ix⟩ := sc
  have main := StrictTrackedCallback.run J d f q (costs z) L v slot old rootsWord B C b N U H Hg W factor place
    (fun h => short (timeline old rootsWord h)) strict roots matched pos ordinal mode term leaf wide time
  have eval : rationalMap (G f q) (z ∘ id) = (decisionSystem f (q : ℝ)).eval (costs z) := by
    funext x i
    exact NativePrimitiveNames.reindex_eval_at (strictNames J) (decisionSystem f (q : ℝ))
      (fun e => (z e : ℚ)) (costs z) (fun _ => rfl) x i
  have initial : V5NativeCallback.Persistent L (ref []) v := by
    simpa [ref,stored,timeline] using
      StrictReference.initial L v slot old workspace.send workspace.recv present captured
  refine ⟨y,⟨y,great,ref,logical,?_,?_,initial,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro h
    exact StrictReference.workspace workspace slot (timeline old rootsWord h)
  · intro h
    exact StrictReference.scale state place.capture slot (timeline old rootsWord h)
  · simpa [C,B,ReplayPost,ExactController.budget,ExactController.replies,ExactController.input,
      Function.comp_def,Nat.cast_pow] using source
  · simpa only [eval] using main
  · intro h
    exact index_reference _ _ _ _ (by decide) (by decide)
  · intro h i
    have away : m.index 82+i.val ≠ v.index 690 := by
      rw [← capPointer]
      have := i.isLt
      omega
    exact (data_reference _ _ _ _ away).trans (words i)
  · intro h i _ hs
    by_cases a : i=686
    · subst i; rfl
    by_cases b : i=688
    · subst i; rfl
    exact (index_reference _ _ _ _ a b).trans ((ix i hs).trans (index_reference _ _ _ _ a b).symm)
  · intro h i lo _ h64 free
    have high := lo
    rw [dataLo] at high
    by_cases hits : i=m.index 690
    · subst i
      simp [ref,logical,stored,reference,capPointer]
    exact (data_reference _ _ _ _ (by rwa [← capPointer])).trans
      ((df i (by omega) (by omega) (by omega) (by omega) h64 free).trans
        (data_reference _ _ _ _ hits).symm)

end EF1FPO.StronglyPolynomial.StrictPlan
