import EF1FPO.StronglyPolynomial.StrictRowEntry
import EF1FPO.StronglyPolynomial.StrictLoop

/-! The physically executed scaled point agrees with the ordinary controller
visit and with the ordinal recorder after its complete query batch. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictPoint

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open NativePrimitiveNames (strictCount strictIndex)
open V5NativeShortQuery (budget Snap capM centre)
open V5EllipsoidNativeSearch (horizon)
open V5TightPathsRAM.Reader (roster)
open V5NativeSearchSetup (Mem)
open V5StrictRecorder.Dialogue (probe)
open V5StrictRecorder.Dialogue.Search
open V5StrictRecorder.Dialogue.Search.Strict (costBound bats)
open V5NativeCallback (Layout)
open V5NativeGridCodec (CodecSafe WidthPredicate)
open V5RamSize (Height)
open StrictTrialRows (reference index_reference data_reference)
open StrictTrackedCallback (stored timeline)
open StrictCall (factors world accepts)
open StrictLoop (searchState src RecorderAt Receipt)

noncomputable def rootsOf {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (k : ℕ) (z : Fin (strictCount J) → ℤ) :=
  (bats matched (costBound (strictCount J) k) (fun e => z (strictIndex e))).roots

noncomputable def recordedRef {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (k : ℕ) (z : Fin (strictCount J) → ℤ) (a : Mem) (slot : Option ℕ)
    (past : List (ℚ × Bool)) (h : Transcript) : Mem :=
  stored a slot (past.map Prod.fst) (rootsOf matched k z) h

structure Result {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (i : J.Agent) (q : ℚ) (slot : Option ℕ)
    (past : List (ℚ × Bool)) (L : Layout) (a t : Mem) (k capWord B H : ℕ) : Prop where
  point : ∃ (z : Fin (strictCount J) → ℤ) (y : GridNumerator J.n) (h : Transcript),
    V5NativeShortPoint.IntegerCenterResult (StrictPlan.G f q) id
      (searchState d f q k).2 (V5ShortScaleRAM.gridAt (strictCount J) k)
      L (recordedRef matched k z a slot past h) t z y
  snap : Snap (horizon (strictCount J) (capM J.n)) k t
  receipt : Receipt matched i q slot capWord k B H past t

theorem run {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (i : J.Agent) (q : ℚ) (slot : Option ℕ) (pos : 0<q)
    (past : List (ℚ × Bool)) (L : Layout) (a : Mem) (k capWord B H X V Hg W : ℕ)
    (S : Set ℕ) (initial : Mem)
    (entry : V5NativeShortQuery.PointEntry (n:=J.n) (searchState d f q k).2 L k
      (budget ExactController.coefficient ExactController.degree J.n (strictCount J) k) W S initial a)
    (lowCost : L.dataLo≤a.index 82) (pointer : a.index 690=capWord)
    (safe : CodecSafe W a) (positive : ∀ e, 0 < factors d e)
    (short : V5ExactSearch.ShortCenter (capM J.n) (searchState d f q k).2)
    (bounded : budget ExactController.coefficient ExactController.degree J.n (strictCount J) k≤B)
    (hx : ∀ j, Height V (d.rho j)) (hv : ∀ j g, Height V (J.v j g))
    (height : V+(V*(J.m+1)+J.m)≤H)
    (captureSaved : L.saved 686 ∧ L.saved 688 ∧ L.saved 690)
    (build : ∀ v z, V5ShortScaleRAM.Output z a v k (V5ShortScaleRAM.gridAt (strictCount J) k) J.n →
      (∀ e, (2:ℚ)^(V5ShortScaleRAM.gridAt (strictCount J) k)*(searchState d f q k).2 e=(z e:ℚ)) →
      StrictRowEntry.Scaled J d q slot (past.map Prod.fst) z L a v k
        (budget ExactController.coefficient ExactController.degree J.n (strictCount J) k) X Hg W) :
    ∃ t, (V5NativeShortPoint.integerFragment ExactController.program StrictTrialRows.fragment).Run
      (WidthPredicate W) a
      (V5NativeShortPoint.integerClock ExactController.program (StrictTrialRows.clock J X)
        (strictCount J) k (V5ShortScaleRAM.gridAt (strictCount J) k) J.n
        (budget ExactController.coefficient ExactController.degree J.n (strictCount J) k)) t ∧
      Result matched i q slot past L a t k capWord B H := by
  let D := strictCount J
  let n := J.n
  let p := ExactController.program
  let A := ExactController.coefficient
  let e := ExactController.degree
  let pow := V5ShortScaleRAM.gridAt D k
  let E := V5ShortScaleRAM.capExp D k pow
  let C := V5ShortScaleRAM.scale D k pow
  let Bt := budget A e n D k
  let P := searchState d f q k
  let G := StrictPlan.G f q
  let r := factors d
  let R := roster n D
  let live := StrictTrialRows.clock J X
  let post := fun z y => StrictPlan.ReplayPost p f q z C Bt y
  let anchors := fun (v : Mem) (z : Fin D → ℤ) (y : GridNumerator n)
    (plan : TrackedCenter.Plan p StrictTrialRows.fragment G id z L a v pow E Bt W live (post z y)) =>
      plan.ref=recordedRef matched k z v slot past ∧ plan.entry=recordedRef matched k z a slot past ∧
      StrictTrialRows.Placement J L v ∧ a.index 690=v.index 690
  have dim : 2≤D := by unfold D strictCount; omega
  have heightAt : ∀ i, Height (V5ShortScaleRAM.height D k) (P.2 i) :=
    V5ReplayPairRAM.TrialReplay.center_height r G k dim positive
  have grid : V5ShortScaleRAM.OnGrid pow P.2 := V5ShortScaleRAM.sign_grid (V5ExactSearch.query r (src f q)) k
  have builder : ∀ v z, V5ShortScaleRAM.Output z a v k pow n →
      (∀ i, (2:ℚ)^pow * P.2 i=(z i:ℚ)) →
      (∀ i, |(z i:ℝ)| ≤ (C:ℝ)) →
      ∃ y, ∃ plan : TrackedCenter.Plan p StrictTrialRows.fragment G id z L a v pow E Bt W live (post z y),
        y=plan.target ∧ anchors v z y plan := by
    intro v z sc ord magn
    obtain ⟨ws,state,pointer,place,recorded,word,ordinal,mode,sep,low,setup,shortRows,term,leaf,wide⟩ :=
      build v z sc ord
    obtain ⟨y,plan,fixed,ref,origin⟩ := StrictPlan.build J d f p A e k pow W live X
      (E+2*Bt) ((E+2*Bt)+E+3) Hg ExactController.verified q pos matched slot (past.map Prod.fst) L a v z
      sc pointer state place recorded word ordinal mode sep low
      ws magn setup shortRows term leaf wide le_rfl
    exact ⟨y,plan,fixed.symm,ref,origin,place,pointer⟩
  obtain ⟨t,v,z,h,bits,y,plan,native,persist,valid,seen,same,kept,solved⟩ :=
    TrackedCenter.run_with p StrictTrialRows.fragment G id P.2 J.hn L a entry.saveCosts ⟨lowCost,entry.costRoom⟩
      entry.scale grid heightAt safe entry.wide post anchors builder
  obtain ⟨ref,origin,place,atCap⟩ := kept
  have value : V5NativeShortPoint.IntegerCenterResult G id P.2 pow L
      (recordedRef matched k z a slot past h) t z y := by rwa [same,←origin]
  have snap : Snap (horizon D (capM n)) k t := by
    have ix (j : ℕ) (saved : L.saved j) (scale : ¬V5ShortScaleRAM.IndexScratch j) (lo : j<686) :
        t.index j=a.index j :=
      (value.framedIndex j saved scale).trans (index_reference _ _ _ _ (by omega) (by omega))
    exact ⟨(ix _ entry.saveIter (by norm_num [V5NativeShortQuery.snapIter,V5ShortScaleRAM.IndexScratch])
        (by decide)).trans entry.controls.1,
      (ix _ entry.saveStop (by norm_num [V5NativeShortQuery.snapStop,V5ShortScaleRAM.IndexScratch])
        (by decide)).trans entry.controls.2⟩
  have ht : ∀ i, |(z i:ℝ)| ≤ (C:ℝ) := by
    intro i
    exact_mod_cast (GridQueryWidth.coefficient _ z heightAt value.scaleCosts i).2
  obtain ⟨recovered,elapsed,last,exec,clock,halt,sameHist,sameBits⟩ := seen
  have visit := V5StrictRecorder.Dialogue.Search.Strict.visit matched r R (accepts d i) p q pos k P z elapsed last
    value.scaleCosts ht exec halt
  have verdict := V5StrictRecorder.Dialogue.Search.Strict.finish_at matched r R (accepts d i) p k P z last y
    value.scaleCosts (sameBits.symm ▸ recovered) G value.greatest short
  let xs := timeline (past.map Prod.fst) (rootsOf matched k z) h
  have read : V5NativeCallback.Persistent L (reference v slot xs) t := by
    rw [ref] at persist
    exact persist
  have address : t.index 690=capWord :=
    ((read.2.2.1 _ captureSaved.2.2).trans (index_reference _ _ _ _ (by decide) (by decide))).trans
      (atCap.symm.trans pointer)
  have inside : L.dataLo≤v.index 690 ∧ v.index 690<L.send := by
    rw [place.low]
    exact ⟨by have := place.capture; omega,place.after⟩
  have recorded := StrictTrialRows.external_reference v t slot xs L read
    captureSaved.1 captureSaved.2.1 captureSaved.2.2 inside
  have captured : t.data capWord=(V5StrictRecorder.rootAt xs slot).getD 0 := by
    rw [←pointer,atCap,read.2.2.2 _ inside.1 inside.2]
    simp [reference]
  have added : xs = (past++observations p (world matched i) (probe q) k P h.reverse).map Prod.fst := by
    rw [List.map_append,StrictVisit.observations_eq]
    unfold xs timeline
    have layout : ((world matched i) k P).batches.roots = rootsOf matched k z := by
      unfold world V5StrictRecorder.Dialogue.Search.Strict.center rootsOf
      dsimp only
      rw [V5StrictRecorder.Dialogue.Search.Strict.integerCosts_eq k P z value.scaleCosts]
    rw [layout]
  have wide : ∀ a yes, (a,yes)∈observations p (world matched i) (probe q) k P h.reverse →
      0<a ∧ Height H a := by
    intro a yes hm
    have checked := StrictVisit.heights matched i q k P z h.reverse V V
      (fun ex hx => valid ex (by simpa using hx)) value.scaleCosts ht hx hv a yes hm
    exact ⟨checked.1,checked.2.mono height⟩
  exact ⟨t,native,⟨⟨z,y,h,value⟩,snap,
    ⟨elapsed,last,h.reverse,by simpa only [sameHist,p,P,world,r,R,n,D] using visit,clock.trans bounded,verdict,
      ⟨address,by rwa [←added],by rwa [←added]⟩,wide⟩⟩⟩

end EF1FPO.StronglyPolynomial.StrictPoint
