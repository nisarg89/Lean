import EF1FPO.StronglyPolynomial.StrictPoint
import EF1FPO.StronglyPolynomial.StrictSnapshot
import EF1FPO.StronglyPolynomial.TrackedTrialTail
import EF1FPO.StronglyPolynomial.ColdReplayProvider

/-! One physical ellipsoid query, from the live geometry through the tracked
short point, tight-path discovery, exact comparison and packed result. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace EF1FPO.StronglyPolynomial.StrictRound

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem layout)
open NativePrimitiveNames (strictCount)
open V5NativeShortQuery (capM centre budget Hit Snap)
open V5NativeGridCodec (CodecSafe WidthPredicate)
open V5EllipsoidLoopRAM (Active Frame Reply)
open V5EllipsoidNativeSearch (ports Ready Cut horizon signedAsk)
open V5TightPathsRAM.Reader (roster)
open V5RamSize (Height)
open RuntimeWorkspace
open StrictLoop (src searchState RecorderAt Receipt)
open StrictCall (factors)
open StrictPlan (G)
open StrictTrialRows (reference index_reference data_reference)
open V5ReplayPairRAM.TrialReplay (pairWidth searchBase trackedIndices)

noncomputable def clock (n D X point : ℕ) : ℕ :=
  2+((TrialPreparation.clockPolynomial ExactController.coefficient ExactController.degree).eval X+
    (point+(((ReplayRewire.clock D n+3)+V5TightPathsRAM.Reader.cost n D)+
      (V5ReplayRosterRAM.cost n D (V5ReplayPairRAM.cost D (capM n))+
        ((12*limitCap D n+120)+3)))))

structure Limits (J : Instance) (X N V B H : ℕ) (W : ℕ) (point : ℕ) : Prop where
  bounds : TrialBudget.Bound (strictCount J) J.n N ExactController.coefficient ExactController.degree
  prepares : SolverResidence.TrialBudget (strictCount J) J.n X ExactController.coefficient ExactController.degree W
  space : 4*N+3 ≤ X
  shortWidth : V5ShortTrialEnvelope.budget X ≤ W
  rowWidth : 3+2*X ≤ W
  readerWidth : 6*X+5 ≤ W
  rootHeight : V+(V*(J.m+1)+J.m)≤H
  history : ∀ k < horizon (strictCount J) (capM J.n),
    budget ExactController.coefficient ExactController.degree J.n (strictCount J) k ≤ B
  time : ∀ k < horizon (strictCount J) (capM J.n),
    V5NativeShortPoint.integerClock ExactController.program (StrictTrialRows.clock J X) (strictCount J) k
      (V5ShortScaleRAM.gridAt (strictCount J) k) J.n
      (budget ExactController.coefficient ExactController.degree J.n (strictCount J) k) ≤ point

theorem run {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (i : J.Agent) (q : ℚ) (pos : 0<q) (slot : Option ℕ)
    (root val rho weight X N V Fr Hg B H W point k : ℕ)
    (registered alloc loaded anchor s : Mem) (past : List (ℚ × Bool))
    (physical : Placement false J.n J.m root val rho weight X registered alloc)
    (launch : SolverLaunch.Ready (factorBase root J.n) (strictCount J) J.n J.m X alloc loaded anchor)
    (apart : limitCap (strictCount J) J.n < factorBase root J.n)
    (valHigh : limitCap (strictCount J) J.n < val) (rhoHigh : limitCap (strictCount J) J.n < rho)
    (valEnd : val+J.n*J.m ≤ factorBase root J.n) (rhoEnd : rho+J.n ≤ factorBase root J.n)
    (input : StrictRowEntry.Input J d q slot val rho (factorBase root J.n) Hg W anchor)
    (factorValues : ∀ e : Fin (strictCount J), anchor.data (factorBase root J.n+e.val)=factors d e)
    (factorHeight : ∀ e, Height Fr (factors d e)) (positive : ∀ e, 0 < factors d e)
    (pair : ∀ k < horizon (strictCount J) (capM J.n), pairWidth J.n (strictCount J) k Fr ≤ W)
    (rawRho : ∀ j : J.Agent, Height V (d.rho j)) (rawVal : ∀ j g, Height V (J.v j g))
    (limits : Limits J X N V B H W point) (hk : k < horizon (strictCount J) (capM J.n))
    (active : Active ports (horizon (strictCount J) (capM J.n)) k s)
    (ready : Ready (factors d) (src f q) (layout (strictCount J)) k s)
    (short : V5ExactSearch.ShortCenter (capM J.n) (V5EllipsoidStepRAM.center (strictCount J) (layout (strictCount J)) s))
    (resident : SolverResidence.Resident (factorBase root J.n) (strictCount J) J.n J.m anchor s)
    (recorded : RecorderAt s (captured (factorBase root J.n) (strictCount J) J.n J.m) slot (past.map Prod.fst))
    (safe : CodecSafe W s) :
    let D := strictCount J
    let n := J.n
    let F := factorBase root n
    ∃ t, (StrictCall.shortTrial ExactController.program ExactController.coefficient ExactController.degree).Run
      (WidthPredicate W) s (clock n D X point) t ∧
      Active ports (horizon D (capM n)) k t ∧ Frame (stableScalars F D n J.m) stableIndices s t ∧
      Reply ports (Cut (factors d) (src f q) (layout D) (searchBase D n) (limitCap D n))
        (Hit (V5ReplayPairRAM.TrialReplay.Layout.tape n D F) 260) k
        (signedAsk (factors d) (src f q) k) t ∧
      Receipt matched i q slot (captured F D n J.m) k B H past t := by
  let D := strictCount J
  let n := J.n
  let F := factorBase root n
  let m := J.m
  let r := factors d
  let system := G f q
  let R := roster n D
  let L := callback F D n m X
  let S := stableScalars F D n m
  let Cw := captured F D n m
  let A := ExactController.coefficient
  let e := ExactController.degree
  have dim : 2≤D := by unfold D strictCount; omega
  have capLt : limitCap D n < Cw := by
    have room : F ≤ Cw := by unfold Cw captured RuntimeWorkspace.scaled RuntimeWorkspace.costs; omega
    exact apart.trans_le room
  have geoHigh : 1024≤limitCap D n := by
    unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base layout V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  have capScale : 65≤Cw := by omega
  have capNo : Cw ∉ S := by
    have band : F+D ≤ Cw ∧ F ≤ Cw := by
      unfold Cw captured RuntimeWorkspace.scaled RuntimeWorkspace.costs
      omega
    intro hc
    change (limitCap D n<Cw ∧ Cw<F) ∨ (F≤Cw ∧ Cw<F+D) ∨
      (RuntimeWorkspace.scaled F D n≤Cw ∧ Cw<Cw) ∨ (Cw+1≤Cw ∧ Cw<Cw+10) at hc
    omega
  have capBeforeSend : Cw<L.send := by
    change captured F D n m < send F D n m
    unfold captured RuntimeWorkspace.scaled RuntimeWorkspace.costs send edgeBase forestBase V5NativeSearchSetup.endAddr
    omega
  have costAbove : RuntimeWorkspace.costs F D n+D ≤ Cw := by
    unfold Cw captured RuntimeWorkspace.scaled RuntimeWorkspace.costs
    omega
  have save := V5NativeShortQuery.save_correct s W safe
  obtain ⟨a,prepRun,prep,pointReady⟩ := StrictPrepare.run r system R F m X A e W k alloc loaded anchor s
    J.hn launch apart limits.prepares hk active ready resident safe
  have address : a.index 690=s.index 690 := prep.high 690 (by decide)
  have aCost : a.index 82=RuntimeWorkspace.costs F D n :=
    prep.costBase.trans ((resident.index _ (by change 82∈stableIndexList; decide)).trans launch.costs)
  have room : L.dataLo≤a.index 82 := by
    change 64 ≤ a.index 82
    rw [aCost]
    have between : limitCap D n < F := apart
    have lo : 1024≤F := geoHigh.trans between.le
    unfold RuntimeWorkspace.costs
    omega
  have short' : V5ExactSearch.ShortCenter (capM n) (searchState d f q k).2 := by
    rw [ready.2.2] at short
    exact short
  obtain ⟨v,pointRun,seen⟩ := StrictPoint.run matched i q slot pos past L a k Cw B H X V Hg W S
    (V5NativeShortQuery.saved s) prep.point room (address.trans recorded.addr) prepRun.safe_end positive short'
    (limits.history k hk) rawRho rawVal limits.rootHeight
    (by change 686∈savedSlots ∧ 688∈savedSlots ∧ 690∈savedSlots; decide)
    (fun w z out cs => StrictRowEntry.scaled J d f q root val rho weight X N A e Hg W k slot (past.map Prod.fst)
      registered alloc loaded anchor s a w z physical launch apart valHigh rhoHigh valEnd rhoEnd input positive
      limits.bounds limits.space limits.shortWidth limits.rowWidth hk resident recorded.agrees
      (by rw [recorded.addr]; exact recorded.value) prep out cs)
  obtain ⟨z,y,h,solved⟩ := seen.point
  let xs := StrictTrackedCallback.timeline (past.map Prod.fst) (StrictPoint.rootsOf matched k z) h
  let a' := reference a slot xs
  let s' := reference s slot xs
  let anchor' := reference anchor slot xs
  let S' := S ∪ {Cw}
  let home (t : Mem) := ∀ j ∈ trackedIndices, anchor'.index j=t.index j
  let readyPoint (t : Mem) :=
    SolverResidence.PointReady r system R F m X A e W anchor t ∧
    ∀ j, j=686 ∨ j=688 → t.index j=anchor'.index j
  have hi : 65 ≤ s.index 690 := by rwa [recorded.addr]
  have notHeld : s.index 690∉S := by rwa [recorded.addr]
  have sep : a.index 82 ≤ a.index 690 := by
    rw [aCost,address,recorded.addr]
    exact (Nat.le_add_right _ D).trans costAbove
  have prep' := StrictSnapshot.prepared prep address hi sep notHeld slot xs
  have away : limitCap D n < s.index 690 := recorded.addr.symm ▸ capLt
  have ready' := StrictSnapshot.ready (G:=system) (R:=R) ready away slot xs
  have home' := StrictSnapshot.resident resident notHeld slot xs
  have active' : Active ports (horizon D (capM n)) k s' := by
    exact ⟨(index_reference _ _ _ _ (by decide) (by decide)).trans active.iter,
      (index_reference _ _ _ _ (by decide) (by decide)).trans active.stop,
      (index_reference _ _ _ _ (by decide) (by decide)).trans active.zero⟩
  have above (j : ℕ) (hj : j∈S') : limitCap D n<j := by
    rcases hj with hs|eq
    · exact (RuntimeWorkspace.stability (m:=m) apart).1 j hs
    · change j=Cw at eq
      exact eq.symm ▸ capLt
  have sameRecorder (g x : Mem) (j : ℕ) (hj : j=686 ∨ j=688) :
      (reference g slot xs).index j=(reference x slot xs).index j := by
    rcases hj with rfl|rfl <;> simp [reference]
  have atPoint : readyPoint a' := ⟨⟨k,hk,s',ready',home',prep'⟩,fun j hj => sameRecorder a anchor j hj⟩
  have atHome : home s' := by
    intro j hj
    rcases hj with hs|hrec
    · have a : j∈stableIndexList := hs
      have j6 : j≠686 := ne_of_mem_of_not_mem a (by decide)
      have j8 : j≠688 := ne_of_mem_of_not_mem a (by decide)
      exact (index_reference _ _ _ _ j6 j8).trans ((resident.index j hs).symm.trans
        (index_reference _ _ _ _ j6 j8).symm)
    · change j=686 ∨ j=688 at hrec
      exact sameRecorder anchor s j hrec
  have hFore : alloc.index 604=forestBase F D n := by
    simpa only [StrictRowEntry.dimension J] using physical.forest
  have hEdge : alloc.index 606=edgeBase F D n := by
    simpa only [StrictRowEntry.dimension J] using physical.edge
  have stableAnchor (j : ℕ) (hj : j∈stableIndices) : anchor'.index j=anchor.index j := by
    have a : j∈stableIndexList := hj
    exact index_reference _ _ _ _ (ne_of_mem_of_not_mem a (by decide)) (ne_of_mem_of_not_mem a (by decide))
  have prepareBound : TrialBudget.Bound D n X A e := by
    refine ⟨limits.bounds.dim.trans (by have := limits.space; omega),
      limits.bounds.agents.trans (by have := limits.space; omega),
      limits.bounds.normal.trans (by have := limits.space; omega),
      limits.bounds.count.trans (by have := limits.space; omega),?_⟩
    intro k hk
    obtain ⟨k1,k2,k3,k4,k5,k6,k7⟩ := limits.bounds.round k hk
    have lt : N≤X := by have := limits.space; omega
    exact ⟨k1.trans lt,k2.trans lt,k3.trans lt,k4.trans lt,k5.trans lt,k6.trans lt,k7.trans lt⟩
  have extract := V5ReplayPairRAM.TrialReplay.extract_tracked r system F W L S' anchor'.index readyPoint apart dim positive above
    (fun k hk a v z y phys snap got => by
      obtain ⟨old,rec⟩ := phys
      have supplied := ColdReplayProvider.at_point r system alloc loaded anchor launch hFore hEdge apart dim positive
        factorValues factorHeight prepareBound limits.readerWidth pair k hk a v z y old snap got
      have indexed : V5ReplayPairRAM.TrialReplay.ColdAt r system F W anchor'.index k v := by
        refine { supplied with geometry := { supplied.geometry with held := ?_ } }
        intro j hj
        exact (supplied.geometry.held j hj).trans (stableAnchor j hj).symm
      exact ⟨indexed,fun j hj => (got.framedIndex _ (by change j ∈ savedSlots; rcases hj with rfl|rfl <;> decide)
        (by rcases hj with rfl|rfl <;> simp [V5ShortScaleRAM.IndexScratch])).trans (rec j hj)⟩)
  obtain ⟨replay,pack⟩ := V5ReplayPairRAM.TrialReplay.native_services_tracked
    r system F W S' anchor'.index home apart positive above (fun _ h => h)
  have watched (j : ℕ) (hj : j∈S') : v.data j=s'.data j := by
    have hi : 65≤j := by have := above j hj; omega
    have clear : j<L.send ∧ V5ShortScaleRAM.Outside (a'.index 82) D j := by
      rw [show a'.index 82=a.index 82 from index_reference _ _ _ _ (by decide) (by decide)]
      rcases hj with hs|eq
      · exact ⟨(prep.point.hold j hs).2.1,(prep.point.hold j hs).2.2.2⟩
      · change j=Cw at eq
        subst j
        exact ⟨capBeforeSend,Or.inr (aCost.symm ▸ costAbove)⟩
    exact (solved.framedData _ (by change 64≤j; omega) clear.1 (by omega) clear.2).trans
      (prep'.data _ (by omega) (by omega))
  let tape := V5ReplayPairRAM.TrialReplay.Layout.tape n D F
  obtain ⟨t,tail,native,frame,reply⟩ := TrackedTrialTail.run r system R (layout D) L tape
    V5ReplayPairRAM.TrialReplay.bases 260 (searchBase D n) (limitCap D n) S' trackedIndices
    home readyPoint _ V5ReplayPairRAM.TrialReplay.service _ _ positive extract replay pack
    (V5ReplayPairRAM.TrialReplay.status_safe n D F (geoHigh.trans apart.le)) k hk a' s' v z y
    active' ready' short' atHome atPoint pointRun.safe_end seen.snap watched solved
  have stable : Frame S stableIndices s t := by
    refine ⟨?_,?_⟩
    · intro j hj
      exact (frame.scalar j (.inl hj)).trans (data_reference _ _ _ _ (ne_of_mem_of_not_mem hj notHeld))
    · intro j hj
      have a : j∈stableIndexList := hj
      exact (frame.index j (.inl hj)).trans
        (index_reference _ _ _ _ (ne_of_mem_of_not_mem a (by decide)) (ne_of_mem_of_not_mem a (by decide)))
  have atCw : t.index 690=Cw := (stable.index _ (by change 690∈stableIndexList; decide)).trans recorded.addr
  have vMatches (j : ℕ) (hj : j=686 ∨ j=688) : t.index j=v.index j := by
    have hmem : j∈trackedIndices := .inr hj
    exact (frame.index j hmem).trans ((sameRecorder s a j hj).trans
      (solved.framedIndex _ (by change j ∈ savedSlots; rcases hj with rfl|rfl <;> decide)
        (by rcases hj with rfl|rfl <;> simp [V5ShortScaleRAM.IndexScratch])).symm)
  have capturedSame : t.data Cw=v.data Cw :=
    (frame.scalar _ (.inr rfl)).trans (watched _ (.inr rfl)).symm
  have cert : Receipt matched i q slot Cw k B H past t := by
    rcases seen.receipt.actual with ⟨elapsed,last,events,visit,time,result,rec,wide⟩
    refine ⟨⟨elapsed,last,events,visit,time,result,⟨atCw,⟨?_,?_⟩,?_⟩,wide⟩⟩
    · exact (vMatches 686 (.inl rfl)).trans rec.agrees.1
    · rw [vMatches 688 (.inr rfl),atCw,capturedSame,←rec.addr]
      exact rec.agrees.2
    · exact capturedSame.trans rec.value
  exact ⟨t,save.seq (prepRun.seq ((pointRun.mono (limits.time k hk)).seq tail)),native,stable,reply,cert⟩

end EF1FPO.StronglyPolynomial.StrictRound
