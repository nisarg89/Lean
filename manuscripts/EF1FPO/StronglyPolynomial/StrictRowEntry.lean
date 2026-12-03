import EF1FPO.StronglyPolynomial.StrictPrepare
import EF1FPO.StronglyPolynomial.StrictCall
import EF1FPO.StronglyPolynomial.StrictPlan
import EF1FPO.StronglyPolynomial.StrictWorkspace
import EF1FPO.StronglyPolynomial.GridQueryWidth
import EF1FPO.StronglyPolynomial.TrialReplayBounds

/-! Instantiate the strict dyadic row from one actual prepared and scaled
memory. Its immutable input and recorder cells are separately tracked. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace EF1FPO.StronglyPolynomial.StrictRowEntry

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem)
open V5NativeShortQuery (budget centre capM)
open V5TightPathsRAM.Reader (roster)
open V5NativeShortPoint (Workspace ScaledEntry)
open V5RamSize (Height)
open RuntimeWorkspace
open NativePrimitiveNames (strictCount strictIndex)
open StrictTrialRows (reference index_reference data_reference)
open StrictPlan (G)

local instance (j : ℕ) : Decidable (V5ShortScaleRAM.IndexScratch j) := by
  unfold V5ShortScaleRAM.IndexScratch
  infer_instance

theorem dimension (J : Instance) : RuntimeWorkspace.dimension false J.n J.m = strictCount J := by
  simp [RuntimeWorkspace.dimension,RuntimeWorkspace.levelCount,strictCount,NativePrimitiveNames.gainCount]

structure Input (J : Instance) (d : V5DecisionAlgorithm.Input J) (q : ℚ) (slot : Option ℕ)
    (val rho F Hg W : ℕ) (anchor : Mem) : Prop where
  values : ∀ i : J.Agent, ∀ g : J.Good, anchor.data (val+i.val*J.m+g.val)=J.v i g
  ratios : ∀ i : J.Agent, anchor.data (rho+i.val)=d.rho i
  query : anchor.data (anchor.index 706)=q
  valueHeight : ∀ i g, Height Hg (J.v i g)
  rhoHeight : ∀ i, Height Hg (d.rho i)
  queryHeight : Height Hg q
  gateWidth : V5CutoffRAM.width (3+2*(Hg+Hg)) J.m 1 ≤ W
  rootWidth : 3+2*(Hg+(Hg*(J.m+1)+J.m)) ≤ W
  ordinal : ∀ k, slot=some k → anchor.index 700=k
  mode : anchor.index 702=if slot.isSome then 1 else 0

structure Scaled (J : Instance) (d : V5DecisionAlgorithm.Input J) (q : ℚ)
    (slot : Option ℕ) (old : List ℚ) (z : Fin (strictCount J) → ℤ)
    (L : V5NativeCallback.Layout) (a v : Mem) (k B X Hg W : ℕ) : Prop where
  sender : Workspace L v J.n B
  state : ScaledEntry v J.n (V5ShortScaleRAM.gridAt (strictCount J) k)
    (V5ShortScaleRAM.capExp (strictCount J) k (V5ShortScaleRAM.gridAt (strictCount J) k))
  pointer : a.index 690=v.index 690
  placement : StrictTrialRows.Placement J L v
  present : RecordedRivals.External v slot old
  captured : v.data (v.index 690)=(V5StrictRecorder.rootAt old slot).getD 0
  ordinal : ∀ j, slot=some j → v.index 700=j
  mode : v.index 702=if slot.isSome then 1 else 0
  separation : a.index 82+strictCount J ≤ a.index 690
  low : L.dataLo=64
  setting : let p := V5ShortScaleRAM.gridAt (strictCount J) k
    let E := V5ShortScaleRAM.capExp (strictCount J) k p
    let C := V5ShortScaleRAM.scale (strictCount J) k p
    let U := E+2*B
    let H := U+E+3
    (∀ h, StrictCell.Setup J d q (StrictPlan.costs z) L (reference v slot h) C Hg W) ∧
    (∀ h, ShortRows.Setup L (reference v slot h) J.n B C E X U H W) ∧
    (∀ e, Height H (StrictPlan.costs z e)) ∧
    (∀ x, -(C : ℚ) ≤ x → x ≤ C → Height U x → ∀ e, Height H (x+StrictPlan.costs z e)) ∧ 3+2*H≤W

theorem scaled (J : Instance) (d : V5DecisionAlgorithm.Input J) (f : V5Localize.Factors J) (q : ℚ)
    (root val rho weight X N A e Hg W k : ℕ) (slot : Option ℕ) (roots : List ℚ)
    (received alloc loaded anchor old a v : Mem) (z : Fin (strictCount J) → ℤ)
    (physical : Placement false J.n J.m root val rho weight X received alloc)
    (launch : SolverLaunch.Ready (factorBase root J.n) (strictCount J) J.n J.m X alloc loaded anchor)
    (apart : limitCap (strictCount J) J.n < factorBase root J.n)
    (valHigh : limitCap (strictCount J) J.n < val) (rhoHigh : limitCap (strictCount J) J.n < rho)
    (valEnd : val+J.n*J.m ≤ factorBase root J.n) (rhoEnd : rho+J.n ≤ factorBase root J.n)
    (input : Input J d q slot val rho (factorBase root J.n) Hg W anchor)
    (positive : ∀ e, 0 < StrictCall.factors d e)
    (bounds : TrialBudget.Bound (strictCount J) J.n N A e) (space : 4*N+3 ≤ X)
    (shortWidth : V5ShortTrialEnvelope.budget X ≤ W) (rowWidth : 3+2*X ≤ W)
    (hk : k < V5EllipsoidNativeSearch.horizon (strictCount J) (capM J.n))
    (home : SolverResidence.Resident (factorBase root J.n) (strictCount J) J.n J.m anchor old)
    (recorded : RecordedRivals.External old slot roots)
    (capture : old.data (old.index 690)=(V5StrictRecorder.rootAt roots slot).getD 0)
    (prep : TrialPreparation.Result (n:=J.n)
      (centre (StrictCall.factors d) (G f q) (roster J.n (strictCount J)) k)
      (callback (factorBase root J.n) (strictCount J) J.n J.m X) k
      (budget A e J.n (strictCount J) k) W (stableScalars (factorBase root J.n) (strictCount J) J.n J.m)
      (V5NativeShortQuery.saved old) a)
    (out : V5ShortScaleRAM.Output z a v k (V5ShortScaleRAM.gridAt (strictCount J) k) J.n)
    (scale : ∀ i, (2:ℚ)^(V5ShortScaleRAM.gridAt (strictCount J) k) *
        centre (StrictCall.factors d) (G f q) (roster J.n (strictCount J)) k i = (z i:ℚ)) :
    Scaled J d q slot roots z (callback (factorBase root J.n) (strictCount J) J.n J.m X) a v k
      (budget A e J.n (strictCount J) k) X Hg W := by
  let n := J.n
  let m := J.m
  let D := strictCount J
  let F := factorBase root n
  let L := callback F D n m X
  let E := V5ShortScaleRAM.capExp D k (V5ShortScaleRAM.gridAt D k)
  let C := V5ShortScaleRAM.scale D k (V5ShortScaleRAM.gridAt D k)
  let B := budget A e n D k
  let U := E+2*B
  let H := U+E+3
  let c := StrictPlan.costs z
  let S := stableScalars F D n m
  have eqD : RuntimeWorkspace.dimension false J.n J.m = D := dimension J
  have dim : 2≤D := by unfold D strictCount; omega
  have capHigh : 1024 ≤ limitCap D n := by
    unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base V5NativeSearchSetup.layout
      V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  have high : 1024≤F := capHigh.trans apart.le
  have valSmall : 64 ≤ val := (by decide : 64 ≤ 1024).trans (capHigh.trans valHigh.le)
  have rhoSmall : 64 ≤ rho := (by decide : 64 ≤ 1024).trans (capHigh.trans rhoHigh.le)
  obtain ⟨_,_,_,sE,_,_,sB⟩ := bounds.round k hk
  have bSmall : B≤X := by exact sB.trans (by omega)
  have hSmall : H≤X := by dsimp [H,U]; change E≤N at sE; change B≤N at sB; omega
  have nSmall : n≤X := bounds.agents.trans (by omega)
  have wide : 3+2*H≤W := (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hSmall) 3).trans rowWidth
  have keepSaved (j : ℕ) (h110 : j ≠ 110) (h112 : j ≠ 112) :
      (V5NativeShortQuery.saved old).index j=old.index j := by
    simp [V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,h110,h112]
  have hiAt (j : ℕ) (lo : 450≤j) (free : ¬ V5ShortScaleRAM.IndexScratch j) : v.index j=old.index j :=
    (out.2.2.2.2.2.2.2 j free).trans ((prep.high j lo).trans (keepSaved j (by omega) (by omega)))
  have loAt (j : ℕ) (ll : j<350) (hf : j ∉ TrialPreparation.frameSlots)
      (free : ¬ V5ShortScaleRAM.IndexScratch j)
      (src : (ShortPacking.preparedHeaders (V5NativeShortQuery.saved old)).index j=old.index j) :
      v.index j=old.index j :=
    (out.2.2.2.2.2.2.2 j free).trans ((prep.stable j ll hf).trans src)
  have steady (j : ℕ) (hj : j∈stableIndexList) (port : j∈SolverLaunch.highPorts) (lo : 450≤j)
      (free : ¬ V5ShortScaleRAM.IndexScratch j) :
      v.index j=alloc.index j :=
    (hiAt j lo free).trans ((home.index j hj).trans (launch.ports j port))
  have allAliases (j : ℕ) (hj : j∈StrictWorkspace.aliases) : v.index j=alloc.index j := by
    have spec : StrictWorkspace.aliases.all (fun i => decide
        (i∈stableIndexList ∧ i∈SolverLaunch.highPorts ∧ 450 ≤ i ∧ ¬V5ShortScaleRAM.IndexScratch i))=true := by decide
    obtain ⟨a,b,c,d⟩ := of_decide_eq_true (List.all_eq_true.mp spec j hj)
    exact steady j a b c d
  have aCost : a.index 82=RuntimeWorkspace.costs F D n :=
    prep.costBase.trans ((keepSaved _ (by decide) (by decide)).trans ((home.index _ (by change _ ∈ stableIndexList; decide)).trans launch.costs))
  have costBase : v.index 82=RuntimeWorkspace.costs F D n :=
    (out.2.2.2.2.2.2.2 82 (by decide)).trans aCost
  have nf : v.index 76=n := (loAt 76 (by decide) (by simp [TrialPreparation.frameSlots]) (by decide) rfl).trans
    ((home.index 76 (by change 76 ∈ stableIndexList; decide)).trans launch.agents)
  have inP : v.index 104=alloc.index 678 :=
    (loAt 104 (by decide) (by simp [TrialPreparation.frameSlots]) (by decide) rfl).trans
      ((home.index 104 (by change 104 ∈ stableIndexList; decide)).trans launch.decode)
  have aff : v.index 96=24*X+1 :=
    (loAt 96 (by decide) (by simp [TrialPreparation.frameSlots]) (by decide) rfl).trans
      ((home.index 96 (by change 96 ∈ stableIndexList; decide)).trans launch.affine)
  have wire : v.index 74=L.send+2*B+1+n :=
    (out.2.2.2.2.2.2.2 74 (by decide)).trans prep.replyBase
  obtain ⟨bias,precision⟩ := V5ShortScaleRAM.exact_precisions (D:=D) (j:=k)
    (p:=V5ShortScaleRAM.gridAt D k) J.hn
  have biasAt : v.index 102=V5TrialDriver.biasBits n C :=
    (out.2.2.2.2.2.2.2 102 (by decide)).trans (prep.bias.trans bias)
  have ws : Workspace L v n B := V5NativeShortPoint.transport_workspace prep.point.workspace
    (fun j free _ => out.2.2.2.2.2.2.2 j free)
  have scale0 : ScaledEntry v n (V5ShortScaleRAM.gridAt D k) E :=
    ⟨out.2.1,out.2.2.1,(out.2.2.2.2.2.2.2 80 (by decide)).trans prep.point.scale.2.2.1,
      out.2.2.2.1,out.2.2.2.2.1.trans bias,out.2.2.2.2.2.1.trans precision⟩
  have capAt : v.index 690 = captured F D n m := by
    rw [allAliases 690 (by decide),physical.capture,eqD]
  have beforeCap : RuntimeWorkspace.costs F D n+D ≤ captured F D n m := by unfold captured RuntimeWorkspace.scaled; omega
  have capGt : 1024≤v.index 690 := by rw [capAt]; unfold captured RuntimeWorkspace.scaled RuntimeWorkspace.costs; omega
  have capAfterFactors : F ≤ v.index 690 := by
    rw [capAt]
    unfold captured RuntimeWorkspace.scaled RuntimeWorkspace.costs
    omega
  have valRoom : val+n*m ≤ F := valEnd
  have rhoRoom : rho+n ≤F := rhoEnd
  have valLo : limitCap D n < val := valHigh
  have rhoLo : limitCap D n < rho := rhoHigh
  have cPointer : a.index 690=v.index 690 := (out.2.2.2.2.2.2.2 690 (by decide)).symm
  have capStay : v.index 690=old.index 690 := hiAt _ (by decide) (by decide)
  have rootStay : v.data (v.index 690)=old.data (old.index 690) := by
    rw [capStay]
    have h : 1024 ≤ old.index 690 := by rwa [← capStay]
    rw [out.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by rw [aCost,←capStay,capAt]; exact beforeCap)),prep.data _ (by omega) (by omega)]
    rfl
  have tracked : RecordedRivals.External v slot roots := by
    refine ⟨(hiAt 686 (by decide) (by decide)).trans recorded.1,?_⟩
    rw [hiAt 688 (by decide) (by decide),rootStay]
    exact recorded.2
  have msg (j : ℕ) (hj : j∈S) : v.data j=anchor.data j := by
    have above : limitCap D n < j := (RuntimeWorkspace.stability (m:=m) apart).1 j hj
    have low : 1024 < j := capHigh.trans_lt above
    have hd := (prep.point.hold j hj).2.2.2
    exact (out.2.2.2.2.2.2.1 j (by omega) (by omega) (by omega) (by omega) (by omega) hd).trans
      ((prep.point.scalarFrame j hj).trans (home.scalar j hj))
  have queryAt : v.index 706=captured F D n m+6 := by
    rw [allAliases 706 (by decide),physical.query,eqD]
  have anchorQuery : anchor.index 706=v.index 706 :=
    ((home.index _ (by change _ ∈ stableIndexList; decide)).symm).trans (hiAt 706 (by decide) (by decide)).symm
  have trueRoot : v.data (v.index 706)=q := by
    have inBand : v.index 706∈S := by
      rw [queryAt]
      exact Or.inr (Or.inr (Or.inr (by omega)))
    rw [msg _ inBand,← anchorQuery]
    exact input.query
  have coeff := GridQueryWidth.coefficient _ z
    (V5ReplayPairRAM.TrialReplay.center_height (StrictCall.factors d) (G f q) k dim positive) scale
  have leafBound (p : V5DecisionSystem.Primitive J) : -(C:ℚ)≤c p ∧ c p≤C :=
    abs_le.mp (coeff (strictIndex p)).2
  have leafHeight (p : V5DecisionSystem.Primitive J) : Height E (c p) := (coeff (strictIndex p)).1
  have fixed (h : List ℚ) {j : ℕ} (a : j≠686) (b : j≠688) :
      (reference v slot h).index j=v.index j := index_reference _ _ _ _ a b
  have moved (h : List ℚ) (j : ℕ) (lt : j<686) : (reference v slot h).index j=v.index j :=
    fixed h (by omega) (by omega)
  have go (h : List ℚ) : StrictWorkspace.Operands J d q c (reference v slot h) C Hg W := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,GridQueryWidth.prefix_width (e:=E) rfl (by dsimp [H,U]; omega) wide,
      input.gateWidth,input.valueHeight,input.rhoHeight,input.queryHeight,input.rootWidth,leafBound⟩
    · rw [fixed h (j:=706) (by decide) (by decide),data_reference _ _ _ _ (by rw [queryAt,capAt]; omega)]
      exact trueRoot
    · rw [data_reference _ _ _ _ (by omega)]
      exact out.2.1
    · intro i g
      have ht : i.val*m+g.val<n*m := V5GridGainsRAM.flatten_lt i.isLt g.isLt
      rw [moved h 556 (by decide),allAliases 556 (by decide),physical.valuations]
      change (reference v slot h).data (val+i.val*m+g.val) = J.v i g
      have lw : val+i.val*m+g.val<F := by omega
      have u : (val+i.val*m+g.val) ∈ S := .inl ⟨by omega,lw⟩
      rw [data_reference _ _ _ _ (ne_of_lt (lw.trans_le capAfterFactors)),msg _ u]
      exact input.values i g
    · intro i
      have li := i.isLt
      change i.val<n at li
      rw [moved h 558 (by decide),allAliases 558 (by decide),physical.ratios]
      change (reference v slot h).data (rho+i.val) = d.rho i
      have lw : rho+i.val<F := by omega
      have u : (rho+i.val) ∈ S := .inl ⟨by omega,lw⟩
      rw [data_reference _ _ _ _ (ne_of_lt (lw.trans_le capAfterFactors)),msg _ u]
      exact input.ratios i
    · rw [moved h 82 (by decide),costBase,data_reference _ _ _ _ (by rw [capAt]; omega)]
      simpa only [aCost,c,StrictPlan.costs,NativePrimitiveNames.strict_floor,Nat.add_zero] using
        out.1 (strictIndex (.floor : V5DecisionSystem.Primitive J))
    · rw [moved h 82 (by decide),costBase,data_reference _ _ _ _ (by rw [capAt]; omega)]
      simpa only [aCost,c,StrictPlan.costs,NativePrimitiveNames.strict_ceiling] using
        out.1 (strictIndex (.ceiling : V5DecisionSystem.Primitive J))
    · intro i j g
      have li := (strictIndex (.gain i j g)).isLt
      rw [NativePrimitiveNames.strict_gain] at li
      have limit := li
      change 2+V5GridGainsRAM.offset J (i,j,g) < D at limit
      have one : v.index 570=RuntimeWorkspace.costs F D n+2 := by
        rw [allAliases 570 (by decide),physical.gainShort,eqD]
        simp [RuntimeWorkspace.levelCount,F,n]
      have law : RuntimeWorkspace.costs F D n+2+(i.val*J.n+j.val)*J.m+g.val < v.index 690 := by
        change 2+((i.val*J.n+j.val)*J.m+g.val) < D at limit
        rw [capAt]
        omega
      rw [moved h 570 (by decide),one,data_reference _ _ _ _ (ne_of_lt law)]
      simpa only [aCost,c,StrictPlan.costs,NativePrimitiveNames.strict_gain,V5GridGainsRAM.offset,Nat.add_assoc] using
        out.1 (strictIndex (.gain i j g))
  have cells (h : List ℚ) : StrictCell.Setup J d q c L (reference v slot h) C Hg W ∧
      StrictTrialRows.Placement J L (reference v slot h) := by
    have aliases (j : ℕ) (hj : j∈StrictWorkspace.aliases) : (reference v slot h).index j=alloc.index j := by
      have spec : StrictWorkspace.aliases.all (fun i => decide (i≠686 ∧ i≠688))=true := by decide
      obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp spec j hj)
      exact (fixed h h1 h2).trans (allAliases j hj)
    have form := StrictWorkspace.setup J d q c C Hg W root val rho weight X B received alloc (reference v slot h) physical
      high valSmall rhoSmall valEnd rhoEnd bSmall aliases ((moved h 76 (by decide)).trans nf)
      ((moved h 104 (by decide)).trans inP) (by rw [moved h 82 (by decide),costBase,eqD])
      (by rw [moved h 74 (by decide),wire,eqD]; rfl) (go h)
    simpa only [L,F,n,m,eqD] using form
  have oldRef : reference v slot roots=v := by
    have got := tracked.2
    have count := tracked.1
    have found : v.index 688 = (if (V5StrictRecorder.rootAt roots slot).isSome then 1 else 0) := by
      cases h : V5StrictRecorder.rootAt roots slot with
      | none =>
        change v.index 688=0
        simpa only [h] using got
      | some r =>
        have eq : v.index 688=1 ∧ v.data (v.index 690)=r := by simpa only [h] using got
        exact eq.1
    have word := rootStay.trans capture
    unfold reference
    dsimp only
    rw [←count,←found,←word]
    cases v
    simp [Memory.putIndex,Memory.putData,Function.update_eq_self]
  have placement : StrictTrialRows.Placement J L v := oldRef ▸ (cells roots).2
  have atInput : v.index 104=rowInput F D n m X := by rw [inP,physical.rowInput,eqD]
  have inputRoom : v.index 74+n≤v.index 104 := by
    rw [wire,atInput]
    change send F D n m+2*B+1+n+n ≤ rowInput F D n m X
    unfold rowInput
    omega
  have decHigh : L.send ≤ v.index 72 := by
    have h1 := ws.workAfter
    have h2 := ws.decodeAfter
    omega
  have scaleRoom : v.index 72+n≤v.index 104 := ws.resultAfter.trans ((Nat.le_add_right (v.index 74) n).trans inputRoom)
  have cfg (h : List ℚ) : ShortRows.Setup L (reference v slot h) n B C E X U H W := by
    have loc := StrictReference.workspace ws slot h
    refine ⟨loc.codec,⟨ws.start,ws.scaleRoom,(data_reference _ _ _ _ (by omega)).trans out.2.1⟩,
      ⟨by unfold C V5ShortScaleRAM.scale; positivity,le_rfl⟩,le_rfl,
      ⟨sE.trans (by omega),by omega,nSmall,bSmall,hSmall,shortWidth⟩,
      by change 104 ∈ savedSlots; decide,by change 102 ∈ savedSlots; decide,by change 96 ∈ savedSlots; decide,
      (moved h 102 (by decide)).trans biasAt,(moved h 96 (by decide)).trans aff,?_,?_,?_,?_,?_⟩
    · rw [moved h 72 (by decide)]
      exact ⟨by have := ws.scaleRoom; omega,decHigh⟩
    · rwa [moved h 72 (by decide),moved h 104 (by decide)]
    · rw [moved h 74 (by decide),wire]; omega
    · rwa [moved h 74 (by decide),moved h 104 (by decide)]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl <;> (change _ ∉ savedSlots; decide)
  have ord (j : ℕ) (hj : slot=some j) : v.index 700=j :=
    (hiAt 700 (by decide) (by decide)).trans ((home.index 700 (by change 700 ∈ stableIndexList; decide)).trans (input.ordinal j hj))
  have mode : v.index 702=if slot.isSome then 1 else 0 :=
    (hiAt 702 (by decide) (by decide)).trans ((home.index 702 (by change 702 ∈ stableIndexList; decide)).trans input.mode)
  exact ⟨ws,scale0,cPointer,placement,tracked,rootStay.trans capture,ord,mode,
    by rw [aCost,cPointer,capAt]; exact beforeCap,rfl,
    fun h => (cells h).1,cfg,
    fun p => (leafHeight p).mono (show E≤H by dsimp [H,U]; omega),
    fun x _ _ h p => (h.add (leafHeight p)).mono (show U+E+1≤H by dsimp [H]; omega),wide⟩

end EF1FPO.StronglyPolynomial.StrictRowEntry
