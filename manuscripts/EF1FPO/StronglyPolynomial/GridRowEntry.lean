import EF1FPO.StronglyPolynomial.GridQueryWidth
import EF1FPO.StronglyPolynomial.SolverResidence
import EF1FPO.StronglyPolynomial.TrialReplayBounds

/-! The exact scaled memory and stable raw operands instantiate both existing
row-callback proof interfaces, with the original primitive order. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridRowEntry
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (Mem)
open V5NativeShortQuery (budget centre Rows capM)
open V5TightPathsRAM.Reader (roster)
open RuntimeWorkspace
open NativePrimitiveNames (gridCount gridFactors)

local instance (j : ℕ) : Decidable (V5ShortScaleRAM.IndexScratch j) := by
  unfold V5ShortScaleRAM.IndexScratch
  infer_instance

structure Input (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (val F V : ℕ) (anchor : Mem) : Prop where
  valuations : ∀ i : J.Agent, ∀ g : J.Good, anchor.data (val+i.val*J.m+g.val)=J.v i g
  levels : ∀ i : J.Agent, ∀ a : V5Grid.Index J.n,
    anchor.data (F+2+i.val*V5GridLevelsRAM.span J.n+a.val)=V5Grid.level J.n (b i) phi a
  valuationWidth : ∀ i : J.Agent, ∀ g : J.Good, 0 ≤ J.v i g ∧ ratBits (J.v i g) ≤ V
  levelWidth : ∀ i : J.Agent, ∀ a : V5Grid.Index J.n,
    0 ≤ V5Grid.level J.n (b i) phi a ∧ ratBits (V5Grid.level J.n (b i) phi a) ≤ V

theorem rows (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (root val rho weight X N A d V W : ℕ) (s allocated loaded anchor : Mem)
    (physical : Placement true J.n J.m root val rho weight X s allocated)
    (launch : SolverLaunch.Ready (factorBase root J.n) (gridCount J) J.n J.m X allocated loaded anchor)
    (valHigh : limitCap (gridCount J) J.n < val)
    (valEnd : val+J.n*J.m ≤ factorBase root J.n)
    (apart : limitCap (gridCount J) J.n < factorBase root J.n)
    (input : Input J b phi val (factorBase root J.n) V anchor)
    (positive : ∀ e, 0 < gridFactors J b phi e)
    (bounds : TrialBudget.Bound (gridCount J) J.n N A d) (space : 4*N+3 ≤ X)
    (shortWidth : V5ShortTrialEnvelope.budget X ≤ W) (rawWidth : V5CutoffRAM.width V J.m (J.n+1) ≤ W)
    (rowWidth : 3+2*X ≤ W) :
    Rows (gridFactors J b phi) (GridTrialPacket.gridSystem J b phi) (roster J.n (gridCount J))
      (callback (factorBase root J.n) (gridCount J) J.n J.m X) A d W
      (ShortRows.clock J.n X (GridCell.clock J)) (stableScalars (factorBase root J.n) (gridCount J) J.n J.m)
      (SolverResidence.PointReady (gridFactors J b phi) (GridTrialPacket.gridSystem J b phi)
        (roster J.n (gridCount J)) (factorBase root J.n) J.m X A d W anchor) GridTrialRows.fragment := by
  let n := J.n
  let m := J.m
  let D := gridCount J
  let F := factorBase root n
  let L := callback F D n m X
  let G := GridTrialPacket.gridSystem J b phi
  let r := gridFactors J b phi
  let R := roster n D
  let S := stableScalars F D n m
  have dimEq : dimension true n m=D := GridTrialPacket.dimension J
  have Dtwo : 2 ≤ D := by rw [←dimEq]; unfold dimension; omega
  have highCap : 1024 ≤ limitCap D n := by
    unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base V5NativeSearchSetup.layout
      V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  change limitCap D n < F at apart
  change limitCap D n < val at valHigh
  change val+n*m ≤ F at valEnd
  have wideF : 1024 ≤ F := by omega
  have goodVal : 64 ≤ val := by omega
  have K : levelCount true n=V5GridLevelsRAM.span n := by
    unfold levelCount V5GridLevelsRAM.span V5Grid.radius V5Grid.exponent
    simp
    ring
  intro k hk s₀ a pt witness
  dsimp only
  intro v z out qz
  obtain ⟨l,hl,old,hGeo,home,prep⟩ := witness
  have same : l=k := prep.point.controls.1.symm.trans pt.controls.1
  subst l
  let pow := V5ShortScaleRAM.gridAt D k
  let B := budget A d n D k
  let E := V5ShortScaleRAM.capExp D k pow
  let C := V5ShortScaleRAM.scale D k pow
  let U := E+2*B
  let H := U+E+3
  obtain ⟨_,_,_,sE,_,_,sB⟩ := bounds.round k hk
  have goodB : B≤X := by change B ≤ N at sB; omega
  have roomH : H≤X := by dsimp [H,U]; change E≤N at sE; change B≤N at sB; omega
  have rowN : n≤X := by have := bounds.agents; omega
  have finish (i : ℕ) (hi : i ∈ stableIndexList) : old.index i=anchor.index i := home.index i hi
  have readLo (i : ℕ) (lo : i<350) (hf : i ∉ TrialPreparation.frameSlots)
      (ix : ¬ V5ShortScaleRAM.IndexScratch i)
      (source : (ShortPacking.preparedHeaders (V5NativeShortQuery.saved old)).index i=old.index i) :
      v.index i=old.index i :=
    (out.2.2.2.2.2.2.2 i ix).trans ((prep.stable i lo hf).trans source)
  have phys (i : ℕ) (hi : i ∈ GridWorkspace.rowAliases) : v.index i=allocated.index i := by
    have checked : GridWorkspace.rowAliases.all (fun j => decide
        (450 ≤ j ∧ j ∈ stableIndexList ∧ j ∈ SolverLaunch.highPorts ∧ ¬ V5ShortScaleRAM.IndexScratch j))=true := by decide
    obtain ⟨lo,stable,port,free⟩ := of_decide_eq_true (List.all_eq_true.mp checked i hi)
    have frame : (V5NativeShortQuery.saved old).index i=old.index i := by
      simp [V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,
        show i≠110 by omega,show i≠112 by omega]
    exact (out.2.2.2.2.2.2.2 i free).trans ((prep.high i lo).trans
      (frame.trans ((finish i stable).trans (launch.ports i port))))
  have nf : v.index 76=n := (readLo 76 (by decide) (by simp [TrialPreparation.frameSlots])
    (by simp [V5ShortScaleRAM.IndexScratch]) rfl).trans ((finish 76 (by decide)).trans launch.agents)
  have inputAt : v.index 104=allocated.index 678 :=
    (readLo 104 (by decide) (by simp [TrialPreparation.frameSlots])
      (by simp [V5ShortScaleRAM.IndexScratch]) rfl).trans ((finish 104 (by decide)).trans launch.decode)
  have floor : v.index 96=24*X+1 :=
    (readLo 96 (by decide) (by simp [TrialPreparation.frameSlots])
      (by simp [V5ShortScaleRAM.IndexScratch]) rfl).trans ((finish 96 (by decide)).trans launch.affine)
  have atCost : a.index 82=costs F D n := prep.costBase.trans ((finish 82 (by decide)).trans launch.costs)
  have decode : v.index 72=a.index 72 := out.2.2.2.2.2.2.2 72 (by simp [V5ShortScaleRAM.IndexScratch])
  have reply : v.index 74=a.index 74 := out.2.2.2.2.2.2.2 74 (by simp [V5ShortScaleRAM.IndexScratch])
  have budgetAt : v.index 78=a.index 78 := out.2.2.2.2.2.2.2 78 (by simp [V5ShortScaleRAM.IndexScratch])
  have wire : v.index 74=send F D n m+2*B+1+n := reply.trans prep.replyBase
  have lowBias : v.index 102=V5TrialDriver.biasBits n C :=
    (out.2.2.2.2.2.2.2 102 (by simp [V5ShortScaleRAM.IndexScratch])).trans
      (prep.bias.trans (V5ShortScaleRAM.exact_precisions J.hn).1)
  have rawData (i : ℕ) (hi : i ∈ S) : v.data i=anchor.data i := by
    have highWord : limitCap D n < i := (RuntimeWorkspace.stability (m:=m) apart).1 i hi
    exact (out.2.2.2.2.2.2.1 i (by omega) (by omega) (by omega) (by omega) (by omega)
      (prep.point.hold i hi).2.2.2).trans ((prep.point.scalarFrame i hi).trans (home.scalar i hi))
  have widthz := GridQueryWidth.coefficient (centre r G R k) z
    (V5ReplayPairRAM.TrialReplay.center_height r G k Dtwo positive) qz
  let c := GridTrialPacket.coefficients J z
  have scaleBound (p : V5Grid.Solver.Primitive J) : -(C : ℚ) ≤ c p ∧ c p ≤ C :=
    abs_le.mp (widthz (NativePrimitiveNames.gridIndex p)).2
  have scaleHt (p : V5Grid.Solver.Primitive J) : V5RamSize.Height E (c p) :=
    (widthz (NativePrimitiveNames.gridIndex p)).1
  have allWords : GridWorkspace.Operands J b phi c v C U H V W := by
    refine ⟨out.2.1,?_,?_,?_,?_,input.levelWidth,input.valuationWidth,rawWidth,?_,?_,?_,?_⟩
    · intro i g
      have hi : i.val*m+g.val<n*m := V5GridGainsRAM.flatten_lt i.isLt g.isLt
      have hS : val+i.val*m+g.val ∈ S := .inl ⟨by omega,by omega⟩
      rw [phys 556 (by decide),physical.valuations,rawData _ hS]
      exact input.valuations i g
    · intro i j
      have off : i.val * V5GridLevelsRAM.span n+j.val < n*V5GridLevelsRAM.span n :=
        V5GridGainsRAM.flatten_lt i.isLt j.isLt
      have tower : 2+n*V5GridLevelsRAM.span n ≤ D := by
        rw [← dimEq,dimension,K]
        omega
      have hS : F+2+i.val*V5GridLevelsRAM.span n+j.val ∈ S :=
        .inr (.inl ⟨by omega,by omega⟩)
      rw [phys 572 (by decide),physical.levTrue,phys 576 (by decide),physical.count,K,rawData _ hS]
      exact input.levels i j
    · intro i j
      rw [phys 574 (by decide),physical.levShort,phys 576 (by decide),physical.count,K]
      have hv := out.1 (NativePrimitiveNames.gridIndex (.inl (i,j)))
      rw [atCost,NativePrimitiveNames.grid_level] at hv
      simpa only [c,GridTrialPacket.coefficients,GridTrialPacket.dimension J,F,D,n,V5Grid.Solver.Primitive.level,Nat.add_assoc] using hv
    · intro i j g
      rw [phys 570 (by decide),physical.gainShort,K]
      have hv := out.1 (NativePrimitiveNames.gridIndex (.inr (i,j,g)))
      rw [atCost,NativePrimitiveNames.grid_gain] at hv
      simpa only [c,GridTrialPacket.coefficients,GridTrialPacket.dimension J,F,D,n,NativePrimitiveNames.levelCount,
        V5GridGainsRAM.offset,V5Grid.Solver.Primitive.gain,Nat.add_assoc] using hv
    · intro p
      exact ⟨(scaleBound p).1,(scaleBound p).2,(scaleHt p).mono (by dsimp [H]; omega)⟩
    · intro y _ _ yh p
      exact (yh.add (scaleHt p)).mono (by dsimp [H]; omega)
    · omega
    · exact GridQueryWidth.prefix_width (e:=E) (C:=C) (H:=H) rfl (by dsimp [H,U]; omega) (by omega)
  have cell : GridCell.Setup J b phi c L v C U H V W := by
    have relative : v.index 74=send F (dimension true n m) n m+2*B+1+n := by simpa only [dimEq] using wire
    have setup := GridWorkspace.row_setup J b phi c C U H V W root val rho weight X B s allocated v
      physical wideF goodVal valEnd goodB phys nf inputAt relative allWords
    simpa only [L,F,n,m,GridTrialPacket.dimension J] using setup
  have spaceInput : v.index 104=rowInput F D n m X := inputAt.trans (physical.rowInput.trans (by rw [dimEq]))
  have wr := prep.point.workspace
  have cap64 : 64 < L.send := wr.scaleRoom
  have decHigh : L.send ≤ v.index 72 := by
    rw [decode]
    have wAfter : L.send+B ≤ a.index 70 := wr.workAfter
    have dAfter : a.index 70+B+1 ≤ a.index 72 := wr.decodeAfter
    omega
  have pair : v.index 72+n ≤ v.index 74 := by rw [decode,reply]; exact wr.resultAfter
  have scaledRoom : v.index 74+n ≤ v.index 104 := by
    rw [wire,spaceInput]
    unfold rowInput
    omega
  have cfg : ShortRows.Setup L v n B C E X U H W := by
    refine ⟨⟨wr.codec.dataLo,wr.codec.decodeSaved,wr.codec.replySaved,wr.codec.countSaved,wr.codec.boundSaved,
      ?_,?_,nf,budgetAt.trans wr.codec.bound⟩,⟨wr.start,cap64,out.2.1⟩,⟨by unfold C V5ShortScaleRAM.scale; positivity,le_rfl⟩,
      le_rfl,⟨by change E≤N at sE; omega,by omega,rowN,goodB,roomH,shortWidth⟩,
      by change 104 ∈ savedSlots; decide,by change 102 ∈ savedSlots; decide,by change 96 ∈ savedSlots; decide,
      lowBias,floor,⟨by omega,decHigh⟩,by omega,?_,scaledRoom,?_⟩
    · rw [reply]
      exact wr.codec.replyLo
    · rw [reply]
      exact wr.codec.replyRoom
    · change send F D n m ≤ _
      rw [wire]; omega
    · intro i hi
      change i ∉ savedSlots
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
  exact GridTrialPacket.run J b phi z L v B C E X U H V W _ cfg cell le_rfl

end EF1FPO.StronglyPolynomial.GridRowEntry
