import ArithmeticPrograms.CircuitCompiler.UniformAIG

/-! Actual FP witnesses for finite AIG cache lookup and insertion. The only
loops are bounded searches and fixed-width table production supplied by the
upstream machine-based closure library. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Complexity.Tactic.PolyTime UniformNatTable

attribute [polytime] UniformNatTable.width_unary UniformNatTable.count_unary
  UniformNatTable.slot_unary UniformNatTable.slot_computed_unary UniformNatTable.payload_mem_FP

@[polytime] theorem graph_mem_FP : graph ∈ FP := Cobham.fstBlock_mem_FP
@[polytime] theorem args_mem_FP : args ∈ FP := Cobham.sndBlock_mem_FP

@[polytime] theorem nodeCount_unary : UnaryFn nodeCount := by
  exact (slot_unary (UnaryFn.const 0)).comp graph_mem_FP

@[polytime] theorem queryKind_unary : UnaryFn queryKind :=
  (slot_unary (UnaryFn.const 0)).comp args_mem_FP

@[polytime] theorem queryFirst_unary : UnaryFn queryFirst :=
  (slot_unary (UnaryFn.const 1)).comp args_mem_FP

@[polytime] theorem querySecond_unary : UnaryFn querySecond :=
  (slot_unary (UnaryFn.const 2)).comp args_mem_FP

@[polytime] theorem rowKind_unary {i : List Bool → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => rowKind z (i z)) := by
  have hg := graph_mem_FP
  polytime [rowKind, graph]

@[polytime] theorem rowFirst_unary {i : List Bool → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => rowFirst z (i z)) := by
  polytime [rowFirst, graph]

@[polytime] theorem rowSecond_unary {i : List Bool → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => rowSecond z (i z)) := by
  polytime [rowSecond, graph]

@[polytime] theorem rowFlag_unary {i : List Bool → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => rowFlag z (i z)) := by
  polytime [rowFlag, graph]

@[polytime] theorem matches_polytime {i : List Bool → ℕ} (hi : UnaryFn i) :
    FPPred (fun z => Matches z (i z)) := by
  exact (((FPPred.eq (rowKind_unary hi) queryKind_unary).and
    (FPPred.eq (rowFirst_unary hi) queryFirst_unary)).and
      (FPPred.eq (rowSecond_unary hi) querySecond_unary)).of_iff (fun _ => and_assoc)

private theorem requestRow {i : List Bool → ℕ} (hi : UnaryFn i) (c : ℕ) :
    UnaryFn (fun u => slot (graph (pairFst u)) (c+4*i u)) :=
  slot_computed_unary (mem_FP_comp Cobham.fstBlock_mem_FP graph_mem_FP)
    ((UnaryFn.const c).add ((UnaryFn.const 4).mul hi))

private theorem requestMatches {i : List Bool → ℕ} (hi : UnaryFn i) :
    FPPred (fun u => Matches (pairFst u) (i u)) :=
  (FPPred.eq (requestRow hi 1) queryKind_unary.lift).and
    ((FPPred.eq (requestRow hi 2) queryFirst_unary.lift).and
      (FPPred.eq (requestRow hi 3) querySecond_unary.lift))

@[polytime] theorem hitIndex_unary : UnaryFn hitIndex := by
  have hm := requestMatches UnaryFn.index
  have hf := FPPred.eq (requestRow UnaryFn.index 4) (UnaryFn.const 1)
  exact (nodeCount_unary.find (hm.and hf)).of_eq (fun z => by
    simp only [hitIndex,rowFlag,pairFst_pair,pairSnd_pair,List.length_replicate]
    apply congrArg (fun f => (List.range (nodeCount z)).findIdx f)
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩)

@[polytime] theorem lookup_unary : UnaryFn lookup :=
  UnaryFn.ite (FPPred.lt hitIndex_unary nodeCount_unary)
    (hitIndex_unary.add (UnaryFn.const 1)) (UnaryFn.const 0)

@[polytime] theorem insertionField_unary : UnaryFn insertionField := by
  have i := (UnaryFn.index.sub (UnaryFn.const 1)).div (UnaryFn.const 4)
  have c := (UnaryFn.index.sub (UnaryFn.const 1)).mod (UnaryFn.const 4)
  have old := slot_computed_unary (mem_FP_comp Cobham.fstBlock_mem_FP graph_mem_FP) UnaryFn.index
  have appendRow := UnaryFn.ite (FPPred.eq c (UnaryFn.const 0)) queryKind_unary.lift
    (UnaryFn.ite (FPPred.eq c (UnaryFn.const 1)) queryFirst_unary.lift
      (UnaryFn.ite (FPPred.eq c (UnaryFn.const 2)) querySecond_unary.lift (UnaryFn.const 1)))
  have oldRow := UnaryFn.ite ((FPPred.eq c (UnaryFn.const 3)).and (requestMatches i)) (UnaryFn.const 0) old
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) (nodeCount_unary.lift.add (UnaryFn.const 1))
    (UnaryFn.ite (FPPred.eq i nodeCount_unary.lift) appendRow oldRow)

@[polytime] theorem insert_mem_FP : insert ∈ FP := by
  exact produce_mem_FP (width_unary.comp graph_mem_FP)
    ((UnaryFn.const 1).add ((UnaryFn.const 4).mul (nodeCount_unary.add (UnaryFn.const 1))))
    insertionField_unary

@[polytime] theorem cachedNode_mem_FP : cachedNode ∈ FP := by
  polytime [cachedNode]

@[polytime] theorem returnWire_mem_FP {r : List Bool → ℕ} (hr : UnaryFn r) :
    (fun z => returnWire z (r z)) ∈ FP := by
  exact mem_FP_pair hr.mem_FP graph_mem_FP

end FairDivision.Optimization.UniformAIG
