import SantaClaus.Applications.SubdivisionLabels
import SantaClaus.Gap.RankOps

/-! Emit a canonical unit-cost graph by enumerating the original arcs
and their private unit steps. -/
noncomputable section
namespace SantaClaus.LayerGraph
open Complexity QueryNetwork.Index
open scoped Classical

def output (g : LayerGraph) (fee : ℕ → ℕ) : Word :=
  pack [natBits (g.total fee), natBits g.root,
    FFE.fields (g.total fee) (fun i => [decide (g.unitTerminal i)]),
    FFE.fields (g.total fee) (fun i => FFE.fields (g.total fee)
      (fun j => [decide (g.unitEdge fee i j)]))]

variable {g : LayerGraph} {fee : ℕ → ℕ} {V : Type} [Finite V]
  {G : PricedDAG V} {e : V ≃ Fin g.vertices}

set_option maxHeartbeats 1400000 in
-- uses: labels_exist segment_size arcIndices endpoints FFE.fields_tab
theorem output_exact (he : ∀ x y, g.edge (e x) (e y) ↔ G.edge x y)
    (hc : ∀ a : G.Arc, G.cost a = (g.count+1) * fee (e a.val.2))
    (hr : (e G.root).val = g.root) (ht : ∀ v, g.terminal (e v) ↔ v ∈ G.terminal) :
    ∃ label : G.Vertex ≃ Fin (g.total fee), g.output fee = dstBits (G.unitInput label) := by
  obtain ⟨L,ho,hi⟩ := labels_exist he hc
  let I := G.unitInput L
  have arc (b : G.Arc) := (arcIndices he b.val).mp b.property
  have st (b : G.Arc) (k : Fin (G.cost b+1)) :
      g.tailLabel fee (g.pairIndex e b.val) k = (L (G.start b k)).val := by
    cases k using Fin.cases with
    | zero =>
      rw [PricedDAG.start,Fin.cases_zero,ho,tailLabel,Fin.val_zero,ite_eq_left rfl]
      exact (g.endpoints e b.val.1 b.val.2).1
    | succ i =>
      rw [PricedDAG.start,Fin.cases_succ,hi,tailLabel,Fin.val_succ,
        ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  have fn (b : G.Arc) (k : Fin (G.cost b+1)) :
      g.headLabel fee (g.pairIndex e b.val) k = (L (G.finish b k)).val := by
    cases k using Fin.lastCases with
    | last =>
      rw [PricedDAG.finish,Fin.lastCases_last,ho,headLabel,Fin.val_last,
        ite_eq_left (segment_size he hc b)]
      exact (g.endpoints e b.val.1 b.val.2).2
    | cast i =>
      rw [PricedDAG.finish,Fin.lastCases_castSucc,hi,headLabel,Fin.val_castSucc,
        ite_eq_right (ne_of_lt (i.isLt.trans_eq (segment_size he hc b)))]
  have term (i : Fin (g.total fee)) :
      g.unitTerminal i ↔ i ∈ I.terminals := by
    change _ ↔ i ∈ G.terminals L
    rw [PricedDAG.terminals,Finset.mem_image]
    simp only [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hl,htm⟩
      obtain ⟨v,hv⟩ := e.surjective ⟨i,hl⟩
      refine ⟨v,(ht v).mp ?_,Fin.ext ?_⟩
      · rw [hv]
        exact htm
      · rw [ho,hv]
    · rintro ⟨v,hv,rfl⟩
      rw [unitTerminal,ho]
      exact ⟨(e v).isLt,(ht v).mpr hv⟩
  have edge (i j : Fin (g.total fee)) :
      g.unitEdge fee i j ↔ (i,j) ∈ I.arcs := by
    change _ ↔ (i,j) ∈ G.lift L G.arcs
    simp only [PricedDAG.lift,Finset.mem_biUnion,PricedDAG.arcs,Set.Finite.mem_toFinset,
      Set.mem_univ,true_and,Finset.mem_image,Finset.mem_univ,PricedDAG.step,
      Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨u,hu,hp,k,hk,si,sj⟩
      obtain ⟨z,hz⟩ := (g.pairIndex e).surjective ⟨u,hu⟩
      let b : G.Arc := ⟨z,(arcIndices he z).mpr (by rw [hz]; exact hp)⟩
      have eq : (g.pairIndex e b.val).val = u := congrArg Fin.val hz
      let r : Fin (G.cost b+1) := ⟨k,by rw [segment_size he hc b,eq]; exact hk⟩
      refine ⟨b,r,?_,?_⟩
      · rw [← st,eq]
        exact si
      · rw [← fn,eq]
        exact sj
    · rintro ⟨b,k,si,sj⟩
      refine ⟨_,(g.pairIndex e b.val).isLt,arc b,k.val,?_,(st b k).trans si,(fn b k).trans sj⟩
      rw [← segment_size he hc b]
      exact k.isLt
  refine ⟨L,?_⟩
  have root : I.root.val = g.root := (ho G.root).trans hr
  change _ = dstBits I
  rw [output,dstBits,root,FFE.fields_tab,FFE.fields_tab]
  congr 1
  have hx : (tab fun i : Fin (g.total fee) => [decide (g.unitTerminal i)]) =
      (tab fun i : Fin I.M => [decide (i ∈ I.terminals)]) := by
    apply congrArg (@tab (g.total fee))
    funext i
    simp only [term]
  rw [hx]
  congr 4
  unfold arcBits
  apply congrArg (@tab (g.total fee))
  funext i
  rw [FFE.fields_tab]
  apply congrArg (@tab (g.total fee))
  funext j
  simp only [edge]

variable {a : Word → LayerGraph} {f : Word → ℕ → ℕ}

def FeeFP (q : Word → ℕ → ℕ) : Prop :=
  ∀ {z : Word → Word} {i : Word → ℕ}, z ∈ FP → UnaryFn i →
    UnaryFn (fun w => q (z w) (i w))

-- uses: Index.sum_fp
theorem count_fp (h : Computable a) : UnaryFn (fun w => (a w).count) := by
  have n := h.vertices
  have b := h.edge Cobham.fstBlock_mem_FP (UnaryFn.index.div n.lift) (UnaryFn.index.mod n.lift)
  exact sum_fp (a := fun z i => if (a z).present i then 1 else 0) (n.mul n)
    (UnaryFn.ite b (UnaryFn.const 1) (UnaryFn.const 0))

-- uses: Index.sum_fp count_fp
theorem unary_labels (h : Computable a) (hf : FeeFP f) :
    UnaryFn (fun w => (a w).total (f w)) ∧
    FeeFP (fun w => (a w).block (f w)) ∧ FeeFP (fun w => (a w).prior (f w)) := by
  have blocks : FeeFP (fun w => (a w).block (f w)) := by
    intro z i hz hi
    have n := h.vertices.comp hz
    have dst := hi.mod n
    have b := h.edge hz (hi.div n) dst
    exact UnaryFn.ite b ((((count_fp h).comp hz).add (UnaryFn.const 1)).mul (hf hz dst))
      (UnaryFn.const 0)
  have sums : FeeFP (fun w => (a w).prior (f w)) := by
    intro z i hz hi
    exact sum_fp (a := fun w => (a (z w)).block (f (z w))) hi
      (blocks (mem_FP_comp Cobham.fstBlock_mem_FP hz) UnaryFn.index)
  refine ⟨?_,blocks,sums⟩
  apply (h.vertices.add (sums id_mem_FP (h.vertices.mul h.vertices))).of_eq
  intro w
  rw [total, Fin.sum_univ_eq_sum_range]
  rfl

set_option maxHeartbeats 1200000 in
-- uses: unary_labels FFE.fields_fp
theorem output_fp (h : Computable a) (hf : FeeFP f) :
    (fun w => (a w).output (f w)) ∈ FP := by
  obtain ⟨N,bl,pr⟩ := unary_labels h hf
  have fst := Cobham.fstBlock_mem_FP
  have one := UnaryFn.const 1
  have edge {z : Word → Word} {i j : Word → ℕ} (hz : z ∈ FP)
      (hi : UnaryFn i) (hj : UnaryFn j) :
      FPPred (fun w => (a (z w)).unitEdge (f (z w)) (i w) (j w)) := by
    have q := mem_FP_comp fst hz
    have n := h.vertices.comp hz
    have b := bl q UnaryFn.index
    have start := n.lift.add (pr q UnaryFn.index)
    have src := UnaryFn.index.div n.lift
    have dst := UnaryFn.index.mod n.lift
    have tail := UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) src.lift
      (start.lift.add (UnaryFn.index.sub one))
    have head := UnaryFn.ite (FPPred.eq UnaryFn.index b.lift) dst.lift
      (start.lift.add UnaryFn.index)
    have step := FPPred.exists_lt (b.add one)
      ((FPPred.eq tail hi.lift.lift).and (FPPred.eq head hj.lift.lift))
    have hit := FPPred.exists_lt (n.mul n) ((h.edge q src dst).and step)
    apply hit.of_iff
    intro w
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,
      unitEdge,present,pairs,tailLabel,headLabel,internal,LayerGraph.src,LayerGraph.dst,Nat.add_assoc]
  have t : FPPred (fun z => (a (pairFst z)).unitTerminal (pairSnd z).length) :=
    (FPPred.lt UnaryFn.index h.vertices.lift).and (h.terminal fst UnaryFn.index)
  have ts : (fun w => FFE.fields ((a w).total (f w))
      (fun i => [decide ((a w).unitTerminal i)])) ∈ FP := by
    apply FFE.fields_fp N
    exact t.flag_mem_FP
  have arcs : (fun w => FFE.fields ((a w).total (f w)) (fun i =>
      FFE.fields ((a w).total (f w)) (fun j => [decide ((a w).unitEdge (f w) i j)]))) ∈ FP := by
    apply FFE.fields_fp N
    apply FFE.fields_fp N.lift
    exact (edge (mem_FP_comp fst fst) UnaryFn.index.lift UnaryFn.index).flag_mem_FP
  have out := Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP N))
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP h.root))
      (Cobham.appendFn_mem_FP (frame_fp ts) (frame_fp arcs)))
  simpa only [output,natBits,pack,List.flatMap_cons,List.flatMap_nil,List.append_nil] using out

end SantaClaus.LayerGraph
