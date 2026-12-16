import Algorithms.SC.LayerReach
import SantaClaus.Gap.RowFP
import SantaClaus.Gap.SteinerCosts

/-! View the numbered rows as the layered graph with one integer price
numerator per destination. The own good column plays no part in this graph. -/
noncomputable section
namespace SantaClaus.QueryNetwork.RowData
open Complexity

variable (R : RowData)

def graph : LayerGraph where
  vertices := R.goods
  root := R.zeroH
  steps := 4*R.stages + 1
  edge i j := (i < R.ordinary ∧ ∃ k < R.base, R.slotEntry i (k+1) = j+1) ∨
    (R.ordinary ≤ i ∧ i < R.ordinary+R.gates ∧
      ∃ k < R.rowCount (i-R.ordinary)-1, R.rowEntry (i-R.ordinary) (k+1) = j+1)
  terminal i := R.ordinary + R.gates ≤ i

def fee (i : ℕ) :=
  if i < R.ordinary then
    if i < R.stages*R.hist then 0
    else
      let x := i - R.stages*R.hist
      if x < R.offset R.stages then
        min (R.base^(2*R.stages-(2*R.locate x+1))) (R.digits*R.digits)
      else if (x-R.offset R.stages)/(R.hist*R.digits) = 0 then 1 else 0
  else 0

variable {r : Word → RowData}

-- uses: Computable.dimensions_fp Computable.slot_fp Computable.row_fp
theorem Computable.graph_fp (c : Computable r) :
    LayerGraph.Computable (fun w => (r w).graph) := by
  have one := UnaryFn.const 1
  refine ⟨(c.dimensions_fp id_mem_FP).2.2.2, c.zeroH,
    ((UnaryFn.const 4).mul c.stages).add one, ?_, ?_⟩
  · intro z i j hz hi hj
    have hw := mem_FP_comp Cobham.fstBlock_mem_FP hz
    obtain ⟨o,_,g,_⟩ := c.dimensions_fp hz
    have k := UnaryFn.index.add one
    have hs := FPPred.exists_lt (c.base.comp hz)
      (FPPred.eq (c.slot_fp hw hi.lift k) (hj.lift.add one))
    have len := (c.row_fp hz (hi.sub o) one).1
    have candidate := (c.row_fp hw (hi.sub o).lift k).2
    have ha := FPPred.exists_lt (len.sub one) (FPPred.eq candidate (hj.lift.add one))
    apply (((FPPred.lt hi o).and hs).or ((FPPred.le o hi).and
      ((FPPred.lt hi (o.add g)).and ha))).of_iff
    intro w
    simp only [graph, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  · intro z i hz hi
    obtain ⟨o,_,g,_⟩ := c.dimensions_fp hz
    exact FPPred.le (o.add g) hi

-- uses: Computable.dimensions_fp Computable.locate_fp Computable.offset_fp
theorem Computable.fee_fp (c : Computable r) {z : Word → Word} {i : Word → ℕ}
    (hz : z ∈ FP) (hi : UnaryFn i) :
    UnaryFn (fun w => (r (z w)).fee (i w)) := by
  have s := c.stages.comp hz
  have h := c.hist.comp hz
  have b := c.base.comp hz
  have d := c.digits.comp hz
  have o := (c.dimensions_fp hz).1
  have threshold := s.mul h
  have x := hi.sub threshold
  have endBlock := c.offset_fp hz s
  have zero := UnaryFn.const 0
  have one := UnaryFn.const 1
  have twice := UnaryFn.const 2
  have exp := (twice.mul s).sub ((twice.mul (c.locate_fp hz x)).add one)
  have price := b.powMin exp (d.mul d)
  have start := FPPred.eq ((x.sub endBlock).div (h.mul d)) zero
  exact UnaryFn.ite (FPPred.lt hi o) (UnaryFn.ite (FPPred.lt hi threshold) zero
    (UnaryFn.ite (FPPred.lt x endBlock) price (UnaryFn.ite start one zero))) zero

variable {R : RowData} {p : CodePair} {J s L : ℕ} {G : QueryNetwork p J s L}
  {e : CodeField ≃ Fin 16384} {u : CodeFieldˣ ≃ Fin 16383} [NeZero J]

def Fits.labels (h : Fits R G e u) : G.Vertex ≃ Fin R.graph.vertices :=
  (G.vertexNumbers e u).trans (finCongr (size_exact h).2.2.symm)

theorem graph_root (h : Fits R G e u) : (h.labels G.root).val = R.graph.root := by
  change (G.historyNumbers e u 0).val + G.hsize*0 = R.zeroH
  rw [Nat.mul_zero, Nat.add_zero, h.h0]

omit [NeZero J] in
-- uses: size_exact
theorem graph_terminal (h : Fits R G e u) (v : G.Vertex) :
    R.graph.terminal (h.labels v) ↔ v ∈ Set.range G.leaf := by
  change R.ordinary + R.gates ≤ (G.vertexNumbers e u v).val ↔ _
  obtain ⟨ho,hg,_⟩ := size_exact h
  rw [ho,hg]
  rcases v with o | g | z
  · change G.osize + G.gsize ≤ (G.stationNumbers e u o).val ↔ _
    have hi := (G.stationNumbers e u o).isLt
    simp [show ¬ G.osize + G.gsize ≤ (G.stationNumbers e u o).val by omega,
      Set.mem_range, leaf]
  · change G.osize + G.gsize ≤ G.osize + (G.gateNumbers e u g).val ↔ _
    have hi := (G.gateNumbers e u g).isLt
    simp [show ¬ G.osize + G.gsize ≤ G.osize + (G.gateNumbers e u g).val by omega,
      Set.mem_range, leaf]
  · let d := G.digitNumbers e u
    change G.osize + G.gsize ≤ G.osize + (G.gsize + (Index.pair d (Index.pair d d) z).val) ↔ _
    exact iff_of_true (by omega) (Set.mem_range_self z)

set_option maxHeartbeats 1500000 in
-- uses: size_exact outgoing_exact gate_exact targetAt_exact
theorem graph_edge (h : Fits R G e u) (v w : G.Vertex) :
    R.graph.edge (h.labels v) (h.labels w) ↔ G.edge v w := by
  let num := G.vertexNumbers e u
  have hslot (o : G.Station) :
      (∃ k < R.base, R.slotEntry (G.stationNumbers e u o) (k+1) = (num w).val+1) ↔
      G.edge (.inl o) w := by
    rw [h.d]
    have hx (z : G.Token) :
        R.slotEntry (G.stationNumbers e u o) ((G.tokenNumbers e u z).val+1) =
          (num w).val+1 ↔ w = G.outgoing o z := by
      rw [slotEntry, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
        outgoing_exact h]
      change (num _).val+1 = (num w).val+1 ↔ _
      rw [Nat.add_right_cancel_iff, ← Fin.ext_iff, num.injective.eq_iff, eq_comm]
    constructor
    · rintro ⟨k,hk,eq⟩
      obtain ⟨z,hz⟩ := (G.tokenNumbers e u).surjective ⟨k,hk⟩
      exact ⟨z, (hx z).mp (by rw [hz]; exact eq)⟩
    · rintro ⟨z,hz⟩
      exact ⟨_, (G.tokenNumbers e u z).isLt, (hx z).mpr hz⟩
  have hgate (g : G.Gate) :
      (∃ k < R.rowCount (G.gateNumbers e u g)-1,
        R.rowEntry (G.gateNumbers e u g) (k+1) = (num w).val+1) ↔
      G.edge (.inr (.inl g)) w := by
    obtain ⟨count,entry⟩ := gate_exact h g
    rw [count, Nat.add_sub_cancel]
    change _ ↔ G.alternative g w
    rw [G.targetAt_exact (G.claimNumbers e)]
    have hx (k : Fin (G.targetCount g)) :
        R.rowEntry (G.gateNumbers e u g) (k.val+1) = (num w).val+1 ↔
          G.targetAt (G.claimNumbers e) g k = some w := by
      rw [rowEntry, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,entry k]
      cases G.targetAt (G.claimNumbers e) g k with
      | none => simp [mark,IncidenceList.label]
      | some y =>
        simp only [mark, Option.map_some, IncidenceList.label, List.length_replicate,
          Nat.add_right_cancel_iff, Option.some.injEq]
        exact (Fin.ext_iff.symm.trans num.injective.eq_iff)
    constructor
    · rintro ⟨k,hk,eq⟩
      exact ⟨⟨k,hk⟩, (hx _).mp eq⟩
    · rintro ⟨k,hk⟩
      exact ⟨_, k.isLt, (hx _).mpr hk⟩
  obtain ⟨ho,hg,_⟩ := size_exact h
  change R.graph.edge (num v) (num w) ↔ _
  rcases v with o | g | z
  · have hi : (num (.inl o)).val = (G.stationNumbers e u o).val := rfl
    have ht := (G.stationNumbers e u o).isLt
    simp only [graph,hi,ho,ht,not_le.mpr ht,true_and,false_and,or_false]
    exact hslot o
  · have hi : (num (.inr (.inl g))).val = G.osize + (G.gateNumbers e u g).val := rfl
    have ht := (G.gateNumbers e u g).isLt
    simp only [graph,hi,ho,hg,Nat.add_sub_cancel_left,not_lt.mpr (Nat.le_add_right _ _),
      Nat.le_add_right,Nat.add_lt_add_iff_left,ht,true_and,false_and,false_or]
    exact hgate g
  · let d := G.digitNumbers e u
    have hi : (num (.inr (.inr z))).val =
        G.osize + (G.gsize + (Index.pair d (Index.pair d d) z).val) := rfl
    have hl : G.osize+G.gsize ≤ (num (.inr (.inr z))).val := by omega
    have hl' : G.osize ≤ (num (.inr (.inr z))).val := by omega
    simp only [graph,ho,hg,not_lt.mpr hl,not_lt.mpr hl',false_and,and_false,or_self]
    exact Iff.rfl

omit [NeZero J] in
set_option maxHeartbeats 1600000 in
-- uses: size_exact pair_div offset_exact locate_exact block_rank
theorem fee_exact (h : Fits R G e u) (hd : 1 < G.D) (v : G.Vertex) :
    R.fee (h.labels v) = G.weight v := by
  let H := G.historyNumbers e u
  let T := G.digitNumbers e u
  let B := G.tokenNumbers e u
  let idJ := Equiv.refl (Fin J)
  let num := G.vertexNumbers e u
  have ho := (size_exact h).1
  change R.fee (num v) = G.weight v
  rcases v with o | g | z
  · change R.fee (G.stationNumbers e u o) = _
    rw [fee,ho,ite_eq_left (G.stationNumbers e u o).isLt]
    rcases o with ⟨i,x⟩ | ⟨i,x,a,k⟩ | ⟨i,x,t⟩
    · have hi : (G.stationNumbers e u (.inl (i,x))).val =
          (Index.pair idJ H (i,x)).val := rfl
      rw [hi,h.j,h.h,ite_eq_left (Index.pair idJ H (i,x)).isLt]
      rfl
    · let labels := fun j : Fin J => Index.pair H (Index.pair B (Equiv.refl (Fin (G.count j))))
      let q := (labels i (x,a,k)).val
      have he : (Index.blocks labels ⟨i,x,a,k⟩).val = R.offset i + q := by
        rw [offset_exact h i i.isLt.le]
        exact Index.block_rank labels i (x,a,k)
      have hi : (G.stationNumbers e u (.inr (.inl ⟨i,x,a,k⟩))).val =
          J*G.hsize + (R.offset i + q) := congrArg (J*G.hsize + ·) he
      have hq : R.offset i + q < R.offset J := by
        rw [← he,offset_exact h J le_rfl]
        exact (Index.blocks labels ⟨i,x,a,k⟩).isLt
      rw [hi,h.j,h.h,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))]
      dsimp only
      rw [Nat.add_sub_cancel_left,ite_eq_left hq,locate_exact h i q (labels i (x,a,k)).isLt,
        h.d,h.t,min_eq_left]
      · rfl
      · unfold dsize
        rw [← pow_add]
        exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hd) (by omega)
    · let q := Index.pair idJ (Index.pair H T)
      have hi : (G.stationNumbers e u (.inr (.inr (i,x,t)))).val =
          J*G.hsize + (R.offset J + (q (i,x,t)).val) := by
        rw [offset_exact h J le_rfl]
        rfl
      rw [hi,h.j,h.h,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))]
      dsimp only
      rw [Nat.add_sub_cancel_left, ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left,h.t,pair_div idJ (Index.pair H T) i (x,t)]
      rfl
  · have hi : G.osize ≤ (num (.inr (.inl g))).val := Nat.le_add_right _ (G.gateNumbers e u g).val
    rw [fee,ho,ite_eq_right (not_lt.mpr hi)]
    rfl
  · have hi : G.osize ≤ (num (.inr (.inr z))).val :=
      Nat.le_add_right _ (G.gsize + (Index.pair T (Index.pair T T) z).val)
    rw [fee,ho,ite_eq_right (not_lt.mpr hi)]
    rfl

-- uses: graph_edge graph_terminal graph_root edge_level LayerGraph.valid_iff
theorem graph_valid (h : Fits R G e u) : R.graph.valid ↔ G.accessible := by
  rw [R.graph.valid_iff h.labels G.root G.level G.edge (Set.range G.leaf)
    (graph_root h) (graph_edge h) (graph_terminal h) (fun _ _ edge => G.edge_level edge)]
  · constructor
    · exact fun ok z => ok _ (Set.mem_range_self z)
    · rintro ok _ ⟨z,rfl⟩
      exact ok z
  · rintro _ ⟨z,rfl⟩
    change 4*J+1 ≤ 4*R.stages+1
    rw [h.j]

end SantaClaus.QueryNetwork.RowData
