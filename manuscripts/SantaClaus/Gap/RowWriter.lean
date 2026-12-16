import SantaClaus.Gap.RowFP
import Algorithms.SC.WordOps

/-! Emit explicit numbered target lists from a polynomial-time row
description. All candidate positions, including inactive ones, are emitted. -/
noncomputable section
namespace SantaClaus.QueryNetwork.RowData
open Complexity IncidenceList FairDivision.Optimization.UniformLaxProgramFP

variable (r : Word → RowData)

def candidate (w : Word) : Word :=
  let x := pairFst w
  List.replicate ((r (pairFst x)).rowEntry (pairSnd x).length (pairSnd w).length) true

def rowLength (w : Word) := (r (pairFst w)).rowCount (pairSnd w).length

def gateRow (w : Word) : Word :=
  pack [List.replicate (rowLength r w) true,
    emit (rowLength r) (fun v => frame (candidate r v)) w]

def slot (w : Word) : Word :=
  let R := r (pairFst w)
  let j := (pairSnd w).length
  List.replicate (R.slotEntry (j / (R.base + 1)) (j % (R.base + 1))) true

def gateCount (w : Word) := (r w).gates
def slotCount (w : Word) := (r w).ordinary * ((r w).base + 1)

def writeRows (w : Word) : Word :=
  let R := r w
  pack [List.replicate R.gates true, List.replicate R.ordinary true,
    List.replicate (R.goods-1) true, List.replicate R.base true,
    emit (gateCount r) (fun v => frame (gateRow r v)) w,
    emit (slotCount r) (fun v => frame (slot r v)) w]

def writePair (a : Word → ℕ) (w : Word) := pack [writeRows r w, natBits (a w)]

variable {r} {p : CodePair} {J s L : ℕ} {G : QueryNetwork p J s L}
  {e : CodeField ≃ Fin 16384} {u : CodeFieldˣ ≃ Fin 16383}

set_option maxHeartbeats 1600000 in
-- uses: Computable.dimensions_fp Computable.row_fp Computable.slot_fp
theorem writeRows_fp (h : Computable r) : writeRows r ∈ FP := by
  obtain ⟨o,_,g,b⟩ := h.dimensions_fp id_mem_FP
  have n : UnaryFn (rowLength r) :=
    (h.row_fp Cobham.fstBlock_mem_FP UnaryFn.index (UnaryFn.const 0)).1
  have cell : candidate r ∈ FP := (h.row_fp
    (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
    UnaryFn.index.lift UnaryFn.index).2.mem_FP
  have row : gateRow r ∈ FP := by
    have v := emit_fp n (frame_fp cell)
    refine mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp n.mem_FP)
      (Cobham.appendFn_mem_FP (frame_fp v) (constFn_mem_FP []))) ?_
    intro w
    rfl
  have one := UnaryFn.const 1
  have s := h.base.add one
  have pos : slot r ∈ FP := (h.slot_fp Cobham.fstBlock_mem_FP
    (UnaryFn.index.div s.lift) (UnaryFn.index.mod s.lift)).mem_FP
  have gs := emit_fp g (frame_fp row)
  have ss := emit_fp (o.mul s) (frame_fp pos)
  have x₅ := Cobham.appendFn_mem_FP (frame_fp ss) (constFn_mem_FP [])
  have x₄ := Cobham.appendFn_mem_FP (frame_fp gs) x₅
  have x₃ := Cobham.appendFn_mem_FP (frame_fp h.base.mem_FP) x₄
  have x₂ := Cobham.appendFn_mem_FP (frame_fp (b.sub one).mem_FP) x₃
  have x₁ := Cobham.appendFn_mem_FP (frame_fp o.mem_FP) x₂
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp g.mem_FP) x₁) ?_
  intro w
  rfl

theorem replicate_mark {n : ℕ} (v : Option (Fin n)) :
    List.replicate (mark v) true = label v := by
  cases v <;> simp [mark,label]

variable [NeZero J] {w : Word}

-- uses: row_exact emit_frames replicate_mark
theorem gateRow_exact (h : Fits (r w) G e u) (hd : 1 < G.D)
    (j : Fin (G.numbering e u).N) :
    gateRow r (child w j) = candidates (G.indexTargets e u hd) j := by
  let t := G.indexTargets e u hd
  obtain ⟨hc,he⟩ := row_exact h hd j
  have hn : rowLength r (child w j) = t.count j := by
    simp only [rowLength,child,pairFst_pair,pairSnd_pair,List.length_replicate]
    exact hc
  have v := emit_frames (rowLength r) (candidate r) (child w j)
    (fun k => label (t.aim j k)) hn (by
      intro k
      simp only [candidate,child,pairFst_pair,pairSnd_pair,List.length_replicate]
      rw [he k,replicate_mark])
  unfold gateRow
  rw [hn,v]
  rfl

set_option maxHeartbeats 1200000 in
-- uses: slot_exact emit_frames size_exact gateRow_exact replicate_mark
theorem writeRows_exact (h : Fits (r w) G e u) (hd : 1 < G.D) :
    writeRows r w = source (G.indexTargets e u hd) := by
  let N := G.table (G.numbering e u) hd
  let t := G.indexTargets e u hd
  obtain ⟨ho,hg,hb⟩ := size_exact h
  have h₁ := emit_frames (gateCount r) (gateRow r) w (candidates t) hg
    (fun j => gateRow_exact h hd j)
  have hs : slotCount r w = N.O*(N.D+1) := by
    rw [slotCount,ho,h.d]
    rfl
  have h₂ := emit_frames (slotCount r) (slot r) w
    (fun i : Fin (N.O*(N.D+1)) => label (N.gift (finProdFinEquiv.symm i))) hs (by
      intro i
      simp only [slot, child,pairFst_pair,pairSnd_pair,List.length_replicate]
      rw [h.d]
      have hi := slot_exact h hd (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      change List.replicate ((r w).slotEntry (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm i).2) true = _
      rw [hi,replicate_mark])
  simp only [writeRows,h₁,h₂,ho,hg,hb,h.d]
  rfl

-- uses: writeRows_fp
theorem writePair_fp (h : Computable r) {a : Word → ℕ} (ha : UnaryFn a) :
    writePair r a ∈ FP := by
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp (writeRows_fp h))
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP ha)) (constFn_mem_FP []))) ?_
  intro z
  rfl

-- uses: writePair_fp writeRows_exact runs_of_fp
theorem writePair_runs (h : Computable r) {a : Word → ℕ} (ha : UnaryFn a) :
    ∃ (M : Machine) (C d : ℕ), ∀ {p : CodePair} {J s L : ℕ} [NeZero J]
      {G : QueryNetwork p J s L} {e : CodeField ≃ Fin 16384} {u : CodeFieldˣ ≃ Fin 16383}
      (w : Word), Fits (r w) G e u → ∀ hd : 1 < G.D,
      Runs M w (pack [source (G.indexTargets e u hd), natBits (a w)])
        ((C:ℝ)*(w.length+1:ℝ)^d) := by
  obtain ⟨M,C,d,hr⟩ := runs_of_fp (writePair_fp h ha)
  refine ⟨M,C,d,?_⟩
  intro p J s L hJ G e u w hf hd
  have hx := hr w
  rw [writePair,writeRows_exact hf hd] at hx
  exact hx

end SantaClaus.QueryNetwork.RowData
