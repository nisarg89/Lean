import Algorithms.SC.EliminationRows
import Algorithms.SC.Frame

/-! Uniform computation of a basis of the image of a kernel. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

def fieldMatrixBits (e : CodeField ≃ Fin 16384) {m n : ℕ} (A : Matrix (Fin m) (Fin n) CodeField) :=
  tab fun i => tab fun j => natBits (e (A i j)).val

def eliminationBits (e : CodeField ≃ Fin 16384) {n m r : ℕ}
    (A : Matrix (Fin m) (Fin n) CodeField) (B : Matrix (Fin r) (Fin n) CodeField) : Word :=
  pack [List.replicate n true, List.replicate m true, List.replicate r true,
    fieldMatrixBits e A, fieldMatrixBits e B]

def basisBits (e : CodeField ≃ Fin 16384) {k r : ℕ} (u : Fin k → Symbols r) : Word :=
  pack [natBits k, tab fun i => tab fun j => natBits (e (u i j)).val]

namespace FFE

abbrev Alphabet := CodeField ≃ Fin 16384

def symbol (e : Alphabet) (x : CodeField) := natBits (e x).val

def decode (e : Alphabet) (w : Word) : CodeField :=
  e.symm ⟨cappedNat w 16383, Nat.lt_succ_of_le (min_le_right _ _)⟩

def fields (n : ℕ) (f : ℕ → Word) : Word := pack ((List.range n).map f)

def matrixWord (e : Alphabet) (n d : ℕ) (t : ℕ → ℕ → CodeField) :=
  fields n fun i => fields d fun j => symbol e (t i j)

def cell (e : Alphabet) (w : Word) (i j : ℕ) :=
  decode e (fieldAt (fieldAt w i) j)

def ScalarFP (e : Alphabet) (f : Word → CodeField) :=
  UnaryFn (fun z => (e (f z)).val)

variable (e : Alphabet)

-- uses:
theorem symbol_length (x : CodeField) : (symbol e x).length ≤ 14 := by
  rw [symbol, natBits, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (e x).isLt

-- uses: cappedNat_bits
theorem decode_symbol (x : CodeField) : decode e (symbol e x) = x := by
  have h : (e x).val ≤ 16383 := Nat.le_of_lt_succ (e x).isLt
  apply e.injective
  rw [decode, e.apply_symm_apply]
  exact Fin.ext (cappedNat_bits h)

-- uses: fieldAt_pack
theorem fieldAt_fields {n : ℕ} {i : ℕ} (hi : i < n) (f : ℕ → Word) :
    fieldAt (fields n f) i = f i := by
  rw [fields, fieldAt_pack _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

-- uses:
theorem fields_tab {n : ℕ} (f : ℕ → Word) :
    fields n f = tab fun i : Fin n => f i.val := by
  unfold fields tab
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]

-- uses: frame_fp
theorem fields_fp {g : Word → ℕ} {f : Word → ℕ → Word}
    (hg : UnaryFn g) (hf : (fun z => f (pairFst z) (pairSnd z).length) ∈ FP) :
    (fun z => fields (g z) (f z)) ∈ FP := by
  apply mem_FP_of_eq (flatMap_range_mem_FP (frame_fp hf) hg.mem_FP)
  intro z
  simp only [fields, pack, List.length_replicate, pairFst_pair, pairSnd_pair, List.flatMap_map]

-- uses:
theorem fields_length {n C : ℕ} {f : ℕ → Word} (hf : ∀ i < n, (f i).length ≤ C) :
    (fields n f).length ≤ n * (2*C+1) := by
  induction n with
  | zero => simp [fields, pack]
  | succ n ih =>
    have h := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h' := hf n (Nat.lt_succ_self n)
    rw [show fields (n+1) f = fields n f ++ frame (f n) by
      simp [fields, pack, List.range_succ], Nat.succ_mul]
    simp only [frame, List.length_append, List.length_replicate, List.length_cons]
    omega

variable {e} {f g : Word → CodeField}

-- uses:
theorem ScalarFP.bits (h : ScalarFP e f) : (fun z => symbol e (f z)) ∈ FP := by
  exact bits_mem_FP h

-- uses:
theorem ScalarFP.nonzero (h : ScalarFP e f) : FPPred fun z => f z ≠ 0 := by
  unfold ScalarFP at h
  apply (FPPred.eq h (UnaryFn.const (e 0).val)).not.of_iff
  intro z
  simp only [← Fin.ext_iff, e.injective.eq_iff, ne_eq]

-- uses:
theorem ScalarFP.ite {p : Word → Prop} [DecidablePred p] (hp : FPPred p)
    (hf : ScalarFP e f) (hg : ScalarFP e g) : ScalarFP e fun z => if p z then f z else g z := by
  unfold ScalarFP at *
  apply (UnaryFn.ite hp hf hg).of_eq
  intro z
  by_cases hpz : p z <;> simp [hpz]

-- uses: cappedNat_fp
theorem decode_fp (e : Alphabet) {w : Word → Word} (hw : w ∈ FP) :
    ScalarFP e fun z => decode e (w z) := by
  unfold ScalarFP
  apply (cappedNat_fp hw (UnaryFn.const 16383)).of_eq
  intro z
  simp [decode]

-- uses: ScalarFP.bits symbol_length decode_symbol
theorem ScalarFP.binary (op : CodeField → CodeField → CodeField)
    (hf : ScalarFP e f) (hg : ScalarFP e g) : ScalarFP e fun z => op (f z) (g z) := by
  have key := mem_FP_pair hf.bits hg.bits
  have short (w : Word) : (pair (symbol e (f w)) (symbol e (g w))).length ≤ 44 := by
    rw [pair_length]
    have := symbol_length e (f w)
    have := symbol_length e (g w)
    omega
  apply mem_FP_of_eq (mem_FP_of_bounded_key key short (fun w =>
    List.replicate (e (op (decode e (pairFst w)) (decode e (pairSnd w)))).val true))
  intro z
  simp only [pairFst_pair, pairSnd_pair, decode_symbol]

-- uses: decode_fp fieldAt_fp
theorem cell_fp (e : Alphabet) {w : Word → Word} {i j : Word → ℕ}
    (hw : w ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    ScalarFP e fun z => cell e (w z) (i z) (j z) := by
  exact decode_fp e (fieldAt_fp (fieldAt_fp hw hi) hj)

-- uses: fieldAt_fields decode_symbol
theorem cell_matrix (e : Alphabet) {n d i j : ℕ} (hi : i < n) (hj : j < d) (t : ℕ → ℕ → CodeField) :
    cell e (matrixWord e n d t) i j = t i j := by
  rw [cell, matrixWord, fieldAt_fields hi, fieldAt_fields hj, decode_symbol]

end FFE

namespace FFE

def TableFP (e : Alphabet) (T : Word → ℕ → ℕ → CodeField) : Prop :=
  ∀ {q : Word → Word} {i j : Word → ℕ}, q ∈ FP → UnaryFn i → UnaryFn j →
    ScalarFP e (fun z => T (q z) (i z) (j z))

def width (n d : ℕ) := n * (2 * (d * 29) + 1)

def header (w : Word) (i : ℕ) := (fieldAt w i).length

def state (e : Alphabet) (n d j : ℕ) (t : ℕ → ℕ → CodeField) : Word :=
  pack [List.replicate n true, List.replicate d true, List.replicate j true, matrixWord e n d t]

def bound (n d j : ℕ) := 2 * (n + d + j + width n d) + 4

variable (e : Alphabet)

-- uses: fields_fp ScalarFP.bits
theorem matrixWord_fp {n d : Word → ℕ} {T : Word → ℕ → ℕ → CodeField}
    (hn : UnaryFn n) (hd : UnaryFn d) (hT : TableFP e T) :
    (fun z => matrixWord e (n z) (d z) (T z)) ∈ FP := by
  apply fields_fp (f := fun z i => fields (d z) fun j => symbol e (T z i j)) hn
  apply fields_fp (f := fun z j => symbol e (T (pairFst z) (pairSnd z).length j)) hd.lift
  exact (hT (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
    UnaryFn.index.lift UnaryFn.index).bits

-- uses: fields_length symbol_length
theorem matrixWidth (n d : ℕ) (t : ℕ → ℕ → CodeField) :
    (matrixWord e n d t).length ≤ width n d := by
  apply fields_length (C := d * 29)
  intro i _
  exact fields_length (C := 14) fun _ _ => symbol_length e _

-- uses: fieldAt_fp
theorem header_fp {w : Word → Word} (hw : w ∈ FP) (i : ℕ) :
    UnaryFn (fun z => header (w z) i) := by
  exact UnaryFn.length (fieldAt_fp hw (UnaryFn.const i))

-- uses: fieldAt_pack
theorem state_header (n d j : ℕ) (t : ℕ → ℕ → CodeField) :
    let w := state e n d j t
    header w 0 = n ∧ header w 1 = d ∧ header w 2 = j ∧ fieldAt w 3 = matrixWord e n d t := by
  simp only [state, header]
  rw [fieldAt_pack _ 0 (by simp), fieldAt_pack _ 1 (by simp),
    fieldAt_pack _ 2 (by simp), fieldAt_pack _ 3 (by simp)]
  simp

-- uses: matrixWord_fp frame_fp
theorem state_fp {n d j : Word → ℕ} {T : Word → ℕ → ℕ → CodeField}
    (hn : UnaryFn n) (hd : UnaryFn d) (hj : UnaryFn j) (hT : TableFP e T) :
    (fun z => state e (n z) (d z) (j z) (T z)) ∈ FP := by
  exact Cobham.appendFn_mem_FP (frame_fp hn.mem_FP)
    (Cobham.appendFn_mem_FP (frame_fp hd.mem_FP)
      (Cobham.appendFn_mem_FP (frame_fp hj.mem_FP)
        (Cobham.appendFn_mem_FP (frame_fp (matrixWord_fp e hn hd hT)) (constFn_mem_FP []))))

-- uses: matrixWidth
theorem state_bound (n d j : ℕ) (t : ℕ → ℕ → CodeField) :
    (state e n d j t).length ≤ bound n d j := by
  have h := matrixWidth e n d t
  simp only [state, pack, List.flatMap_cons, List.flatMap_nil, frame, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil, bound]
  omega

end FFE

namespace FFE

variable (e : Alphabet)

def initial (w : Word) : Table := fun i j =>
  if j < header w 1 then cell e (fieldAt w 3) j i
  else cell e (fieldAt w 4) (j - header w 1) i

def current (w : Word) : Table := fun i j =>
  if i < header w 0 then
    if j < header w 1 then cell e (fieldAt w 3) i j else 0
  else 0

def start (w : Word) : Word :=
  state e (header w 0) (header w 1 + header w 2) 0 (initial e w)

def step (w : Word) : Word :=
  state e (header w 0) (header w 1) (header w 2 + 1)
    (reduce (header w 0) (current e w) (header w 2))

def run (w : Word) (k : ℕ) : Word := (step e)^[k] (start e w)

-- uses: cell_fp header_fp ScalarFP.ite
theorem initial_fp : TableFP e (initial e) := by
  intro q i j hq hi hj
  have hm := header_fp hq 1
  exact ScalarFP.ite (FPPred.lt hj hm)
    (cell_fp e (fieldAt_fp hq (UnaryFn.const 3)) hj hi)
    (cell_fp e (fieldAt_fp hq (UnaryFn.const 4)) (hj.sub hm) hi)

-- uses: cell_fp header_fp ScalarFP.ite
theorem current_fp : TableFP e (current e) := by
  intro q i j hq hi hj
  have hz : ScalarFP e (fun _ => 0) := UnaryFn.const (e 0).val
  exact ScalarFP.ite (FPPred.lt hi (header_fp hq 0))
    (ScalarFP.ite (FPPred.lt hj (header_fp hq 1))
      (cell_fp e (fieldAt_fp hq (UnaryFn.const 3)) hi hj) hz) hz

-- uses: ScalarFP.nonzero
theorem pivot_fp {n j : Word → ℕ} {T : Word → Table}
    (hn : UnaryFn n) (hj : UnaryFn j) (ht : TableFP e T) :
    UnaryFn (fun z => pivot (n z) (T z) (j z)) := by
  have nz := (ht Cobham.fstBlock_mem_FP UnaryFn.index hj.lift).nonzero
  apply (hn.find nz).of_eq
  intro w
  simp only [pivot, pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: pivot_fp ScalarFP.binary
theorem reduce_fp {n j : Word → ℕ} {T : Word → Table}
    (hn : UnaryFn n) (hj : UnaryFn j) (ht : TableFP e T) :
    TableFP e (fun z => reduce (n z) (T z) (j z)) := by
  intro q i l hq hi hl
  have p := (pivot_fp e hn hj ht).comp hq
  have k := hj.comp hq
  have ratio := ScalarFP.binary (· / ·) (ht hq hi k) (ht hq p k)
  exact ScalarFP.binary (· - ·) (ht hq hi hl) (ScalarFP.binary (· * ·) ratio (ht hq p hl))

-- uses: state_fp initial_fp header_fp
theorem start_fp : start e ∈ FP := by
  exact state_fp e (header_fp id_mem_FP 0)
    ((header_fp id_mem_FP 1).add (header_fp id_mem_FP 2)) (UnaryFn.const 0) (initial_fp e)

-- uses: state_fp current_fp reduce_fp header_fp
theorem step_fp : step e ∈ FP := by
  have n := header_fp id_mem_FP 0
  have d := header_fp id_mem_FP 1
  have j := header_fp id_mem_FP 2
  exact state_fp e n d (j.add (UnaryFn.const 1)) (reduce_fp e n j (current_fp e))

-- uses: state_header
theorem shape (w : Word) (k : ℕ) :
    ∃ t, run e w k = state e (header w 0) (header w 1 + header w 2) k t := by
  induction k with
  | zero => exact ⟨initial e w,rfl⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨hn,hd,hk,_⟩ := state_header e (header w 0) (header w 1 + header w 2) k t
    rw [show run e w (k+1) = step e (run e w k) by rw [run, Function.iterate_succ_apply']; rfl,
      ht, step, hn, hd, hk]
    exact ⟨_,rfl⟩

-- uses: start_fp step_fp shape state_bound header_fp
theorem run_fp {w : Word → Word} {k : Word → ℕ} (hw : w ∈ FP) (hk : UnaryFn k) :
    (fun z => run e (w z) (k z)) ∈ FP := by
  have n := header_fp hw 0
  have d := (header_fp hw 1).add (header_fp hw 2)
  have widthFP := n.mul (((UnaryFn.const 2).mul (d.mul (UnaryFn.const 29))).add
    (UnaryFn.const 1))
  have boundFP := ((UnaryFn.const 2).mul (((n.add d).add hk).add widthFP)).add (UnaryFn.const 4)
  have length (z : Word) (i : ℕ) (hi : i ≤ (List.replicate (k z) true).length) :
      ((step e)^[i] ((start e ∘ w) z)).length ≤
        (List.replicate (bound (header (w z) 0) (header (w z) 1 + header (w z) 2) (k z))
          true).length := by
    rw [List.length_replicate] at hi ⊢
    change (run e (w z) i).length ≤ _
    obtain ⟨t, ht⟩ := shape e (w z) i
    rw [ht]
    apply (state_bound e _ _ _ _).trans
    unfold bound
    omega
  have calcRun := iterate_mem_FP (step_fp e) (mem_FP_comp hw (start_fp e))
    hk.mem_FP boundFP.mem_FP length
  simpa only [run, Function.comp_apply, List.length_replicate] using calcRun

variable {n m r : ℕ}
variable (A : Matrix (Fin m) (Fin n) CodeField) (B : Matrix (Fin r) (Fin n) CodeField)

-- uses: fieldAt_pack
theorem input_header :
    let w := eliminationBits e A B
    header w 0 = n ∧ header w 1 = m ∧ header w 2 = r ∧
    fieldAt w 3 = fieldMatrixBits e A ∧ fieldAt w 4 = fieldMatrixBits e B := by
  simp only [eliminationBits, header]
  rw [fieldAt_pack _ 0 (by simp), fieldAt_pack _ 1 (by simp),
    fieldAt_pack _ 2 (by simp), fieldAt_pack _ 3 (by simp), fieldAt_pack _ 4 (by simp)]
  simp

-- uses: fields_tab
theorem matrix_congr {t u : Table} {n d : ℕ} (h : ∀ i < n, ∀ j < d, t i j = u i j) :
    matrixWord e n d t = matrixWord e n d u := by
  simp only [matrixWord, fields_tab]
  congr 1
  funext i
  congr 1
  funext j
  rw [h _ i.isLt _ j.isLt]

-- uses: fieldAt_tab decode_symbol
theorem cell_input (i : Fin m) (j : Fin n) :
    cell e (fieldMatrixBits e A) i j = A i j := by
  rw [cell, fieldMatrixBits, fieldAt_tab, fieldAt_tab]
  exact decode_symbol e _

-- uses: input_header matrix_congr cell_input columns_left columns_right
theorem start_input :
    start e (eliminationBits e A B) = state e n (m+r) 0 (snapshot A B 0) := by
  obtain ⟨hn,hm,hr,hA,hB⟩ := input_header e A B
  rw [start, hn, hm, hr]
  suffices he : matrixWord e n (m+r) (initial e (eliminationBits e A B)) =
      matrixWord e n (m+r) (snapshot A B 0) by
    rw [state, state, he]
  apply matrix_congr
  intro i hi j hj
  rw [initial, hm, hA, hB, snapshot, readTable, rows, dite_eq_left hi, Pi.basisFun_apply]
  by_cases h : j < m
  · rw [ite_eq_left h, cell_input e A ⟨j,h⟩ ⟨i,hi⟩, columns_left A B ⟨j,h⟩,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  have h' : j-m < r := by omega
  rw [ite_eq_right h, cell_input e B ⟨j-m,h'⟩ ⟨i,hi⟩]
  have hc : columns A B j (Pi.single (⟨i,hi⟩ : Fin n) 1) =
      B.mulVecLin (Pi.single (⟨i,hi⟩ : Fin n) 1) ⟨j-m,h'⟩ := by
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt h)] using
      columns_right A B ⟨j-m,h'⟩ (Pi.single (⟨i,hi⟩ : Fin n) 1)
  rw [hc, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

-- uses: state_header cell_matrix rows_out
theorem current_input (k : ℕ) :
    current e (state e n (m+r) k (snapshot A B k)) = snapshot A B k := by
  obtain ⟨hn,hd,_,ht⟩ := state_header e n (m+r) k (snapshot A B k)
  funext i j
  rw [current, hn, hd, ht]
  by_cases hi : i < n
  · by_cases hj : j < m+r
    · simpa only [hi, hj, ↓reduceIte] using cell_matrix e hi hj (snapshot A B k)
    simp [hi, hj, snapshot, readTable, columns, atRow, show ¬ j < m by omega,
      show ¬ j-m < r by omega]
  simp [hi, snapshot, readTable, rows_out _ k i (Nat.le_of_not_lt hi)]

-- uses: start_input current_input state_header snapshot_succ
theorem run_input (k : ℕ) :
    run e (eliminationBits e A B) k = state e n (m+r) k (snapshot A B k) := by
  induction k with
  | zero => exact start_input e A B
  | succ k ih =>
    obtain ⟨hn,hd,hk,_⟩ := state_header e n (m+r) k (snapshot A B k)
    rw [show run e (eliminationBits e A B) (k+1) = step e (run e (eliminationBits e A B) k) by
          rw [run, Function.iterate_succ_apply']; rfl,
      ih, step, hn, hd, hk, current_input, snapshot_succ]

end FFE

namespace FFE

variable (e : Alphabet)

/-- Read one entry of the pivot at output column j. The prefix is replayed
for each query. There are only polynomially many queries. -/
def inspect (w : Word) (j q : ℕ) : CodeField :=
  let k := header w 1 + j
  let T := current e (run e w k)
  T (pivot (header w 0) T k) (header w 1 + q)

def picked (w : Word) : List ℕ :=
  (List.range (header w 2)).filter fun i => decide (inspect e w i i ≠ 0)

def recordRow (w : Word) (i : ℕ) :=
  fields (header w 2) fun j => symbol e (inspect e w i j)

def answer (w : Word) := pack [natBits (picked e w).length, pack ((picked e w).map (recordRow e w))]

-- uses: fields_length fields_tab
theorem tab_length {n C : ℕ} {f : Fin n → Word} (h : ∀ i, (f i).length ≤ C) :
    (tab f).length ≤ n * (2*C+1) := by
  let g (i : ℕ) := if hi : i < n then f ⟨i,hi⟩ else []
  have eq : fields n g = tab f := by
    rw [fields_tab]
    congr 1
    funext i
    simp [g, i.isLt]
  rw [← eq]
  exact fields_length fun i hi => by simpa [g, hi] using h ⟨i,hi⟩

-- uses:
theorem pack_filtered (l : List ℕ) (p : ℕ → Bool) (f : ℕ → Word) :
    pack ((l.filter p).map f) = l.flatMap (fun i => if p i then frame (f i) else []) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases hi : p i <;> simp [hi, pack] at ih ⊢ <;> exact ih

-- uses: run_fp current_fp pivot_fp header_fp
theorem inspect_fp : TableFP e (inspect e) := by
  intro q i j hq hi hj
  have hm := header_fp hq 1
  have hk := hm.add hi
  have hw := run_fp e hq hk
  let T := fun z => current e (run e (q z) (header (q z) 1 + i z))
  have ht : TableFP e T := by
    intro p a b hp ha hb
    exact current_fp e (mem_FP_comp hp hw) ha hb
  have hp := pivot_fp e (header_fp hq 0) hk ht
  exact ht id_mem_FP hp (hm.add hj)

-- uses: inspect_fp ScalarFP.nonzero header_fp
theorem picked_fp : UnaryFn (fun w => (picked e w).length) := by
  have h := (inspect_fp e Cobham.fstBlock_mem_FP UnaryFn.index UnaryFn.index).nonzero
  apply ((header_fp id_mem_FP 2).count h).of_eq
  intro w
  rw [← List.toFinset_card_of_nodup
    (show (picked e w).Nodup from List.nodup_range.filter _)]
  simp only [picked, List.toFinset_filter, List.toFinset_range, decide_eq_true_eq,
    pairFst_pair, pairSnd_pair, List.length_replicate, id_eq]

-- uses: inspect_fp fields_fp ScalarFP.bits header_fp
theorem recordRow_fp : (fun z => recordRow e (pairFst z) (pairSnd z).length) ∈ FP := by
  apply fields_fp (f := fun w j =>
    symbol e (inspect e (pairFst w) (pairSnd w).length j)) (header_fp Cobham.fstBlock_mem_FP 2)
  exact (inspect_fp e (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
    UnaryFn.index.lift UnaryFn.index).bits

-- uses: picked_fp recordRow_fp inspect_fp ScalarFP.nonzero frame_fp pack_filtered header_fp
theorem answer_fp : answer e ∈ FP := by
  have test := (inspect_fp e Cobham.fstBlock_mem_FP UnaryFn.index UnaryFn.index).nonzero
  have emit := test.ite_mem_FP (frame_fp (recordRow_fp e)) (constFn_mem_FP [])
  have body : (fun w => pack ((picked e w).map (recordRow e w))) ∈ FP := by
    apply mem_FP_of_eq (flatMap_range_mem_FP emit (header_fp id_mem_FP 2).mem_FP)
    intro w
    rw [picked, pack_filtered]
    simp only [id_eq, List.length_replicate, pairFst_pair, pairSnd_pair, decide_eq_true_eq]
  exact Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP (picked_fp e)))
    (Cobham.appendFn_mem_FP (frame_fp body) (constFn_mem_FP []))

variable {n m r : ℕ}
variable (A : Matrix (Fin m) (Fin n) CodeField) (B : Matrix (Fin r) (Fin n) CodeField)

-- uses: tab_length symbol_length
theorem matrix_length : (fieldMatrixBits e A).length ≤ width m n := by
  apply tab_length (C := n * 29)
  intro _
  exact tab_length (C := 14) fun _ => symbol_length e _

-- uses: matrix_length
theorem input_length :
    (eliminationBits e A B).length + 1 ≤ 128 * (n+m+r+1)^2 := by
  have hA := matrix_length e A
  have hB := matrix_length e B
  unfold width at hA hB
  simp only [eliminationBits, pack, List.flatMap_cons, List.flatMap_nil, frame,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  nlinarith [Nat.zero_le (m*r)]

-- uses: run_input input_header current_input
theorem inspect_input (j q : ℕ) :
    inspect e (eliminationBits e A B) j q = columns A B (m+q) (chosen A B j) := by
  obtain ⟨hn,hm,_,_,_⟩ := input_header e A B
  simp only [inspect, hn, hm, run_input, current_input]
  rfl

set_option maxHeartbeats 1000000 in
-- uses: inspect_input input_header fields_tab columns_right
theorem answer_input :
    answer e (eliminationBits e A B) = basisBits e (outputRows A B) := by
  let w := eliminationBits e A B
  obtain ⟨_,_,hr,_,_⟩ := input_header e A B
  have hp : picked e w = indices A B := by
    simp only [w, picked, hr, inspect_input, indices]
  have row (j : ℕ) : recordRow e w j =
      tab fun i => symbol e (B.mulVecLin (chosen A B j) i) := by
    simp only [w, recordRow, hr, fields_tab, inspect_input]
    exact congrArg (@tab r) (funext fun i => congrArg (symbol e) (columns_right A B i _))
  have listMap (l : List ℕ) (f : ℕ → Word) : l.map f = List.ofFn (f ∘ l.get) := by
    rw [← List.map_ofFn, List.ofFn_get]
  change answer e w = _
  unfold answer
  rw [hp, listMap]
  have rows_eq : recordRow e w ∘ (indices A B).get =
      fun j => tab fun i => symbol e (outputRows A B j i) := funext fun j => row _
  rw [rows_eq]
  rfl

end FFE

namespace FFE

-- uses: Runs.mono
theorem dimensionTime {M : Machine} {x y : Word} {n m r : ℕ} (C d : ℕ)
    (hx : x.length + 1 ≤ 128 * (n+m+r+1)^2)
    (h : Runs M x y (C * ((x.length : ℝ)+1)^d)) :
    Runs M x y (((C*128^d : ℕ) : ℝ) * ((n : ℝ)+m+r+1)^(2*d)) := by
  have upper : (x.length : ℝ)+1 ≤ 128 * ((n : ℝ)+m+r+1)^2 := by exact_mod_cast hx
  apply h.mono
  have hpow := pow_le_pow_left₀ (by positivity) upper d
  rw [mul_pow, ← pow_mul] at hpow
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

end FFE

-- uses: FFE.independent FFE.span_output runs_of_fp FFE.answer_fp FFE.answer_input
-- uses: FFE.dimensionTime FFE.input_length
theorem imageKernelBasis (e : CodeField ≃ Fin 16384) :
    ∃ (M : Machine) (C d : ℕ), ∀ n m r : ℕ,
    ∀ (A : Matrix (Fin m) (Fin n) CodeField) (B : Matrix (Fin r) (Fin n) CodeField),
    ∃ (k : ℕ) (u : Fin k → Symbols r),
      LinearIndependent CodeField u ∧
      Submodule.span CodeField (Set.range u) = (LinearMap.ker A.mulVecLin).map B.mulVecLin ∧
      Runs M (eliminationBits e A B) (basisBits e u) (C * ((n : ℝ) + m + r + 1)^d) := by
  obtain ⟨M,C,d,hM⟩ := runs_of_fp (FFE.answer_fp e)
  refine ⟨M,C*128^d,2*d,?_⟩
  intro n m r A B
  refine ⟨_, FFE.outputRows A B, FFE.independent A B, FFE.span_output A B, ?_⟩
  apply FFE.dimensionTime C d (FFE.input_length e A B)
  rw [← FFE.answer_input e A B]
  exact hM _

end SantaClaus
