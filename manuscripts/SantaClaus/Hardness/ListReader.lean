import SantaClaus.Hardness.ListRows
import SantaClaus.Hardness.ScanControl

/-! Uniform access to the three packed list inputs. The row width is
recovered from the packed input, with a cap even on malformed words. -/
noncomputable section
namespace SantaClaus.ListReader
open Complexity ListRows
open scoped Classical

def table {α : Type} (e : α → Word) (rs : List (List α)) : Word :=
  pack (rs.map fun r => pack (r.map e))

def more (w : Word) (b : ℕ) : Prop :=
  b < 1 ∨ ∃ i < packedCount w, b < packedCount (fieldAt w i)

def readWidth (w : Word) (y : ℕ) := Nat.count (more w) y
def ready (w : Word) : Prop := ∀ i < packedCount w, 0 < packedCount (fieldAt w i)

def readEntry (w : Word) (i j : ℕ) :=
  let r := fieldAt w i
  fieldAt r (j % packedCount r)

def readItem (w : Word) (i j : ℕ) :=
  if j%2 = 0 then Source.intWord 0 else fieldAt w i

def plan (B : ℕ) (sub : Bool) (w : Word) (t H y : ℕ) : ListPlan where
  B := B
  k := packedCount w
  V := if sub then 1 else readWidth w y
  t := t
  H := H

structure Params (P : Word → ListPlan) : Prop where
  B : UnaryFn (fun w => (P w).B)
  k : UnaryFn (fun w => (P w).k)
  V : UnaryFn (fun w => (P w).V)
  t : UnaryFn (fun w => (P w).t)
  H : UnaryFn (fun w => (P w).H)

variable {α : Type} (e : α → Word) (rs : List (List α))

-- uses: packedCount_pack
theorem table_size : packedCount (table e rs) = rs.length := by
  rw [table, packedCount_pack, List.length_map]

-- uses: fieldAt_pack
theorem row_eq (i : Fin rs.length) : fieldAt (table e rs) i.val = pack ((rs.get i).map e) := by
  unfold table
  rw [fieldAt_pack _ _ (by simp),List.getElem_map,List.get_eq_getElem]

-- uses: row_eq packedCount_pack
theorem row_size (i : Fin rs.length) : packedCount (fieldAt (table e rs) i.val) = (rs.get i).length := by
  rw [row_eq,packedCount_pack,List.length_map]

-- uses: table_size row_size
theorem ready_iff : ready (table e rs) ↔ available rs := by
  rw [ready,table_size]
  constructor
  · intro h i
    exact (h _ i.isLt).trans_eq (row_size e rs i)
  · intro h i hi
    rw [show packedCount (fieldAt (table e rs) i) = _ from row_size e rs ⟨i,hi⟩]
    exact h _

-- uses: table_size row_size ListRows.width_le
theorem more_iff (b : ℕ) : more (table e rs) b ↔ b < width rs := by
  rw [more,table_size]
  apply not_iff_not.mp
  rw [not_lt,width_le,not_or,not_lt]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i
    rw [← row_size e rs i]
    exact le_of_not_gt (fun hx => h ⟨_,i.isLt,hx⟩)
  · rintro h ⟨i,hi,hx⟩
    exact ((h ⟨i,hi⟩).not_gt (hx.trans_eq (row_size e rs ⟨i,hi⟩)))

-- uses: more_iff Enumeration.enumerate
theorem width_eq {y : ℕ} (hy : width rs ≤ y) : readWidth (table e rs) y = width rs := by
  have hr (x : ℕ) : x < y ∧ more (table e rs) x ↔ ∃ a : Fin (width rs), a.val = x := by
    rw [more_iff]
    constructor
    · exact fun h => ⟨⟨x,h.2⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a.isLt.trans_le hy,a.isLt⟩
  exact (Enumeration.enumerate (p := more (table e rs)) _ Fin.val_injective hr).1.trans
    (Fintype.card_fin _)

-- uses: ListRows.row_get row_eq packedCount_pack fieldAt_pack
theorem entry_eq [Zero α] (hr : available rs) (i : Fin rs.length) (j : ℕ) :
    readEntry (table e rs) i.val j = e (entry rs i.val j) := by
  have hj := Nat.mod_lt j (hr i)
  simp only [readEntry,entry,row_get,row_eq,packedCount_pack,List.length_map]
  rw [fieldAt_pack _ _ (by simpa using hj),List.getElem_map,
    List.getElem?_eq_getElem hj,Option.getD_some]

-- uses: fieldAt_pack
theorem item_eq (xs : List ℤ) (i : Fin xs.length) (j : ℕ) :
    readItem (pack (xs.map Source.intWord)) i.val j = Source.intWord (item xs i.val j) := by
  rw [readItem,item,fieldAt_pack _ _ (by simp),List.getElem_map,
    List.getElem?_eq_getElem i.isLt,Option.getD_some]
  split <;> rfl


section
variable {w : Word → Word} {i j t H y : Word → ℕ} {P : Word → ListPlan}

-- uses: packedCount_fp fieldAt_fp
theorem ready_fp (hw : w ∈ FP) : FPPred (fun z => ready (w z)) := by
  have hn := packedCount_fp.comp hw
  have hr := packedCount_fp.comp (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hw) UnaryFn.index)
  apply (FPPred.forall_lt hn (FPPred.lt (UnaryFn.const 0) hr)).of_iff
  intro z
  simp only [ready, Function.comp_apply, pairFst_pair, pairSnd_pair,List.length_replicate]

-- uses: packedCount_fp fieldAt_fp Enumeration.count_fp
theorem width_fp (hw : w ∈ FP) (hy : UnaryFn y) :
    UnaryFn (fun z => readWidth (w z) (y z)) := by
  apply Enumeration.count_fp (p := fun z => more (w z)) hy
  intro x b hx hb
  have h := mem_FP_comp hx hw
  have hn := packedCount_fp.comp h
  have hr := packedCount_fp.comp (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP h) UnaryFn.index)
  apply ((FPPred.lt hb (UnaryFn.const 1)).or (FPPred.exists_lt hn
    (FPPred.lt hb.lift hr))).of_iff
  intro z
  simp only [more, Function.comp_apply, pairFst_pair, pairSnd_pair,List.length_replicate]

-- uses: packedCount_fp fieldAt_fp
theorem entry_fp (hw : w ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun z => readEntry (w z) (i z) (j z)) ∈ FP := by
  have hr := fieldAt_fp hw hi
  exact fieldAt_fp hr (hj.mod (packedCount_fp.comp hr))

-- uses: fieldAt_fp
theorem item_fp (hw : w ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun z => readItem (w z) (i z) (j z)) ∈ FP := by
  exact (FPPred.eq (hj.mod (UnaryFn.const 2)) (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP _) (fieldAt_fp hw hi)

-- uses: width_fp packedCount_fp
theorem plan_fp (B : ℕ) (sub : Bool) (hw : w ∈ FP) (ht : UnaryFn t) (hH : UnaryFn H)
    (hy : UnaryFn y) : Params (fun z => plan B sub (w z) (t z) (H z) (y z)) := by
  refine ⟨UnaryFn.const B,packedCount_fp.comp hw,?_,ht,hH⟩
  cases sub
  · exact width_fp hw hy
  · exact UnaryFn.const 1

-- uses:
theorem Params.comp {z : Word → Word} (h : Params P) (hz : z ∈ FP) : Params (P ∘ z) := by
  exact ⟨h.B.comp hz,h.k.comp hz,h.V.comp hz,h.t.comp hz,h.H.comp hz⟩

-- uses:
theorem Params.q (h : Params P) : UnaryFn (fun z => (P z).q) := by
  exact h.V.size.add (UnaryFn.const 1)

-- uses:
theorem Params.slots (h : Params P) : UnaryFn (fun z => (P z).slots) := by
  exact (h.k.div h.t).add (UnaryFn.const 1)

-- uses: Params.slots
theorem Params.S (h : Params P) : UnaryFn (fun z => (P z).S) := by
  exact h.slots.add (UnaryFn.const 1)

-- uses: Params.slots Params.q
theorem Params.indexBits (h : Params P) : UnaryFn (fun z => (P z).indexBits) := by
  exact h.slots.mul h.q

-- uses: Params.S Params.q
theorem Params.chunk (h : Params P) : UnaryFn (fun z => (P z).chunk) := by
  exact ((h.B.add (UnaryFn.const 4)).mul h.S).mul h.q

end
end SantaClaus.ListReader
