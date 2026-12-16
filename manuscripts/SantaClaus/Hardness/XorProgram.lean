import SantaClaus.Hardness.XorRows
import SantaClaus.Hardness.ListReader
import SantaClaus.Hardness.GroupingCore

/-! Packed-bit program for XOR lists. Supply tH output positions, with
zero padding above the largest input bit. -/
noncomputable section
namespace SantaClaus.XorProgram
open Complexity ListRows ListReader GroupingCore
open scoped Classical

def source (p : ListPlan) (rs : List (List ℕ)) (u : ℕ) : GapSource where
  K := p.t
  H := p.H
  d := 4
  count _ := 2^p.indexBits
  width _ := p.t*p.H
  entry i j k := XorRows.vector p rs u i.val j.val k.val
  mate := id

def index (p : ListPlan) (y a r : ℕ) :=
  cappedNat (LocalProgram.vector p.q fun b =>
    ListCells.bit p.indexBits a (b+p.q*r)) y

def itemBit (w : Word) (b : ℕ) : ℕ := if LocalProgram.atBit w b then 1 else 0

def selected (p : ListPlan) (w : Word) (y i a b r : ℕ) :=
  if i+p.t*r < p.k then
    itemBit (readEntry w (i+p.t*r) (index p y a r)) b
  else 0

def bit (p : ListPlan) (w U : Word) (y i a b : ℕ) :=
  decide (((∑ r ∈ Finset.range p.slots, selected p w y i a b r) +
    if i = 0 then itemBit U b else 0) % 2 = 1)

def data (p : ListPlan) (w U : Word) (y : ℕ) : ListData where
  K := p.t
  H := p.H
  d := 4
  count _ := min (2^p.indexBits) y
  width _ := p.t*p.H
  bit := bit p w U y
  otherList i _ := i
  otherPort _ a := a

def output (B : ℕ) (w U : Word) (t H y : ℕ) :=
  if ready w then LocalProgram.write (data (plan B false w t H y) w U y) else []

section
variable {p : ListPlan} {rs : List (List ℕ)} {u y : ℕ}

-- uses: ListPlan.Valid.padding
theorem capacity (h : p.Valid) : 2^p.indexBits ≤ 2^p.H := by
  exact Nat.pow_le_pow_right (by decide) h.padding.1

-- uses: capacity
theorem valid (h : p.Valid) (rs : List (List ℕ)) (u : ℕ) : GapValid (source p rs u) := by
  exact ⟨h.positive,h.positive.trans h.time,fun _ => ⟨Nat.one_le_pow _ _ (by decide),capacity h⟩,
    Or.inr ⟨rfl,p.t*p.H,le_rfl,fun _ => rfl⟩⟩

-- uses: XorRows.correct
theorem yes (h : p.Valid) (hk : p.k = rs.length) (hw : p.V = width rs) (hr : available rs)
    (hb : (Source.xor rs u).bounded p.B) : gapYes (source p rs u) ↔ (Source.xor rs u).yes := by
  rw [← XorRows.correct h hk hw hr hb]
  simp only [gapYes,source,show ¬(4:ℕ) = 3 by decide,↓reduceIte]
  constructor
  · rintro ⟨a,ha⟩
    let v i := if hi : i < p.t then (a ⟨i,hi⟩).val else 0
    refine ⟨v,?_,?_⟩
    · intro i
      unfold v
      split
      · exact (a _).isLt
      · positivity
    · intro j hj
      have hx := ha j
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [hj,↓reduceDIte,v,Fin.isLt,Fin.eta] using! hx
  · rintro ⟨a,ha,he⟩
    refine ⟨fun i => ⟨a i.val, ha _⟩,?_⟩
    intro j
    by_cases hj : j < p.t*p.H
    · have hx := he j hj
      rw [← Fin.sum_univ_eq_sum_range] at hx
      simpa only [hj,↓reduceDIte] using! hx
    · simp [hj]

-- uses: XorRows.label_lt ListPlan.Valid.padding
theorem index_eq (h : p.Valid) (hy : 2^p.H ≤ y) (a r : ℕ) :
    index p y a r = XorRows.label p a r := by
  have hq := (Nat.le_mul_of_pos_left p.q (Nat.succ_pos (p.k/p.t))).trans h.padding.1
  exact min_eq_left ((XorRows.label_lt p a r).le.trans
    ((Nat.pow_le_pow_right (by decide) hq).trans hy))

-- uses:
theorem itemBit_eq (x b : ℕ) : itemBit (natBits x) b = XorRows.digit b x := by
  rw [itemBit,XorRows.digit,Nat.testBit_eq_inth,List.getI_eq_getElem?_getD]
  change (if x.bits[b]?.getD false then 1 else 0) = (x.bits[b]?.getD false).toNat
  cases x.bits[b]?.getD false <;> rfl

-- uses: index_eq itemBit_eq ListReader.entry_eq
theorem selected_eq (h : p.Valid) (hk : p.k = rs.length) (hr : available rs)
    (hy : 2^p.H ≤ y) (i a b r : ℕ) :
    selected p (table natBits rs) y i a b r =
      if i+p.t*r < p.k then XorRows.digit b (entry rs (i+p.t*r) (XorRows.label p a r)) else 0 := by
  rw [selected,index_eq h hy]
  split
  · rename_i hx
    have he := entry_eq natBits rs hr ⟨i+p.t*r,hx.trans_eq hk⟩ (XorRows.label p a r)
    dsimp only at he
    rw [he,itemBit_eq]
  · rfl

-- uses: selected_eq itemBit_eq capacity
theorem fits (h : p.Valid) (hk : p.k = rs.length) (hr : available rs)
    (hy : 2^p.H ≤ y) (u : ℕ) :
    (data p (table natBits rs) (natBits u) y).Fits (source p rs u) := by
  refine ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => min_eq_left ((capacity h).trans hy),?_,
    fun _ _ => rfl,fun _ _ => rfl⟩
  intro i a b
  simp only [data,source,bit,selected_eq h hk hr hy,itemBit_eq,XorRows.vector,XorRows.weight]
  rfl

-- uses: fits yes valid ListReader.table_size ListReader.width_eq ListReader.ready_iff ListPlan.Valid.padding ListRows.available_of_mem LocalProgram.write_eq
theorem correct (h : p.Valid) (hk : p.k = rs.length) (hw : p.V = width rs) (hy : 2^p.H ≤ y)
    (hb : (Source.xor rs u).bounded p.B) : Prepared (.xor rs u) p.t p.H
    (output p.B (table natBits rs) (natBits u) p.t p.H y) := by
  rw [output]
  by_cases hr : available rs
  · rw [ite_eq_left ((ready_iff natBits rs).mpr hr)]
    have hp : plan p.B false (table natBits rs) p.t p.H y = p := by
      have hv : width rs ≤ y := hw.ge.trans (h.padding.2.2.1.trans hy)
      simp only [plan,table_size,width_eq _ _ hv,Bool.false_eq_true,↓reduceIte,← hk,← hw]
    rw [hp]
    exact Or.inr ⟨_, LocalProgram.write_eq (fits h hk hr hy u), valid h rs u,
      rfl,le_rfl,yes h hk hw hr hb⟩
  · refine Or.inl ⟨ite_eq_right (mt (ready_iff natBits rs).mp hr),?_⟩
    rintro ⟨_,hf,_⟩
    exact hr (available_of_mem hf)

end
section
variable {P : Word → ListPlan} {w U : Word → Word} {t H y i a b r : Word → ℕ}

-- uses: LocalProgram.vector_fp ListReader.Params.indexBits ListReader.Params.q cappedNat_fp
theorem index_fp (h : Params P) (hy : UnaryFn y) (ha : UnaryFn a) (hr : UnaryFn r) :
    UnaryFn (fun z => index (P z) (y z) (a z) (r z)) := by
  have bits := toBitsLE_mem_FP h.indexBits ha
  have test := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP bits)
    (UnaryFn.index.add (h.q.lift.mul hr.lift))
  exact cappedNat_fp (LocalProgram.vector_fp (f := fun z b =>
    ListCells.bit (P z).indexBits (a z) (b+(P z).q*r z)) h.q test) hy

-- uses:
theorem itemBit_fp (hw : w ∈ FP) (hb : UnaryFn b) : UnaryFn (fun z => itemBit (w z) (b z)) := by
  exact UnaryFn.ite (FPPred.getBit hw hb) (UnaryFn.const 1) (UnaryFn.const 0)

-- uses: itemBit_fp index_fp ListReader.entry_fp
theorem selected_fp (h : Params P) (hw : w ∈ FP) (hy : UnaryFn y)
    (hi : UnaryFn i) (ha : UnaryFn a) (hb : UnaryFn b) (hr : UnaryFn r) :
    UnaryFn (fun z => selected (P z) (w z) (y z) (i z) (a z) (b z) (r z)) := by
  have n := hi.add (h.t.mul hr)
  exact UnaryFn.ite (FPPred.lt n h.k) (itemBit_fp (entry_fp hw n (index_fp h hy ha hr)) hb)
    (UnaryFn.const 0)

-- uses: selected_fp itemBit_fp ListReader.Params.comp ListReader.Params.slots
theorem bit_fp (h : Params P) (hw : w ∈ FP) (hU : U ∈ FP) (hy : UnaryFn y)
    (hi : UnaryFn i) (ha : UnaryFn a) (hb : UnaryFn b) :
    FPPred (fun z => bit (P z) (w z) (U z) (y z) (i z) (a z) (b z) = true) := by
  have ht := selected_fp (h.comp Cobham.fstBlock_mem_FP)
    (mem_FP_comp Cobham.fstBlock_mem_FP hw) hy.lift hi.lift ha.lift hb.lift UnaryFn.index
  have hm := UnaryFn.ite (FPPred.eq hi (UnaryFn.const 0)) (itemBit_fp hU hb) (UnaryFn.const 0)
  have hs := ((h.slots.sum ht).add hm).mod (UnaryFn.const 2)
  apply (FPPred.eq hs (UnaryFn.const 1)).of_iff
  intro x
  simp only [bit,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,decide_eq_true_eq]

-- uses: bit_fp ListReader.Params.comp ListReader.Params.indexBits
theorem data_fp (h : Params P) (hw : w ∈ FP) (hU : U ∈ FP) (hy : UnaryFn y) :
    ListData.Computable (fun z => data (P z) (w z) (U z) (y z)) := by
  refine ⟨h.t,h.H,UnaryFn.const 4,?_,?_,?_,?_,?_⟩
  · intro x i hx _
    exact (h.t.mul h.H).comp hx
  · intro x i hx _
    exact ((UnaryFn.const 2).powMin h.indexBits hy).comp hx
  · intro x i a b hx hi ha hb
    exact bit_fp (h.comp hx) (mem_FP_comp hx hw) (mem_FP_comp hx hU)
      (hy.comp hx) hi ha hb
  · intro x i a _ hi _
    exact hi
  · intro x i a _ _ ha
    exact ha

-- uses: data_fp LocalProgram.write_fp ListReader.ready_fp ListReader.plan_fp
theorem output_fp (B : ℕ) (hw : w ∈ FP) (hU : U ∈ FP) (ht : UnaryFn t)
    (hH : UnaryFn H) (hy : UnaryFn y) :
    (fun z => output B (w z) (U z) (t z) (H z) (y z)) ∈ FP := by
  have hs := data_fp (plan_fp B false hw ht hH hy) hw hU hy
  exact (ready_fp hw).ite_mem_FP (LocalProgram.write_fp hs) (constFn_mem_FP _)

end
end SantaClaus.XorProgram
