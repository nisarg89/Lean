import SantaClaus.Hardness.CellNames
import SantaClaus.Hardness.ListReader
import SantaClaus.Hardness.DigitFP
import SantaClaus.Hardness.CliqueProgram

/-! Evaluate each signed carry equation using a bounded digit window and
unary arithmetic. The cells share index, digit and carry wire names. -/
noncomputable section
namespace SantaClaus.CellProgram
open Complexity LocalProgram ListReader ListCells DigitFP Finset

def value (sub : Bool) (w : Word) (i j : ℕ) :=
  if sub then readItem w i j else readEntry w i j

def term (p : ListPlan) (sub : Bool) (w u a : Word) (y i j r : ℕ) : ℤ :=
  if r < p.slots then
    if i+p.t*r < p.k then
      chunk (value sub w (i+p.t*r) (CellNames.read a p.q 0 i r y)) p.chunk j y
    else 0
  else if i = 0 then -chunk u p.chunk j y else 0

def reg (p : ListPlan) (a : Word) (y z i j : ℕ) : ℤ :=
  (CellNames.read a (p.chunk+1) z i j y : ℤ) - min p.base y

def accept (p : ListPlan) (sub : Bool) (w u a : Word) (y i j : ℕ) :=
  let d := reg p a y 1
  let c := reg p a y 2
  (i = 0 → d i j = 0) ∧ (i+1 = p.t → d (i+1) j = 0) ∧
  (j = 0 → c i j = 0) ∧ (j+1 = p.t → c i (j+1) = 0) ∧
  d i j + (∑ r ∈ range p.S, term p sub w u a y i j r) + c i j =
    d (i+1) j + (min p.base y : ℕ) * c i (j+1)

def tests (p : ListPlan) (sub : Bool) (w u : Word) (y : ℕ) : Tests where
  groups := p.t*p.t
  budget := p.H
  limit := y
  bound := CellNames.bound p.t p.slots p.q p.chunk
  present k v := CellNames.present p.slots p.q p.chunk (k/p.t) (k%p.t) v
  accept k a := accept p sub w u a y (k/p.t) (k%p.t)

section
variable {p : ListPlan} {f : Values} {u : ℤ} {w : Word} {sub : Bool} {y : ℕ}

def Exact (p : ListPlan) (sub : Bool) (w : Word) (f : Values) :=
  ∀ i < p.k, ∀ j, value sub w i j = Source.intWord (f i j)


-- uses: CellNames.read_eq CellNames.caps DigitFP.chunk_eq DigitFP.digit_neg
theorem term_eq (h : p.Valid) (hy : 2^p.H ≤ y) (hf : Exact p sub w f)
    (u : ℤ) (a : Word) (i j r : ℕ) :
    term p sub w (Source.intWord u) a y i j r = SignedChunks.digit p.base j
      (grouped p f u (pick p (CellNames.assign a)) i r) := by
  obtain ⟨hq,_,hb⟩ := CellNames.caps h hy
  rw [term,grouped,CellNames.read_eq _ _ _ _ _ _ hq]
  split_ifs with hr hk hi
  · rw [hf _ hk _,chunk_eq _ _ _ _ hb]
    rfl
  · simp [SignedChunks.digit]
  · rw [chunk_eq _ _ _ _ hb,digit_neg]
    rfl
  · simp [SignedChunks.digit]

-- uses: CellNames.read_eq CellNames.caps
theorem reg_eq (h : p.Valid) (hy : 2^p.H ≤ y) (a : Word) (z i j : ℕ) :
    reg p a y z i j = amount p (CellNames.assign a) z i j := by
  obtain ⟨_,hc,hb⟩ := CellNames.caps h hy
  rw [reg, CellNames.read_eq _ _ _ _ _ _ hc,min_eq_left hb]
  rfl

-- uses: term_eq reg_eq CellNames.caps CellNames.present_spec CellNames.name_inj ListCells.support_size
theorem fits (h : p.Valid) (hy : 2^p.H ≤ y) (hf : Exact p sub w f) (u : ℤ) :
    Fits (tests p sub w (Source.intWord u) y) (checks p f u) p.H CellNames.name := by
  refine ⟨rfl,rfl,hy,?_,CellNames.name_inj,?_,?_⟩
  · intro i
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (support_size h _ _)
  · intro i v
    exact CellNames.present_spec p (Nat.div_lt_of_lt_mul i.isLt) (Nat.mod_lt _ h.positive) v
  · intro k a _
    change accept p sub w (Source.intWord u) a y (k.val/p.t) (k.val%p.t) ↔
      check p f u (k.val/p.t) (k.val%p.t) (CellNames.assign a)
    simp only [accept,check,SignedChunks.Cell,SignedChunks.row,reg_eq h hy,term_eq h hy hf,
      min_eq_left (CellNames.caps h hy).2.2]

-- uses: fits LocalProgram.Fits.correct ListCells.gap
theorem correct (h : p.Valid) (hy : 2^p.H ≤ y) (he : Exact p sub w f)
    (hf : ∀ i < p.k, ∀ j < 2^p.q, (f i j).natAbs ≤ p.magnitude)
    (hu : u.natAbs ≤ p.magnitude) :
    let b := emit (tests p sub w (Source.intWord u) y)
    (b = [] ∧ ¬choices p f u) ∨ ∃ x : GapSource, b = gapBits x ∧ GapValid x ∧
      x.H = p.H ∧ x.d = 3 ∧ x.K = p.t*p.t ∧ (gapYes x ↔ choices p f u) := by
  exact (fits h hy he u).correct (gap h hf hu)

end
section
variable {P : Word → ListPlan} {w u a : Word → Word} {i j r y : Word → ℕ}

-- uses: ListReader.entry_fp ListReader.item_fp
theorem value_fp (sub : Bool) (hw : w ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun z => value sub (w z) (i z) (j z)) ∈ FP := by
  cases sub
  · exact entry_fp hw hi hj
  · exact item_fp hw hi hj

-- uses:
theorem zero_fp : Signed (fun _ => 0) := by
  exact ⟨_,_,UnaryFn.const 0,UnaryFn.const 0,fun _ => by simp⟩

-- uses: value_fp zero_fp CellNames.read_fp DigitFP.chunk_fp DigitFP.Signed.ite DigitFP.Signed.neg ListReader.Params.q ListReader.Params.slots ListReader.Params.chunk
theorem term_fp (h : Params P) (sub : Bool) (hw : w ∈ FP) (hu : u ∈ FP) (ha : a ∈ FP)
    (hy : UnaryFn y) (hi : UnaryFn i) (hj : UnaryFn j) (hr : UnaryFn r) :
    Signed (fun z => term (P z) sub (w z) (u z) (a z) (y z) (i z) (j z) (r z)) := by
  have pos := hi.add (h.t.mul hr)
  have addr := CellNames.read_fp ha h.q (UnaryFn.const 0) hi hr hy
  have item := chunk_fp (value_fp sub hw pos addr) h.chunk hj hy
  have target := chunk_fp hu h.chunk hj hy
  exact Signed.ite (FPPred.lt hr h.slots)
    (Signed.ite (FPPred.lt pos h.k) item zero_fp)
    (Signed.ite (FPPred.eq hi (UnaryFn.const 0)) target.neg zero_fp)

-- uses: CellNames.read_fp DigitFP.Signed.diff ListReader.Params.chunk
theorem reg_fp (h : Params P) (ha : a ∈ FP) (hy : UnaryFn y) (b : ℕ)
    (hi : UnaryFn i) (hj : UnaryFn j) : Signed (fun z => reg (P z) (a z) (y z) b (i z) (j z)) := by
  exact Signed.diff
    (CellNames.read_fp ha (h.chunk.add (UnaryFn.const 1)) (UnaryFn.const b) hi hj hy)
    ((UnaryFn.const 2).powMin h.chunk hy)

-- uses: term_fp reg_fp zero_fp DigitFP.Signed.sum DigitFP.Signed.eq DigitFP.Signed.add DigitFP.Signed.mul CliqueProgram.imp_fp ListReader.Params.comp ListReader.Params.S ListReader.Params.chunk
theorem accept_fp (h : Params P) (sub : Bool) (hw : w ∈ FP) (hu : u ∈ FP) (ha : a ∈ FP)
    (hy : UnaryFn y) (hi : UnaryFn i) (hj : UnaryFn j) :
    FPPred (fun z => accept (P z) sub (w z) (u z) (a z) (y z) (i z) (j z)) := by
  have f := Cobham.fstBlock_mem_FP
  have row := Signed.sum (a := fun z => term (P z) sub (w z) (u z) (a z) (y z) (i z) (j z))
    h.S (term_fp (h.comp f) sub (mem_FP_comp f hw) (mem_FP_comp f hu) (mem_FP_comp f ha)
      hy.lift hi.lift hj.lift UnaryFn.index)
  have si := hi.add (UnaryFn.const 1)
  have sj := hj.add (UnaryFn.const 1)
  have d := reg_fp h ha hy 1 hi hj
  have d' := reg_fp h ha hy 1 si hj
  have c := reg_fp h ha hy 2 hi hj
  have c' := reg_fp h ha hy 2 hi sj
  have base := (UnaryFn.const 2).powMin h.chunk hy
  have test := ((d.add row).add c).eq (d'.add (Signed.mul base c'))
  exact (CliqueProgram.imp_fp (FPPred.eq hi (UnaryFn.const 0)) (d.eq zero_fp)).and
    ((CliqueProgram.imp_fp (FPPred.eq si h.t) (d'.eq zero_fp)).and
      ((CliqueProgram.imp_fp (FPPred.eq hj (UnaryFn.const 0)) (c.eq zero_fp)).and
        ((CliqueProgram.imp_fp (FPPred.eq sj h.t) (c'.eq zero_fp)).and test)))

-- uses: accept_fp CellNames.present_fp CellNames.bound_fp ListReader.Params.comp ListReader.Params.q ListReader.Params.slots ListReader.Params.chunk
theorem tests_ready (h : Params P) (sub : Bool) (hw : w ∈ FP) (hu : u ∈ FP) (hy : UnaryFn y) :
    Ready (fun z => tests (P z) sub (w z) (u z) (y z)) := by
  refine ⟨h.t.mul h.t,h.H,hy,CellNames.bound_fp h.t h.slots h.q h.chunk,?_,?_⟩
  · intro q i v hq hi hv
    have k := h.comp hq
    exact CellNames.present_fp k.slots k.q k.chunk (hi.div k.t) (hi.mod k.t) hv
  · intro q i a hq hi ha
    have k := h.comp hq
    exact accept_fp k sub (mem_FP_comp hq hw) (mem_FP_comp hq hu) ha (hy.comp hq)
      (hi.div k.t) (hi.mod k.t)

end
end SantaClaus.CellProgram
