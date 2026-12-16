import SantaClaus.Hardness.GroupedSources
import SantaClaus.Hardness.Enumeration
import SantaClaus.Gap.ListData
import Algorithms.SC.FiniteFieldElimination

/-! Compile local Boolean tests into the equality lists. A support is ranked
once per group, so every test in the group reads the same local bit for
each variable. Candidate assignments and active ports use separate ranks. -/
noncomputable section
namespace SantaClaus.LocalProgram
open Complexity
open scoped Classical

def vector (n : ℕ) (f : ℕ → Bool) : Word := List.ofFn fun i : Fin n => f i.val
def atBit (b : Word) (i : ℕ) := b[i]?.getD false

-- uses:
theorem vector_bit (n : ℕ) (f : ℕ → Bool) {i : ℕ} (hi : i < n) :
    atBit (vector n f) i = f i := by
  rw [atBit, vector, List.getElem?_eq_getElem (by simpa), List.getElem_ofFn]
  rfl

-- uses:
theorem vector_fp {n : Word → ℕ} {f : Word → ℕ → Bool} (hn : UnaryFn n)
    (hf : FPPred (fun z => f (pairFst z) (pairSnd z).length = true)) :
    (fun z => vector (n z) (f z)) ∈ FP := by
  apply mem_FP_of_eq (flatMap_range_mem_FP hf.flag_mem_FP hn.mem_FP)
  intro w
  have de (x : Bool) : decide (x = true) = x := by cases x <;> rfl
  simp only [List.length_replicate, pairFst_pair, pairSnd_pair, de]
  have aux (l : List ℕ) : (l.flatMap fun i => [f w i]) = l.map (f w) := by
    induction l <;> simp_all only [List.flatMap_nil, List.map_nil, List.flatMap_cons,
      List.cons_append, List.nil_append, List.map_cons]
  rw [aux, vector]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]

def writeRow (d : ListData) (i : ℕ) :=
  pack [natBits (d.width i), natBits (d.count i),
    FFE.fields (d.count i) fun j => vector (d.width i) (d.bit i j),
    FFE.fields (d.width i) fun a => pack [natBits (d.otherList i a), natBits (d.otherPort i a)]]

def write (d : ListData) :=
  pack [natBits d.K, natBits d.H, natBits d.d, FFE.fields d.K (writeRow d)]

-- uses: FFE.fields_tab
theorem write_eq {d : ListData} {x : GapSource} (h : d.Fits x) :
    write d = gapBits x := by
  rw [write, h.lists, h.budget, h.mode, FFE.fields_tab, gapBits]
  have he (i : Fin x.K) : writeRow d i.val =
      pack [natBits (x.width i), natBits (x.count i),
        tab (fun j => List.ofFn (x.entry i j)),
        tab fun a => pack [natBits (x.mate ⟨i,a⟩).1.val, natBits (x.mate ⟨i,a⟩).2.val]] := by
    rw [writeRow, h.width i, h.count i, FFE.fields_tab, FFE.fields_tab]
    simp only [vector, h.bit, h.otherList, h.otherPort]
  simp only [he]

-- uses: vector_fp FFE.fields_fp frame_fp
theorem write_fp {d : Word → ListData} (h : ListData.Computable d) :
    (fun z => write (d z)) ∈ FP := by
  have row {q : Word → Word} {i : Word → ℕ} (hq : q ∈ FP) (hi : UnaryFn i) :
      (fun w => writeRow (d (q w)) (i w)) ∈ FP := by
    have width := h.width hq hi
    have count := h.count hq hi
    have hq' := mem_FP_comp Cobham.fstBlock_mem_FP hq
    have read := h.bit (mem_FP_comp Cobham.fstBlock_mem_FP hq') hi.lift.lift
      UnaryFn.index.lift UnaryFn.index
    have rows := FFE.fields_fp (f := fun w j =>
      vector ((d (q w)).width (i w)) ((d (q w)).bit (i w) j)) count
      (vector_fp (f := fun z => (d (q (pairFst z))).bit (i (pairFst z)) (pairSnd z).length)
        width.lift read)
    have port := FFE.fields_fp (f := fun w a =>
      pack [natBits ((d (q w)).otherList (i w) a), natBits ((d (q w)).otherPort (i w) a)])
      width (Cobham.appendFn_mem_FP
        (frame_fp (bits_mem_FP (h.otherList hq' hi.lift UnaryFn.index)))
        (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP (h.otherPort hq' hi.lift UnaryFn.index)))
          (constFn_mem_FP [])))
    exact Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP width))
      (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP count))
        (Cobham.appendFn_mem_FP (frame_fp rows)
          (Cobham.appendFn_mem_FP (frame_fp port) (constFn_mem_FP []))))
  have rows := FFE.fields_fp (f := fun w => writeRow (d w)) h.lists
    (row Cobham.fstBlock_mem_FP UnaryFn.index)
  exact Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP h.lists))
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP h.budget))
      (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP h.mode))
        (Cobham.appendFn_mem_FP (frame_fp rows) (constFn_mem_FP []))))

structure Tests where
  groups : ℕ
  budget : ℕ
  limit : ℕ
  bound : ℕ
  present : ℕ → ℕ → Prop
  accept : ℕ → Word → Prop

structure Ready (r : Word → Tests) : Prop where
  groups : UnaryFn (fun z => (r z).groups)
  budget : UnaryFn (fun z => (r z).budget)
  limit : UnaryFn (fun z => (r z).limit)
  bound : UnaryFn (fun z => (r z).bound)
  present : ∀ {q : Word → Word} {i u : Word → ℕ}, q ∈ FP → UnaryFn i → UnaryFn u →
    FPPred (fun z => (r (q z)).present (i z) (u z))
  accept : ∀ {q : Word → Word} {i : Word → ℕ} {a : Word → Word}, q ∈ FP → UnaryFn i → a ∈ FP →
    FPPred (fun z => (r (q z)).accept (i z) (a z))

variable {V : Type} {t H : ℕ} {F : LocalChecks V t} {f : V → ℕ}

structure Fits (r : Tests) (F : LocalChecks V t) (H : ℕ) (f : V → ℕ) : Prop where
  groups : r.groups = t
  budget : r.budget = H
  limit : 2^H ≤ r.limit
  small : ∀ i, (F.support i).card ≤ H
  injective : Function.Injective f
  present : ∀ (i : Fin t) u, u < r.bound ∧ r.present i.val u ↔
    ∃ x : F.support i, f x.val = u
  accept : ∀ (i : Fin t) (a : Word), a.length = r.bound →
    (r.accept i.val a ↔ F.accept i (fun x => atBit a (f x)))

variable (r : Tests)

def degree (i : ℕ) := Nat.count (r.present i) r.bound
def capacity (i : ℕ) := min (2^degree r i) r.limit
def expand (i j : ℕ) := vector r.bound fun u =>
  atBit (Nat.toBitsLE (degree r i) j) (Nat.count (r.present i) u)
def good (i j : ℕ) : Prop := r.accept i (expand r i j)

def adjacent (i j u : ℕ) : Prop :=
  i ≠ j ∧ ∀ k < r.groups, r.present k u → ¬(i < k ∧ k < j ∨ j < k ∧ k < i)

def active (i a : ℕ) : Prop :=
  let u := a / r.groups
  let j := a % r.groups
  r.present i u ∧ r.present j u ∧ adjacent r i j u

def addr (i a : ℕ) := Enumeration.select (active r i) (r.groups*r.bound) a
def pick (i j : ℕ) := Enumeration.select (good r i) (capacity r i) j

def data : ListData where
  K := r.groups
  H := r.budget
  d := 3
  width i := Nat.count (active r i) (r.groups*r.bound)
  count i := Nat.count (good r i) (capacity r i)
  bit i j a := atBit (expand r i (pick r i j)) (addr r i a / r.groups)
  otherList i a := addr r i a % r.groups
  otherPort i a :=
    Nat.count (active r (addr r i a % r.groups)) (i + r.groups * (addr r i a / r.groups))

def emit := if ∀ i < r.groups, 0 < (data r).count i then write (data r) else []

variable {r}

-- uses: Enumeration.enumerate
theorem Fits.support (h : Fits r F H f) (i : Fin t) :
    degree r i = Fintype.card (F.support i) ∧
    ∃ e : (F.support i) ≃ Fin (Fintype.card (F.support i)),
      ∀ x, (e x).val = Nat.count (r.present i.val) (f x.val) := by
  obtain ⟨hc,e,he,_⟩ := Enumeration.enumerate (fun x : F.support i => f x.val)
    (fun _ _ he => Subtype.ext (h.injective he)) (h.present i)
  exact ⟨hc,e,he⟩

-- uses:
theorem Fits.expand_iff (h : Fits r F H f) (i : Fin t) (j : ℕ) :
    good r i.val j ↔ F.accept i
      (fun x => atBit (expand r i.val j) (f x)) := by
  exact h.accept i _ (by simp [expand, vector])

-- uses: Fits.support Enumeration.enumerate Enumeration.decode_code Enumeration.code_decode
-- uses: Enumeration.code_lt Fits.expand_iff vector_bit
theorem Fits.choices (h : Fits r F H f) (i : Fin t) :
    (data r).count i.val = Fintype.card (F.Choice i) ∧
      ∃ e : F.Choice i ≃ Fin (Fintype.card (F.Choice i)),
        ∀ j (x : F.support i), atBit (expand r i.val (pick r i.val j.val)) (f x.val) =
          (e.symm j).val x := by
  obtain ⟨hd, e, he⟩ := h.support i
  have hlim : 2^degree r i.val ≤ r.limit := by
    have hs := h.small i
    rw [hd, Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by decide) hs).trans h.limit
  have cap : capacity r i.val = 2^Fintype.card (F.support i) :=
    (min_eq_left hlim).trans (congrArg (fun m => 2^m) hd)
  have val (j : ℕ) (x : F.support i) :
      atBit (expand r i.val j) (f x.val) = Enumeration.decode e j x := by
    have hx := ((h.present i _).mpr ⟨x,rfl⟩).1
    rw [expand, vector_bit _ _ hx, hd, ← he x]
    rfl
  have adj (j : ℕ) : good r i.val j ↔
      F.accept i (F.expand i (Enumeration.decode e j)) := by
    apply (h.expand_iff i j).trans
    apply F.locality
    intro x hx
    rw [LocalChecks.expand, dite_eq_left hx]
    exact val j ⟨x,hx⟩
  let enc (a : F.Choice i) := Enumeration.code e a.val
  have inj : Function.Injective enc := by
    intro a b heq
    have hab := congrArg (Enumeration.decode e) heq
    exact Subtype.ext (by simpa only [enc, Enumeration.decode_code] using hab)
  have range (j : ℕ) : j < capacity r i.val ∧ good r i.val j ↔ ∃ a, enc a = j := by
    rw [cap, adj]
    constructor
    · rintro ⟨hj,hg⟩
      exact ⟨⟨Enumeration.decode e j,hg⟩,Enumeration.code_decode e hj⟩
    · rintro ⟨a,rfl⟩
      exact ⟨Enumeration.code_lt e a.val, by simpa only [enc, Enumeration.decode_code] using a.property⟩
  obtain ⟨hc,q,_,hq⟩ := Enumeration.enumerate enc inj range
  refine ⟨hc,q,?_⟩
  intro j x
  rw [val, pick, hq]
  simp only [enc, Enumeration.decode_code]

def portCode (f : V → ℕ) (i : Fin t) (a : F.Port i) := a.val.2.val + t * f a.val.1.val

-- uses:
theorem Fits.member (h : Fits r F H f) (i : Fin t) (x : V) (hx : f x < r.bound) :
    r.present i.val (f x) ↔ x ∈ F.support i := by
  constructor
  · intro he
    obtain ⟨y,hy⟩ := (h.present i _).mp ⟨hx,he⟩
    exact h.injective hy ▸ y.property
  · intro hy
    exact ((h.present i _).mpr ⟨⟨x,hy⟩,rfl⟩).2

-- uses: Fits.member
theorem Fits.active_iff (h : Fits r F H f) (i : Fin t) (k : ℕ) :
    k < r.groups * r.bound ∧ active r i.val k ↔ ∃ a : F.Port i, portCode f i a = k := by
  have pos : 0 < t := i.pos
  have same (j : Fin t) (x : V) (hx : f x < r.bound) :
      adjacent r i.val j.val (f x) ↔ F.adjacent x i j := by
    rw [adjacent, h.groups, LocalChecks.adjacent]
    constructor
    · rintro ⟨ne,hk⟩
      exact ⟨fun he => ne (congrArg Fin.val he),fun k hm =>
        hk k.val k.isLt ((h.member k x hx).mpr hm)⟩
    · rintro ⟨ne,hk⟩
      exact ⟨fun he => ne (Fin.ext he),fun k hl hm =>
        hk ⟨k,hl⟩ ((h.member ⟨k,hl⟩ x hx).mp hm)⟩
  simp only [active,h.groups]
  constructor
  · rintro ⟨hk,hi,hj,ha⟩
    have hx := Nat.div_lt_of_lt_mul hk
    obtain ⟨x,he⟩ := (h.present i _).mp ⟨hx,hi⟩
    let j : Fin t := ⟨k % t,Nat.mod_lt k pos⟩
    rw [← he] at hx hj ha
    have hm := (h.member j x.val hx).mp hj
    have hadj := (same j x.val hx).mp ha
    refine ⟨⟨(x,j),hm,hadj⟩,?_⟩
    change k % t + t * f x.val = k
    rw [he, Nat.mod_add_div]
  · rintro ⟨a,rfl⟩
    let x := a.val.1
    let j := a.val.2
    have hb := (h.present i (f x.val)).mpr ⟨x,rfl⟩
    have hj := (h.member j x.val hb.1).mpr a.property.1
    have ha := (same j x.val hb.1).mpr a.property.2
    have he : portCode f i a = j.val + t * f x.val := rfl
    rw [he, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    refine ⟨?_,hb.2,hj,ha⟩
    have hle := Nat.mul_le_mul_left t hb.1
    rw [Nat.mul_succ] at hle
    omega

-- uses: Fits.active_iff Enumeration.enumerate
theorem Fits.ports (h : Fits r F H f) (i : Fin t) :
    (data r).width i.val = Fintype.card (F.Port i) ∧
      ∃ e : F.Port i ≃ Fin (Fintype.card (F.Port i)),
        (∀ a, (e a).val = Nat.count (active r i.val) (portCode f i a)) ∧
        ∀ j, addr r i.val j.val = portCode f i (e.symm j) := by
  have inj : Function.Injective (fun a : F.Port i => portCode f i a) := by
    intro a b he
    have hm := congrArg (· % t) he
    have hd := congrArg (· / t) he
    simp only [portCode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.val.2.isLt,
      Nat.mod_eq_of_lt b.val.2.isLt] at hm
    simp only [portCode, Nat.add_mul_div_left _ _ i.pos, Nat.div_eq_of_lt a.val.2.isLt,
      Nat.div_eq_of_lt b.val.2.isLt,Nat.zero_add] at hd
    exact Subtype.ext (Prod.ext (Subtype.ext (h.injective hd)) (Fin.ext hm))
  exact Enumeration.enumerate (fun a : F.Port i => portCode f i a) inj (h.active_iff i)

-- uses: Fits.choices Fits.ports LocalChecks.gap_mate
theorem Fits.materialize (h : Fits r F H f) :
    ∃ (choices : ∀ i, F.Choice i ≃ Fin (Fintype.card (F.Choice i)))
      (ports : ∀ i, F.Port i ≃ Fin (Fintype.card (F.Port i))),
      (data r).Fits (F.gap choices ports H) := by
  choose choices hc using fun i => (h.choices i).2
  choose ports hp ha using fun i => (h.ports i).2
  have var (i : Fin t) (a : F.Port i) :
      addr r i.val (ports i a).val / r.groups = f a.val.1.val := by
    rw [ha, (ports i).symm_apply_apply, h.groups, portCode,
      Nat.add_mul_div_left _ _ i.pos, Nat.div_eq_of_lt a.val.2.isLt, Nat.zero_add]
  have dest (i : Fin t) (a : F.Port i) :
      addr r i.val (ports i a).val % r.groups = a.val.2.val := by
    rw [ha, (ports i).symm_apply_apply, h.groups, portCode,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.val.2.isLt]
  refine ⟨choices,ports,h.groups,h.budget,rfl,
    fun i => (h.ports i).1, fun i => (h.choices i).1,?_,?_,?_⟩
  · intro i j a
    change Fin t at i
    change Fin (Fintype.card (F.Port i)) at a
    obtain ⟨p,rfl⟩ := (ports i).surjective a
    change atBit (expand r i.val (pick r i.val j.val)) (addr r i.val (ports i p).val / r.groups) =
      ((choices i).symm j).val ((ports i).symm (ports i p)).val.1
    rw [var, (ports i).symm_apply_apply]
    exact hc i j p.val.1
  · intro i a
    change Fin t at i
    change Fin (Fintype.card (F.Port i)) at a
    obtain ⟨p,rfl⟩ := (ports i).surjective a
    erw [F.gap_mate choices ports H i p]
    exact dest i p
  · intro i a
    change Fin t at i
    change Fin (Fintype.card (F.Port i)) at a
    obtain ⟨p,rfl⟩ := (ports i).surjective a
    erw [F.gap_mate choices ports H i p]
    change Nat.count (active r (addr r i.val (ports i p).val % r.groups))
      (i.val + r.groups * (addr r i.val (ports i p).val / r.groups)) =
      (ports p.val.2 (F.reversePort i p)).val
    rw [dest, var, hp, h.groups]
    rfl

-- uses: Fits.choices Fits.materialize write_eq
theorem Fits.correct (h : Fits r F H f) {P : Prop} (hc : LocalGapCorrect F H P) :
    (emit r = [] ∧ ¬P) ∨ ∃ x : GapSource, emit r = gapBits x ∧ GapValid x ∧
      x.H = H ∧ x.d = 3 ∧ x.K = t ∧ (gapYes x ↔ P) := by
  rcases hc with ⟨⟨i,hi⟩,hn⟩|⟨hne,hc⟩
  · have h0 := (h.choices i).1.trans (Fintype.card_eq_zero_iff.mpr hi)
    refine Or.inl ⟨ite_eq_right ?_,hn⟩
    intro hp
    have := hp i.val (h.groups.symm ▸ i.isLt)
    omega
  · obtain ⟨c,p,hd⟩ := h.materialize
    obtain ⟨hv,hk,hh,hm,hg⟩ := hc c p
    have hit : ∀ i < r.groups, 0 < (data r).count i := by
      intro j hj
      let i : Fin t := ⟨j,h.groups ▸ hj⟩
      exact ((h.choices i).1.symm ▸ Fintype.card_pos_iff.mpr (hne i))
    exact Or.inr ⟨_, (ite_eq_left hit).trans (write_eq hd), hv,hh,hm,hk,hg⟩

section
variable {R : Word → Tests} (h : Ready R)
  {q : Word → Word} {i j a : Word → ℕ}

include h

-- uses: Enumeration.count_fp
theorem Ready.degree_fp (hq : q ∈ FP) (hi : UnaryFn i) :
    UnaryFn (fun w => degree (R (q w)) (i w)) := by
  apply Enumeration.count_fp (p := fun w => (R (q w)).present (i w)) (h.bound.comp hq)
  intro z x hz hx
  exact h.present (mem_FP_comp hz hq) (hi.comp hz) hx

-- uses: Ready.degree_fp
theorem Ready.capacity_fp (hq : q ∈ FP) (hi : UnaryFn i) :
    UnaryFn (fun w => capacity (R (q w)) (i w)) := by
  exact (UnaryFn.const 2).powMin (h.degree_fp hq hi) (h.limit.comp hq)

-- uses: Ready.degree_fp Enumeration.count_fp vector_fp
theorem Ready.expand_fp (hq : q ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun w => expand (R (q w)) (i w) (j w)) ∈ FP := by
  have bits := toBitsLE_mem_FP (h.degree_fp hq hi) hj
  have q' := mem_FP_comp Cobham.fstBlock_mem_FP hq
  have rank := Enumeration.count_fp (p := fun z => (R (q (pairFst z))).present (i (pairFst z)))
    UnaryFn.index (by
      intro z v hz hv
      have he := h.present (mem_FP_comp hz q') (hi.lift.comp hz) hv
      exact he)
  have hbits := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP bits) rank
  exact vector_fp (f := fun w u => atBit (Nat.toBitsLE (degree (R (q w)) (i w)) (j w))
    (Nat.count ((R (q w)).present (i w)) u)) (h.bound.comp hq)
    hbits

-- uses: Ready.expand_fp
theorem Ready.good_fp (hq : q ∈ FP) (hi : UnaryFn i) :
    Enumeration.TestFP (fun w => good (R (q w)) (i w)) := by
  intro z v hz hv
  have he := h.expand_fp (mem_FP_comp hz hq) (hi.comp hz) hv
  exact h.accept (mem_FP_comp hz hq) (hi.comp hz) he

-- uses:
theorem Ready.active_fp (hq : q ∈ FP) (hi : UnaryFn i) :
    Enumeration.TestFP (fun w => active (R (q w)) (i w)) := by
  intro z a hz ha
  have hq' := mem_FP_comp hz hq
  have hk := h.groups.comp hq'
  have hu := ha.div hk
  have hj := ha.mod hk
  have hi' := hi.comp hz
  have step := (FPPred.lt hi'.lift UnaryFn.index).and (FPPred.lt UnaryFn.index hj.lift)
  have back := (FPPred.lt hj.lift UnaryFn.index).and (FPPred.lt UnaryFn.index hi'.lift)
  have mid := h.present (mem_FP_comp Cobham.fstBlock_mem_FP hq') UnaryFn.index hu.lift
  have no := FPPred.forall_lt hk (mid.and (step.or back)).not
  apply ((h.present hq' hi' hu).and ((h.present hq' hj hu).and
    ((FPPred.eq hi' hj).not.and no))).of_iff
  intro w
  simp only [active, adjacent, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate, not_and, ne_eq]

-- uses: Ready.good_fp Ready.active_fp Ready.capacity_fp Ready.expand_fp
-- uses: Enumeration.count_fp Enumeration.select_fp
theorem Ready.data_fp : ListData.Computable (fun w => data (R w)) := by
  have lim := h.groups.mul h.bound
  have addr_fp {q : Word → Word} {i a : Word → ℕ}
      (hq : q ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a) :
      UnaryFn (fun w => addr (R (q w)) (i w) (a w)) :=
    Enumeration.select_fp (lim.comp hq) ha (h.active_fp hq hi)
  refine ⟨h.groups,h.budget,UnaryFn.const 3,?_,?_,?_,?_,?_⟩
  · intro z i hz hi
    exact Enumeration.count_fp (lim.comp hz) (h.active_fp hz hi)
  · intro z i hz hi
    exact Enumeration.count_fp (h.capacity_fp hz hi) (h.good_fp hz hi)
  · intro z i j a hz hi hj ha
    have p := Enumeration.select_fp (p := fun w => good (R (z w)) (i w))
      (h.capacity_fp hz hi) hj (h.good_fp hz hi)
    have bits := h.expand_fp hz hi p
    exact FPPred.getBit bits ((addr_fp hz hi ha).div (h.groups.comp hz))
  · intro z i a hz hi ha
    exact (addr_fp hz hi ha).mod (h.groups.comp hz)
  · intro z i a hz hi ha
    have pos := addr_fp hz hi ha
    have k := h.groups.comp hz
    exact Enumeration.count_fp (hi.add (k.mul (pos.div k))) (h.active_fp hz (pos.mod k))

-- uses: Ready.data_fp write_fp
theorem Ready.emit_fp : (fun w => emit (R w)) ∈ FP := by
  have test := FPPred.forall_lt h.groups (FPPred.lt (UnaryFn.const 0)
    (h.data_fp.count Cobham.fstBlock_mem_FP UnaryFn.index))
  apply mem_FP_of_eq (test.ite_mem_FP (write_fp h.data_fp) (constFn_mem_FP []))
  intro w
  simp only [emit, pairFst_pair, pairSnd_pair, List.length_replicate]

end
end SantaClaus.LocalProgram
