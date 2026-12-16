import SantaClaus.Hardness.LocalProgram
import SantaClaus.Hardness.Exhaustive

/-! The ordinary and row-constrained Clique problems share a compiler.
Only the domain condition and the ordered-edge test differ. -/
noncomputable section
namespace SantaClaus.CliqueProgram
open Complexity LocalProgram
open scoped Classical

def upper (t k : ℕ) := k / t ≤ k % t
def block (t j : ℕ) := Enumeration.select (upper t) (t*t) j
def inside (t j i : ℕ) : Prop :=
  i % t = block t j / t ∨ i % t = block t j % t

def label (V : ℕ) (a : Word) (i x : ℕ) : Prop :=
  ∀ b < V.size, atBit a (b + V.size*i) = x.testBit b

structure Graph where
  V : ℕ
  k : ℕ
  allow : ℕ → ℕ → Prop
  edge : ℕ → ℕ → Prop

structure Readable (G : Word → Graph) : Prop where
  V : UnaryFn (fun z => (G z).V)
  k : UnaryFn (fun z => (G z).k)
  allow : ∀ {q : Word → Word} {i x : Word → ℕ}, q ∈ FP → UnaryFn i → UnaryFn x →
    FPPred (fun z => (G (q z)).allow (i z) (x z))
  edge : ∀ {q : Word → Word} {x y : Word → ℕ}, q ∈ FP → UnaryFn x → UnaryFn y →
    FPPred (fun z => (G (q z)).edge (x z) (y z))


def point (V : ℕ) (a : Word) (i : ℕ) :=
  ∑ x ∈ Finset.range V, if label V a i x then x else 0

def tests (G : Graph) (t H y : ℕ) : Tests where
  groups := Nat.count (upper t) (t*t)
  budget := H
  limit := y
  bound := G.k * G.V.size
  present j u := inside t j (u / G.V.size)
  accept j a :=
    let x := point G.V a
    (∀ i < G.k, inside t j i →
      x i < G.V ∧ label G.V a i (x i) ∧ G.allow i (x i)) ∧
    ∀ i < G.k, ∀ l < G.k, inside t j i ∧ inside t j l ∧ i ≠ l →
      x i ≠ x l ∧ G.edge (x i) (x l)

def rel (k V : ℕ) (A : ℕ → ℕ → Prop) (E : ℕ → ℕ → Prop) : CliqueRules k V :=
  ⟨fun i x => A i.val x.val, fun x y => E x.val y.val⟩

def graph (grid : Bool) (k V : ℕ) (b : Word) : Graph where
  k := k
  V := V
  allow i x := if grid then x / k = i else True
  edge x y := if grid then atBit (fieldAt b x) y = true
    else x < y → atBit (fieldAt b x) y = true

def matrix {V : ℕ} (e : Fin V → Fin V → Bool) := tab fun i => List.ofFn (e i)

def output (grid : Bool) (k V : ℕ) (b : Word) (t H y : ℕ) :=
  emit (tests (graph grid k V b) t H y)

variable {k V t H y : ℕ}

-- uses: Enumeration.enumerate
theorem blocks (ht : 1 ≤ t) :
    Nat.count (upper t) (t*t) = Fintype.card (BlockPair t) ∧
    ∃ e : Fin (Fintype.card (BlockPair t)) ≃ BlockPair t,
      ∀ j, ∀ i : Fin k, inside t j.val i.val ↔ i ∈ pairedBlock k (e j) := by
  let f (p : BlockPair t) := (finProdFinEquiv p.val).val
  have fst (p : BlockPair t) : f p / t = p.val.1.val := by
    rw [show f p = _ from finProdFinEquiv_apply_val p.val, Nat.add_mul_div_left _ _ ht,
      Nat.div_eq_of_lt p.val.2.isLt, zero_add]
  have snd (p : BlockPair t) : f p % t = p.val.2.val := by
    rw [show f p = _ from finProdFinEquiv_apply_val p.val, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt p.val.2.isLt]
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (finProdFinEquiv.injective (Fin.ext h))
  have hr (x : ℕ) : x < t*t ∧ upper t x ↔ ∃ p, f p = x := by
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨⟨(⟨_, Nat.div_lt_of_lt_mul hx⟩, ⟨_, Nat.mod_lt x ht⟩), h⟩, Nat.mod_add_div x t⟩
    · rintro ⟨p,rfl⟩
      refine ⟨(finProdFinEquiv p.val).isLt, ?_⟩
      rw [upper, fst, snd]
      exact p.property
  obtain ⟨hc,e,_,h⟩ := Enumeration.enumerate f hf hr
  refine ⟨hc,e.symm,?_⟩
  intro j i
  simp only [inside,block,h,fst,snd,pairedBlock,blockIndices,Finset.mem_union,
    Finset.mem_filter,Finset.mem_univ,true_and]

-- uses: vertexLabel_injective
theorem point_eq {a : Word} {i : ℕ} {x : Fin V} (h : label V a i x.val) :
    point V a i = x.val := by
  unfold point
  rw [Finset.sum_eq_single_of_mem x.val (Finset.mem_range.mpr x.isLt)]
  · exact ite_eq_left h
  · intro z hz hne
    apply ite_eq_right
    intro h'
    apply hne
    let z' : Fin V := ⟨z, Finset.mem_range.mp hz⟩
    have : z' = x := by
      apply vertexLabel_injective
      funext b
      exact (h' b.val b.isLt).symm.trans (h b.val b.isLt)
    exact congrArg Fin.val this

-- uses: point_eq
theorem accepts (G : Graph) (hV : 1 ≤ G.V)
    (e : Fin (Fintype.card (BlockPair t)) ≃ BlockPair t)
    (he : ∀ j, ∀ i : Fin G.k, inside t j.val i.val ↔ i ∈ pairedBlock G.k (e j))
    (j : Fin (Fintype.card (BlockPair t))) (a : Word) :
    (tests G t H y).accept j.val a ↔
      ((rel G.k G.V G.allow G.edge).groups e).accept j
        (fun p => atBit a (finProdFinEquiv p).val) := by
  let S := pairedBlock G.k (e j)
  let x := point G.V a
  constructor
  · rintro ⟨hd,hp⟩
    have h (i : Fin G.k) (hi : i ∈ S) :
        x i.val < G.V ∧ label G.V a i.val (x i.val) ∧ G.allow i.val (x i.val) :=
      hd i.val i.isLt ((he j i).mpr hi)
    let f (i : Fin G.k) : Fin G.V :=
      if hi : i ∈ S then ⟨_,(h i hi).1⟩ else ⟨0,hV⟩
    have eq (i : Fin G.k) (hi : i ∈ S) : (f i).val = x i.val := by
      simp only [f,dite_eq_left hi]
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro i hi
      change G.allow i.val (f i).val
      rw [eq i hi]
      exact (h i hi).2.2
    · intro i hi l hl hil
      change f i ≠ f l ∧ G.edge (f i).val (f l).val
      have pair : x i.val ≠ x l.val ∧ G.edge (x i.val) (x l.val) :=
        hp i.val i.isLt l.val l.isLt ⟨(he j i).mpr hi, (he j l).mpr hl,
          fun e => hil (Fin.ext e)⟩
      rw [eq i hi,eq l hl]
      exact ⟨fun eq' => pair.1 ((eq i hi).symm.trans
        ((congrArg Fin.val eq').trans (eq l hl))),pair.2⟩
    · intro i hi b
      change atBit a (b.val + G.V.size * i.val) = (f i).val.testBit b.val
      rw [eq i hi]
      exact (h i hi).2.1 b.val b.isLt
  · rintro ⟨f,⟨hd,hp⟩,hb⟩
    have hl (i : Fin G.k) (hi : i ∈ S) : label G.V a i.val (f i).val :=
      fun b h => hb i hi ⟨b,h⟩
    constructor
    · intro i hi hin
      let u : Fin G.k := ⟨i,hi⟩
      have hu := (he j u).mp hin
      have eq : point G.V a i = (f u).val := point_eq (hl u hu)
      rw [eq]
      exact ⟨(f u).isLt, hl u hu, hd u hu⟩
    · rintro i hi l hl' ⟨hin,hin',hne⟩
      let u : Fin G.k := ⟨i,hi⟩
      let v : Fin G.k := ⟨l,hl'⟩
      have hu := (he j u).mp hin
      have hv := (he j v).mp hin'
      have eq : point G.V a i = (f u).val := point_eq (hl u hu)
      have eq' : point G.V a l = (f v).val := point_eq (hl v hv)
      have pair := hp u hu v hv (fun hh => hne (congrArg Fin.val hh))
      rw [eq,eq']
      exact ⟨fun hh => pair.1 (Fin.ext hh),pair.2⟩

-- uses: blocks accepts CliqueRules.groups_size
theorem tests_fit (G : Graph) (hV : 1 ≤ G.V) (ht : 1 ≤ t) (htk : t ≤ G.k)
    (hb : 8*G.k*G.V.size ≤ H*t) (hy : 2^H ≤ y) :
    ∃ e : Fin (Fintype.card (BlockPair t)) ≃ BlockPair t,
      Fits (tests G t H y) ((rel G.k G.V G.allow G.edge).groups e) H
        (fun p => (finProdFinEquiv p).val) := by
  obtain ⟨hc,e,he⟩ := blocks (k := G.k) ht
  let R := rel G.k G.V G.allow G.edge
  refine ⟨e, hc, rfl, hy, ?_, ?_, ?_, fun j a _ => accepts G hV e he j a⟩
  · intro j
    change ((R.groups e).support j).card ≤ H
    have := R.groups_size e ht htk hb j
    omega
  · exact fun _ _ h => finProdFinEquiv.injective (Fin.ext h)
  · intro j u
    have hs : 0 < G.V.size := Nat.size_pos.mpr hV
    constructor
    · rintro ⟨hu,h⟩
      let i : Fin G.k := ⟨u / G.V.size, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let b : Fin G.V.size := ⟨_, Nat.mod_lt u hs⟩
      have hp := (he j i).mp h
      exact ⟨⟨(i,b), Finset.mem_product.mpr ⟨hp, Finset.mem_univ b⟩⟩,
        Nat.mod_add_div u G.V.size⟩
    · rintro ⟨⟨⟨i,b⟩,hm⟩,rfl⟩
      refine ⟨(finProdFinEquiv (i,b)).isLt, ?_⟩
      change inside t j.val ((b.val + G.V.size*i.val)/G.V.size)
      rw [Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt b.isLt,zero_add]
      exact (he j i).mpr (Finset.mem_product.mp hm).1

-- uses: fieldAt_tab
theorem matrix_bit (e : Fin V → Fin V → Bool) (x y : Fin V) :
    atBit (fieldAt (matrix e) x.val) y.val = e x y := by
  rw [matrix, fieldAt_tab, atBit, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

-- uses: matrix_bit
theorem ordinary_rel (g : CliqueInput) :
    let G := graph false g.k g.V (matrix g.edge)
    rel G.k G.V G.allow G.edge = ordinaryRules g := by
  suffices (fun x y : Fin g.V => x.val < y.val → atBit (fieldAt (matrix g.edge)
      x.val) y.val = true) = (fun x y : Fin g.V => x < y → g.edge x y = true) by
    exact congrArg (CliqueRules.mk (fun (_ : Fin g.k) (_ : Fin g.V) => True)) this
  funext x y
  rw [matrix_bit]
  rfl

-- uses: matrix_bit
theorem grid_rel (e : Fin (k*k) → Fin (k*k) → Bool) :
    let G := graph true k (k*k) (matrix e)
    rel G.k G.V G.allow G.edge = rowRules k e := by
  suffices (fun x y : Fin (k*k) => atBit (fieldAt (matrix e) x.val) y.val = true) =
      (fun x y : Fin (k*k) => e x y = true) by
    exact congrArg (CliqueRules.mk (fun (i : Fin k) (x : Fin (k*k)) => x.val/k = i.val)) this
  funext x y
  rw [matrix_bit]

def Correct (w : Word) (P : Prop) (t H : ℕ) :=
  (w = [] ∧ ¬P) ∨ ∃ x : GapSource, w = gapBits x ∧ GapValid x ∧
    x.H = H ∧ x.d = 3 ∧ x.K ≤ t^2 ∧ (gapYes x ↔ P)

-- uses: tests_fit vertexLabels_budget ordinary_rel cliqueGroupedGap LocalProgram.Fits.correct
theorem ordinary_spec (g : CliqueInput) (ht : 1 ≤ t) (htk : t ≤ g.k) (hk : g.k ≤ g.V)
    (hH : 1 ≤ H) (hb : 8 * ((Source.clique g).x / t) ≤ H) (hy : 2^H ≤ y) :
    Correct (output false g.k g.V (matrix g.edge) t H y) (IsCliqueYes g) t H := by
  have hv := (ht.trans htk).trans hk
  have hb' := vertexLabels_budget (k := g.k) (H := H) ht hv (by
    simpa only [Source.x, Source.k, Source.V, max_eq_right hv] using hb)
  obtain ⟨e,hf⟩ := tests_fit (graph false g.k g.V (matrix g.edge)) hv ht htk hb' hy
  have he := ordinary_rel g
  dsimp only at he
  rw [he] at hf
  obtain ⟨_,hc,hs⟩ := cliqueGroupedGap g ht htk hk hH hb e
  rcases hf.correct hs with h | ⟨x,hw,hv,hh,hd,hk,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨x,hw,hv,hh,hd,hk.le.trans hc,he⟩

-- uses: tests_fit vertexLabels_budget grid_rel gridGroupedGap LocalProgram.Fits.correct
theorem grid_spec (e : Fin (k*k) → Fin (k*k) → Bool) (ht : 1 ≤ t) (htk : t ≤ k)
    (hH : 1 ≤ H) (hb : 8 * ((Source.grid k e).x / t) ≤ H) (hy : 2^H ≤ y) :
    Correct (output true k (k*k) (matrix e) t H y) (Source.grid k e).yes t H := by
  have hv : 1 ≤ k*k := Nat.mul_pos (ht.trans htk) (ht.trans htk)
  have hb' := vertexLabels_budget (k := k) (H := H) ht hv hb
  obtain ⟨e',hf⟩ := tests_fit (graph true k (k*k) (matrix e)) hv ht htk hb' hy
  have he := grid_rel e
  dsimp only at he
  rw [he] at hf
  obtain ⟨_,hc,hs⟩ := gridGroupedGap k e ht htk hH hb e'
  rcases hf.correct hs with h | ⟨x,hw,hv,hh,hd,hk,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨x,hw,hv,hh,hd,hk.le.trans hc,he⟩

section
variable {n t H y k V i j x : Word → ℕ} {a b : Word → Word}

-- uses:
theorem imp_fp {p q : Word → Prop} (hp : FPPred p) (hq : FPPred q) :
    FPPred (fun w => p w → q w) := by
  apply (hp.not.or hq).of_iff
  intro w
  tauto

-- uses: Enumeration.select_fp
theorem inside_fp (ht : UnaryFn t) (hj : UnaryFn j) (hi : UnaryFn i) :
    FPPred (fun w => inside (t w) (j w) (i w)) := by
  have p : Enumeration.TestFP (fun w => upper (t w)) :=
    fun hz hu => FPPred.le (hu.div (ht.comp hz)) (hu.mod (ht.comp hz))
  have b := Enumeration.select_fp (p := fun w => upper (t w)) (ht.mul ht) hj p
  exact (FPPred.eq (hi.mod ht) (b.div ht)).or (FPPred.eq (hi.mod ht) (b.mod ht))

-- uses: Exhaustive.equal_fp
theorem label_fp (hv : UnaryFn V) (ha : a ∈ FP) (hi : UnaryFn i) (hx : UnaryFn x) :
    FPPred (fun w => label (V w) (a w) (i w) (x w)) := by
  have bit := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP ha)
    (UnaryFn.index.add (hv.size.lift.mul hi.lift))
  have test := FPPred.getBit (bits_mem_FP hx.lift) UnaryFn.index
  apply (FPPred.forall_lt hv.size (Exhaustive.equal_fp bit test)).of_iff
  intro z
  simp only [label,atBit,Nat.testBit_eq_inth,List.getI_eq_getElem?_getD,Function.comp_apply,
    pairFst_pair,pairSnd_pair,List.length_replicate]
  rfl

-- uses: label_fp
theorem point_fp (hv : UnaryFn V) (ha : a ∈ FP) (hi : UnaryFn i) :
    UnaryFn (fun w => point (V w) (a w) (i w)) := by
  have test := label_fp hv.lift (mem_FP_comp Cobham.fstBlock_mem_FP ha) hi.lift UnaryFn.index
  apply (hv.sum (UnaryFn.ite test UnaryFn.index (UnaryFn.const 0))).of_eq
  intro w
  simp only [point, Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

-- uses: imp_fp fieldAt_fp
theorem graph_fp (grid : Bool) (hk : UnaryFn k) (hv : UnaryFn V) (hb : b ∈ FP) :
    Readable (fun w => graph grid (k w) (V w) (b w)) := by
  refine ⟨hv,hk,?_,?_⟩
  · intro q i x hq hi hx
    cases grid
    · exact FPPred.const True
    · exact FPPred.eq (hx.div (hk.comp hq)) hi
  · intro q x y hq hx hy
    have bit := FPPred.getBit (fieldAt_fp (mem_FP_comp hq hb) hx) hy
    cases grid
    · exact imp_fp (FPPred.lt hx hy) bit
    · exact bit

-- uses: inside_fp point_fp imp_fp label_fp Enumeration.count_fp
theorem tests_ready {G : Word → Graph} (h : Readable G)
    (ht : UnaryFn t) (hH : UnaryFn H) (hy : UnaryFn y) :
    Ready (fun w => tests (G w) (t w) (H w) (y w)) := by
  have p : Enumeration.TestFP (fun w => upper (t w)) :=
    fun hz hu => FPPred.le (hu.div (ht.comp hz)) (hu.mod (ht.comp hz))
  refine ⟨Enumeration.count_fp (p := fun w => upper (t w)) (ht.mul ht) p,
    hH,hy,h.k.mul h.V.size,?_,?_⟩
  · intro q i u hq hi hu
    exact inside_fp (ht.comp hq) hi (hu.div (h.V.size.comp hq))
  · intro q j a hq hj ha
    have q' := mem_FP_comp Cobham.fstBlock_mem_FP hq
    have a' := mem_FP_comp Cobham.fstBlock_mem_FP ha
    have v := h.V.comp q'
    have k := h.k.comp hq
    have x := point_fp v a' UnaryFn.index
    have inside1 := inside_fp (ht.comp q') hj.lift UnaryFn.index
    have dom := (FPPred.lt x v).and
      ((label_fp v a' UnaryFn.index x).and (h.allow q' UnaryFn.index x))
    have first := FPPred.forall_lt k (imp_fp inside1 dom)
    have q'' := mem_FP_comp Cobham.fstBlock_mem_FP q'
    have a'' := mem_FP_comp Cobham.fstBlock_mem_FP a'
    have x' := point_fp (h.V.comp q'') a'' UnaryFn.index
    have in1 := inside_fp (ht.comp q'') hj.lift.lift UnaryFn.index.lift
    have in2 := inside_fp (ht.comp q'') hj.lift.lift UnaryFn.index
    have ne := (FPPred.eq UnaryFn.index.lift UnaryFn.index).not
    have adj := (FPPred.eq x.lift x').not.and (h.edge q'' x.lift x')
    have second := FPPred.forall_lt k (FPPred.forall_lt k.lift
      (imp_fp (in1.and (in2.and ne)) adj))
    apply (first.and second).of_iff
    intro w
    simp only [tests,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

-- uses: tests_ready graph_fp LocalProgram.Ready.emit_fp
theorem output_fp (grid : Bool) (hk : UnaryFn k) (hv : UnaryFn V) (hb : b ∈ FP)
    (ht : UnaryFn t) (hH : UnaryFn H) (hy : UnaryFn y) :
    (fun w => output grid (k w) (V w) (b w) (t w) (H w) (y w)) ∈ FP := by
  exact (tests_ready (graph_fp grid hk hv hb) ht hH hy).emit_fp

end
end SantaClaus.CliqueProgram
