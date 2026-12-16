import SantaClaus.Appendix.SlotWords

/-! Polynomial readers on encoded queries for the exchange program. -/
noncomputable section
namespace SantaClaus.ExchangeTree.Writer

open Complexity FairDivision.Optimization UniformLaxProgramFP RationalWordOpsFP
open scoped Classical

/-- Each reader comes with a total polynomial-time implementation. Its
specified value is promised only on the indicated family of queries. -/
def W {α : Type} (e : α → Word) (f : α → Word) : Prop :=
  ∃ g : Word → Word, g ∈ FP ∧ ∀ a, g (e a) = f a

def N {α : Type} (e : α → Word) (f : α → ℕ) : Prop :=
  ∃ g : Word → ℕ, UnaryFn g ∧ ∀ a, g (e a) = f a

def P {α : Type} (e : α → Word) (f : α → Prop) : Prop :=
  ∃ g : Word → Prop, FPPred g ∧ ∀ a, g (e a) ↔ f a

def Q {α : Type} (e : α → Word) (f : α → ℚ) : Prop := W e (fun a => ratBits (f a))

variable {α β : Type} {e : α → Word} {t : β → Word} {x y : α → Word}
  {n m : α → ℕ} {p q : α → Prop} {f g : α → ℚ}

theorem W.self (e : α → Word) : W e e := by
  exact ⟨id,id_mem_FP,fun _ => rfl⟩

theorem W.pull (hx : W e x) (l : β → α) (hl : W t fun b => e (l b)) :
    W t fun b => x (l b) := by
  obtain ⟨u,hu,eu⟩ := hx
  obtain ⟨v,hv,ev⟩ := hl
  exact ⟨u ∘ v,mem_FP_comp hv hu,
    fun b => by rw [Function.comp_apply,ev,eu]⟩

theorem N.pull (hn : N e n) (l : β → α) (hl : W t fun b => e (l b)) :
    N t fun b => n (l b) := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hl
  exact ⟨u ∘ v,hu.comp hv,
    fun b => by rw [Function.comp_apply,ev,eu]⟩

theorem W.field (hx : W e x) (hn : N e n) : W e fun a => fieldAt (x a) (n a) := by
  obtain ⟨u,hu,eu⟩ := hx
  obtain ⟨v,hv,ev⟩ := hn
  refine ⟨_,fieldAt_fp hu hv,?_⟩
  intro a
  simp only [eu,ev]

theorem W.length (hx : W e x) : N e fun a => (x a).length := by
  obtain ⟨u,hu,eu⟩ := hx
  refine ⟨_,UnaryFn.length hu,?_⟩
  intro a
  simp only [eu]

theorem W.bit (hx : W e x) : P e fun a => (x a)[0]?.getD false = true := by
  obtain ⟨u,hu,eu⟩ := hx
  refine ⟨_,FPPred.getBit hu (UnaryFn.const 0),?_⟩
  intro a
  simp only [eu]

theorem W.decode (hx : W e x) (hn : N e n) : N e fun a => cappedNat (x a) (n a) := by
  obtain ⟨u,hu,eu⟩ := hx
  obtain ⟨v,hv,ev⟩ := hn
  refine ⟨_,cappedNat_fp hu hv,?_⟩
  intro a
  simp only [eu,ev]

theorem W.congr (hx : W e x) (h : ∀ a, x a = y a) : W e y := by
  obtain ⟨u,hu,eu⟩ := hx
  exact ⟨u,hu,fun a => (eu a).trans (h a)⟩

theorem N.congr (hn : N e n) (h : ∀ a, n a = m a) : N e m := by
  obtain ⟨u,hu,eu⟩ := hn
  exact ⟨u,hu,fun a => (eu a).trans (h a)⟩

theorem P.congr (hp : P e p) (h : ∀ a, p a ↔ q a) : P e q := by
  obtain ⟨u,hu,eu⟩ := hp
  exact ⟨u,hu,fun a => (eu a).trans (h a)⟩

theorem Q.congr (hf : Q e f) (h : ∀ a, f a = g a) : Q e g := by
  exact W.congr hf (fun a => congrArg ratBits (h a))

theorem N.const (k : ℕ) : N e (fun _ => k) := by
  exact ⟨_,UnaryFn.const k,fun _ => rfl⟩

theorem N.add (hn : N e n) (hm : N e m) : N e fun a => n a + m a := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hm
  refine ⟨_,hu.add hv,?_⟩
  intro a
  simp only [eu,ev]

theorem N.sub (hn : N e n) (hm : N e m) : N e fun a => n a - m a := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hm
  refine ⟨_,hu.sub hv,?_⟩
  intro a
  simp only [eu,ev]

theorem N.mul (hn : N e n) (hm : N e m) : N e fun a => n a * m a := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hm
  refine ⟨_,hu.mul hv,?_⟩
  intro a
  simp only [eu,ev]

theorem N.div (hn : N e n) (hm : N e m) : N e fun a => n a / m a := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hm
  refine ⟨_,hu.div hv,?_⟩
  intro a
  simp only [eu,ev]

theorem N.mod (hn : N e n) (hm : N e m) : N e fun a => n a % m a := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hm
  refine ⟨_,hu.mod hv,?_⟩
  intro a
  simp only [eu,ev]

theorem N.eq (hn : N e n) (hm : N e m) : P e fun a => n a = m a := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hm
  refine ⟨_,FPPred.eq hu hv,?_⟩
  intro a
  simp only [eu,ev]

theorem N.lt (hn : N e n) (hm : N e m) : P e fun a => n a < m a := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hm
  refine ⟨_,FPPred.lt hu hv,?_⟩
  intro a
  simp only [eu,ev]

theorem P.and (hp : P e p) (hq : P e q) : P e fun a => p a ∧ q a := by
  obtain ⟨u,hu,eu⟩ := hp
  obtain ⟨v,hv,ev⟩ := hq
  refine ⟨_,hu.and hv,?_⟩
  intro a
  simp only [eu,ev]

theorem P.or (hp : P e p) (hq : P e q) : P e fun a => p a ∨ q a := by
  obtain ⟨u,hu,eu⟩ := hp
  obtain ⟨v,hv,ev⟩ := hq
  refine ⟨_,hu.or hv,?_⟩
  intro a
  simp only [eu,ev]

theorem P.not (hp : P e p) : P e fun a => ¬p a := by
  obtain ⟨u,hu,eu⟩ := hp
  refine ⟨_,hu.not,?_⟩
  intro a
  simp only [eu]

theorem Q.const (r : ℚ) : Q e (fun _ => r) := by
  exact ⟨_,constFn_mem_FP (ratBits r),fun _ => rfl⟩

theorem N.rat (hn : N e n) : Q e fun a => (n a : ℚ) := by
  obtain ⟨u,hu,eu⟩ := hn
  refine ⟨_,SlotWords.numeric_fp hu,?_⟩
  intro a
  simp only [eu,SlotWords.numeric_exact]

theorem Q.op (o : RationalWordOpsFP.Op) (hf : Q e f) (hg : Q e g) :
    Q e fun a => o.eval (f a) (g a) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  refine ⟨_,ratOp_fp o hu hv,?_⟩
  intro a
  simp only [eu,ev,ratOp_exact]

theorem Q.add (hf : Q e f) (hg : Q e g) : Q e fun a => f a + g a := by
  exact Q.op .add hf hg

theorem Q.sub (hf : Q e f) (hg : Q e g) : Q e fun a => f a - g a := by
  exact Q.op .sub hf hg

theorem Q.mul (hf : Q e f) (hg : Q e g) : Q e fun a => f a * g a := by
  exact Q.op .mul hf hg

theorem Q.le (hf : Q e f) (hg : Q e g) : P e fun a => f a ≤ g a := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  refine ⟨_,ratLE_fp hu hv,?_⟩
  intro a
  simp only [eu,ev,ratLE_exact]

theorem Q.lt (hf : Q e f) (hg : Q e g) : P e fun a => f a < g a := by
  exact (hg.le hf).not.congr fun _ => not_le

theorem P.choose [DecidablePred p] (hp : P e p) (hf : Q e f) (hg : Q e g) :
    Q e fun a => if p a then f a else g a := by
  obtain ⟨u,hu,eu⟩ := hp
  obtain ⟨v,hv,ev⟩ := hf
  obtain ⟨w,hw,ew⟩ := hg
  refine ⟨_,hu.ite_mem_FP hv hw,?_⟩
  intro a
  simp only [eu,ev,ew,apply_ite ratBits]

abbrev Index (k : α → ℕ) := Σ a, Fin (k a)

def ask (e : α → Word) (k : α → ℕ) (u : Index k) := child (e u.1) u.2.val

theorem ask_outer (e : α → Word) (k : α → ℕ) : W (ask e k) fun u => e u.1 := by
  exact ⟨_,Cobham.fstBlock_mem_FP,fun u => by simp [ask,child]⟩

theorem ask_inner (e : α → Word) (k : α → ℕ) : N (ask e k) fun u => u.2.val := by
  exact ⟨_,UnaryFn.index,fun u => by simp [ask,child]⟩

theorem N.sum (hn : N e n) (v : ∀ a, Fin (n a) → ℕ)
    (h : N (ask e n) fun u => v u.1 u.2) : N e fun a => ∑ i, v a i := by
  obtain ⟨k,hk,ek⟩ := hn
  obtain ⟨u,hu,eu⟩ := h
  refine ⟨_,hk.sum hu,?_⟩
  intro a
  rw [ek,←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => eu ⟨a,i⟩)

theorem Q.sum (hn : N e n) (v : ∀ a, Fin (n a) → ℚ)
    (h : Q (ask e n) fun u => v u.1 u.2) : Q e fun a => ∑ i, v a i := by
  obtain ⟨k,hk,ek⟩ := hn
  obtain ⟨u,hu,eu⟩ := h
  exact ⟨_,SlotWords.sumWords_fp hk hu,fun a =>
    SlotWords.sumWords_exact k u (e a) (v a) (ek a) (fun i => eu ⟨a,i⟩)⟩

theorem Q.select {d : ℕ} {k : α → Fin d} (hk : N e fun a => (k a).val)
    (v : α → Fin d → ℚ) (hv : ∀ j, Q e fun a => v a j) :
    Q e fun a => v a (k a) := by
  suffices hs : ∀ l : Finset (Fin d), ∃ y, Q e y ∧ ∀ a, k a ∈ l → y a = v a (k a) by
    obtain ⟨y,hy,he⟩ := hs Finset.univ
    exact hy.congr fun a => he a (Finset.mem_univ _)
  intro l
  induction l using Finset.induction_on with
  | empty => exact ⟨_,Q.const 0,by simp⟩
  | @insert j l _ ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨_,(hk.eq (N.const j.val)).choose (hv j) hy,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with h|h
    · simp [h]
    · split
      · rename_i e
        rw [Fin.ext e]
      · exact he a h

theorem P.indicator [DecidablePred p] (hp : P e p) : N e fun a => if p a then 1 else 0 := by
  obtain ⟨u,hu,eu⟩ := hp
  refine ⟨_,UnaryFn.ite hu (UnaryFn.const 1) (UnaryFn.const 0),?_⟩
  intro a
  simp only [eu]

theorem Q.fields (hf : Q e f) :
    ∃ u : Word → Word, u ∈ FP ∧ ∀ a, u (e a) = rat (f a) := by
  obtain ⟨u,hu,eu⟩ := hf
  exact ⟨_, mem_FP_comp hu rationalFields_fp,
    fun a => by rw [Function.comp_apply,eu,rationalFields_ratBits]⟩

theorem W.fst (h : W e x) : W e fun a => pairFst (x a) := by
  obtain ⟨u,hu,eu⟩ := h
  exact ⟨_, mem_FP_comp hu Cobham.fstBlock_mem_FP,
    fun a => by rw [Function.comp_apply,eu]⟩

theorem W.index (h : W e x) : N e fun a => (pairSnd (x a)).length := by
  obtain ⟨u,hu,eu⟩ := h
  exact ⟨_, UnaryFn.index.comp hu,
    fun a => by simp only [eu]⟩

theorem Q.split (hp : P e p)
    (hy : Q (fun a : {a // p a} => e a.1) (fun a => f a.1))
    (hn : Q (fun a : {a // ¬p a} => e a.1) (fun a => f a.1)) : Q e f := by
  obtain ⟨u,hu,eu⟩ := hp
  obtain ⟨v,hv,ev⟩ := hy
  obtain ⟨w,hw,ew⟩ := hn
  refine ⟨_,hu.ite_mem_FP hv hw,?_⟩
  intro a
  split
  · rename_i ha
    exact ev ⟨a,(eu a).mp ha⟩
  · rename_i ha
    exact ew ⟨a,mt (eu a).mpr ha⟩

theorem W.table (hn : N e n) (v : ∀ a, Fin (n a) → Word)
    (h : W (ask e n) fun u => v u.1 u.2) : W e fun a => tab (v a) := by
  obtain ⟨k,hk,ek⟩ := hn
  obtain ⟨u,hu,eu⟩ := h
  exact ⟨_,emit_fp hk (frame_fp hu),fun a =>
    emit_frames k u (e a) (v a) (ek a) (fun i => eu ⟨a,i⟩)⟩

theorem Q.pull (hf : Q e f) (l : β → α) (hl : W t fun b => e (l b)) :
    Q t fun b => f (l b) := by
  exact W.pull hf l hl

end SantaClaus.ExchangeTree.Writer
