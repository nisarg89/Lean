import SantaClaus.Hardness.TrialRun

/-! Partial answers when an approximation bound has no computable threshold. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity
open scoped Classical

structure Question where
  I : Inst
  A : ℕ
  yes : Prop
  valid : Restricted I
  enough : I.n ≤ I.m
  pos : 1 ≤ A
  le : A ≤ I.n
  good : yes → opt I = 1
  bad : ¬yes → opt I < 1 / (A:ℚ)

def Question.word (q : Question) := pack [encode q.I,natBits q.A]

def Reliable (α : ℕ → ℝ) (both : Bool) (q : Question) (w : Word) :=
  (w = [] ∨ w = [decide q.yes]) ∧
    (2*α q.I.n ≤ q.A → q.yes ∨ both = true → w = [decide q.yes])

def Probe (α : ℕ → ℝ) (both : Bool) := Poly Question.word (Reliable α both)

def Evidence (α : ℕ → ℝ) (both : Bool) := Poly Question.word fun q w =>
  (w ≠ [] → q.yes → α q.I.n ≤ q.A) ∧
    (both = true → 2*α q.I.n ≤ q.A → ¬q.yes → w ≠ [])

theorem field_call {X : Type} {enc f : X → Word} {post : X → Word → Prop}
    (h : Poly f post) {extract : Word → Word} (hf : extract ∈ FP)
    (hw : ∀ x, extract (enc x) = f x) : Poly enc post := by
  have h₀ : Poly enc (fun x y => y = f x) := poly_of_fp hf hw
  apply h₀.bind
  have e : (fun z : {p : X × Word // p.2 = f p.1} => z.val.2) =
      (fun z => f z.val.1) := funext (fun z => z.property)
  rw [e]
  exact h.pull _

theorem parallel {X : Type} {enc : X → Word} {p q : X → Word → Prop}
    (h : Poly enc p) (k : Poly enc q) : Poly enc (fun x z =>
      ∃ w v, z = frame w ++ v ∧ p x w ∧ q x v) := by
  apply h.retain.bind
  let Y := {z : X × Word // ∃ w, z.2 = frame (enc z.1) ++ w ∧ p z.1 w}
  have hy : Poly (fun z : Y => z.val.2) (fun z => q z.val.1) := by
    apply field_call (k.pull (fun z : Y => z.val.1)) frameBody_fp
    intro z
    obtain ⟨w,hw,_⟩ := z.property
    rw [hw,(frame_split _ _).1]
  apply hy.retain.bind
  apply poly_of_fp (Cobham.appendFn_mem_FP
    (frame_fp (mem_FP_comp frameBody_fp frameRest_fp)) frameRest_fp)
  intro z
  obtain ⟨w,hw,hp⟩ := z.val.1.property
  obtain ⟨v,hv,hq⟩ := z.property
  exact ⟨w,v,by simp only [hv,hw,Function.comp_apply,(frame_split _ _).1,
    (frame_split _ _).2],hp,hq⟩

variable {α : ℕ → ℝ} {both : Bool}

theorem Question.accept (q : Question) (a : Alloc q.I)
    (ha : (opt q.I:ℝ) ≤ α q.I.n * (score q.I a:ℝ)) (hf : Factor α) :
    (1/(q.A:ℚ) ≤ score q.I a → q.yes) ∧
    (q.yes → α q.I.n ≤ q.A → 1/(q.A:ℚ) ≤ score q.I a) := by
  constructor
  · intro h
    by_contra hn
    exact (q.bad hn).not_ge (h.trans (Finset.le_sup' (score q.I) (Finset.mem_univ a)))
  intro hy hu
  have h : (1:ℝ) ≤ α q.I.n*(score q.I a:ℝ) := by simpa [q.good hy] using ha
  have h₁ := hf q.I.n q.I.hn
  have h₂ : 0 < (score q.I a:ℝ) := by
    by_contra! h₀
    exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h₁) h₀).not_gt
      (zero_lt_one.trans_le h)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  rw [div_le_iff₀ (by exact_mod_cast q.pos : (0:ℝ) < q.A),mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right hu h₂.le)

theorem basic_evidence (α : ℕ → ℝ) : Evidence α false := by
  exact poly_of_fp (constFn_mem_FP []) (fun _ => ⟨fun h => (h rfl).elim,by simp⟩)

theorem probe (chk : Check) (ha : Approx .agents α) (ev : Evidence α both) :
    Probe α both := by
  obtain ⟨α₁,alg⟩ := ha
  obtain ⟨f,hf,htest⟩ := chk
  let X (q : Question) : {I : Inst // Restricted I} := ⟨q.I,q.valid⟩
  have hx (q : Question) : fieldAt q.word 0 = encode (X q).val :=
    fieldAt_pack _ 0 (by simp)
  have hh := (field_call (alg.pull X) (fieldAt_fp id_mem_FP (UnaryFn.const 0)) hx).retain
  have vote : Poly Question.word (fun q w =>
      (w ≠ [] → q.yes) ∧ (q.yes → α q.I.n ≤ q.A → w ≠ [])) := by
    apply hh.bind
    apply poly_of_fp ((FPPred.getBit hf (UnaryFn.const 0)).ite_mem_FP
      (constFn_mem_FP [true]) (constFn_mem_FP []))
    intro z
    let q := z.val.1
    obtain ⟨w,hw,a,rfl,ha⟩ := z.property
    have ht := htest q.I q.A a q.pos q.le q.valid q.enough
    have hv := q.accept (α := α) a ha α₁
    rw [hw]
    change ((if (f (frame q.word ++ out q.I a))[0]?.getD false then [true] else []) ≠ [] → q.yes)
      ∧ (q.yes → α q.I.n ≤ q.A →
        (if (f (frame q.word ++ out q.I a))[0]?.getD false then [true] else []) ≠ [])
    simp only [Question.word,ht,List.getElem?_cons_zero,Option.getD_some,decide_eq_true_eq]
    split
    · exact ⟨fun _ => hv.1 (by assumption),by simp⟩
    · rename_i hn
      exact ⟨fun h => (h rfl).elim,fun hyes hu => (hn (hv.2 hyes hu)).elim⟩
  apply (parallel vote ev).bind
  have p₁ := FPPred.eq (UnaryFn.length frameBody_fp) (UnaryFn.const 0)
  have p₂ := FPPred.eq (UnaryFn.length frameRest_fp) (UnaryFn.const 0)
  apply poly_of_fp (p₁.ite_mem_FP (p₂.ite_mem_FP (constFn_mem_FP []) (constFn_mem_FP [false]))
    (constFn_mem_FP [true]))
  intro z
  obtain ⟨w,v,hz,⟨hw,hw'⟩,hv,hv'⟩ := z.property
  rw [hz]
  simp only [Reliable,(frame_split _ _).1,(frame_split _ _).2,List.length_eq_zero_iff]
  by_cases h : w = []
  · rw [if_pos h]
    by_cases g : v = []
    · rw [if_pos g]
      refine ⟨.inl rfl,?_⟩
      intro hm hy
      have hα := α₁ z.val.1.I.n z.val.1.I.hn
      have hn : ¬z.val.1.yes := fun ht => hw' ht (by linarith) h
      exact (hv' (hy.resolve_left hn) hm hn g).elim
    · have hn : ¬z.val.1.yes := fun ht => hw' ht (hv g ht) h
      simp [g,hn]
  · simp [h,hw h]

end SantaClaus.Trial
