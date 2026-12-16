import SantaClaus.Hardness.GroupingRun
import SantaClaus.Hardness.ScanControl
import Algorithms.SC.Poly

/-! A uniform polynomial-time postprocessor for grouped reductions. The empty
word certifies rejection. For other words the approximation algorithm receives
the instance alone, and the verifier receives both the threshold and the output. -/
noncomputable section
namespace SantaClaus.GroupDecision
open Complexity
open scoped Classical

def Verifier : Prop :=
  ∃ f : Word → Word, f ∈ FP ∧ ∀ (I : Inst) (A : ℕ) (a : Alloc I),
    1 ≤ A → A ≤ I.n → Restricted I → I.n ≤ I.m →
    f (frame (pack [encode I,natBits A]) ++ out I a) = [decide (1 / (A : ℚ) ≤ score I a)]

def Answer (P : Prop) (w : Word) := ∃ b : Bool, w = [b] ∧ (b = true ↔ P)

def Testable (u : SizeMode) (α : ℕ → ℝ) (P : Prop) (w : Word) :=
  (w = [] ∧ ¬P) ∨ ∃ I : Inst, ∃ A : ℕ,
    w = pack [encode I,natBits A] ∧ Restricted I ∧ I.n ≤ I.m ∧ 1 ≤ A ∧ A ≤ I.n ∧
    2 * α (sizeOfSC u I) ≤ A ∧ (P → opt I = 1) ∧ (¬P → opt I < 1 / (A : ℚ))

variable {u : SizeMode} {α : ℕ → ℝ} {P : Prop} {w : Word}

-- uses: sizeOfSC_pos
theorem testable {G : Machine} {C t H : ℕ} {s : Source} {scale : ℝ}
    (hr : GroupingRun G C s t H scale)
    (hf : ∀ n A : ℕ, 1 ≤ n → 1 ≤ A →
      scale ≤ C * lg n → lg n ≤ C * scale → scale ≤ C * lg A * (t : ℝ)^s.a →
      2 * α n ≤ A) :
    ∃ w, Runs G (pack [s.bits,natBits t,natBits H]) w ((2 : ℝ)^(C * scale)) ∧
      Testable u α s.yes w := by
  obtain ⟨w,hw,h | ⟨I,A,hI,hi,hm,ha,hA,hs,hg,hy,hn⟩⟩ := hr
  · exact ⟨_,hw,Or.inl h⟩
  exact ⟨_,hw,Or.inr ⟨I,A,hI,hi,hm,ha,hA,
    hf _ _ (sizeOfSC_pos u I) ha (hs u).1 (hs u).2 hg,hy,hn⟩⟩

def Good (P : Prop) (w z : Word) : Prop :=
  ∃ (I : Inst) (A : ℕ) (a : Alloc I), w = pack [encode I,natBits A] ∧
    Restricted I ∧ I.n ≤ I.m ∧ 1 ≤ A ∧ A ≤ I.n ∧
    z = out I a ∧ (1 / (A : ℚ) ≤ score I a ↔ P)

variable {X : Type} {enc : X → Word} {target : X → Prop}

-- uses: Poly.bind poly_of_fp frameBody_pack gapThreshold sizeOfSC_pos
theorem approximate (ha : Approx u α)
    (h : ∀ x, Testable u α (target x) (enc x)) (hne : ∀ x, enc x ≠ []) :
    Poly enc (fun x z => Good (target x) (enc x) z) := by
  let post (x : X) (z : Word) :=
    ∃ (I : Inst) (A : ℕ), enc x = pack [encode I,natBits A] ∧ Restricted I ∧
      I.n ≤ I.m ∧ 1 ≤ A ∧ A ≤ I.n ∧ 2*α (sizeOfSC u I) ≤ A ∧
      (target x → opt I = 1) ∧ (¬target x → opt I < 1 / (A : ℚ)) ∧ z = encode I
  have read : Poly enc post := by
    apply poly_of_fp frameBody_fp
    intro x
    rcases h x with ⟨he,_⟩|⟨I,A,he,hi,hm,ha,hA,hf,hy,hn⟩
    · exact (hne x he).elim
    exact ⟨I,A,he,hi,hm,ha,hA,hf,hy,hn,by rw [he, frameBody_pack]⟩
  apply read.bind
  obtain ⟨hf,M,C,d,hM⟩ := ha
  refine ⟨M,C,d,?_⟩
  intro p
  obtain ⟨I,A,he,hi,hm,ha,hA,hf',hy,hn,hz⟩ := p.property
  obtain ⟨w,hw,a,rfl,hApprox⟩ := hM ⟨I,hi⟩
  exact ⟨_,by simpa only [hz] using hw,I,A,a,he,hi,hm,ha,hA,rfl,
    gapThreshold ha hy hn (hf _ (sizeOfSC_pos u I)) hf' a hApprox⟩

-- uses: approximate Poly.bind Poly.retain poly_of_fp
theorem verify (hv : Verifier) (ha : Approx u α)
    (h : ∀ x, Testable u α (target x) (enc x)) (hne : ∀ x, enc x ≠ []) :
    Poly enc (fun x => Answer (target x)) := by
  apply (approximate ha h hne).retain.bind
  obtain ⟨f,hf,hv⟩ := hv
  apply poly_of_fp hf
  intro p
  obtain ⟨z,hz,I,A,a,he,hi,hm,hA,ha',ho,hp⟩ := p.property
  refine ⟨decide (1 / (A : ℚ) ≤ score I a),?_,decide_eq_true_iff.trans hp⟩
  rw [hz,he,ho,hv I A a hA ha' hi hm]

-- uses: verify Poly.skipEmpty Poly.bind poly_of_fp
theorem decide (hv : Verifier) (ha : Approx u α)
    (h : ∀ x, Testable u α (target x) (enc x)) :
    Poly enc (fun x => Answer (target x)) := by
  have guarded : Poly enc (fun x w => if enc x = [] then w = [] else Answer (target x) w) := by
    apply Poly.skipEmpty (post := fun x => Answer (target x))
    exact verify hv ha (fun x => h x.val) (fun x => x.property)
  apply guarded.bind
  apply poly_of_fp (FPPred.getBit id_mem_FP (UnaryFn.const 0)).flag_mem_FP
  intro p
  by_cases e : enc p.val.1 = []
  · have hz : p.val.2 = [] := by simpa only [e,↓reduceIte] using p.property
    have hn : ¬target p.val.1 := by
      rcases h p.val.1 with ⟨_,hn⟩ | ⟨I,A,he,_⟩
      · exact hn
      rw [e] at he
      have := congrArg List.length he
      simp [pack,frame] at this
    exact ⟨false,by simp [hz],by simp [hn]⟩
  · have hp : Answer (target p.val.1) p.val.2 := by
      simpa only [e,↓reduceIte] using p.property
    obtain ⟨b,hb,ht⟩ := hp
    exact ⟨b,by simp [hb],ht⟩

end SantaClaus.GroupDecision
