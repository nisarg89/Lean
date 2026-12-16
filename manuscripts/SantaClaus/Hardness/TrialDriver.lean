import SantaClaus.Hardness.TrialRun
import SantaClaus.Hardness.EqualityMachine
import Algorithms.SC.Computable

/-! Uniform computation of the chosen trial budget and the common grouping call. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity
open scoped Classical

structure Builder where
  M : Machine
  C₀ : ℕ
  C : ℕ
  first : 0 < C₀
  pos : 0 < C
  run : ∀ s, EqualityMachine.Admissible s → ∀ t, 1 ≤ t → t ≤ s.k → ∀ H : ℕ,
    C₀ * max (s.x / t) ((t:ℝ)^s.a) ≤ H → GroupingRun M C s t H H

variable {X : Type}

structure Read (raw : X → Word) (s : X → Source) (t : X → ℕ) (a : ℕ) where
  bits : Word → Word
  k : Word → ℕ
  V : Word → ℕ
  count : Word → ℕ
  bits_fp : bits ∈ FP
  k_fp : UnaryFn k
  V_fp : UnaryFn V
  count_fp : UnaryFn count
  bits_eq : ∀ x, bits (raw x) = (s x).bits
  k_eq : ∀ x, k (raw x) = (s x).k
  V_eq : ∀ x, V (raw x) = (s x).V
  count_eq : ∀ x, count (raw x) = t x
  degree : ∀ x, (s x).a = a
  valid : ∀ x, EqualityMachine.Admissible (s x)
  positive : ∀ x, 1 ≤ (s x).V
  start : ∀ x, 1 ≤ t x
  stop : ∀ x, t x ≤ (s x).k

variable (B : Builder) {a : ℕ} {raw : X → Word} {s : X → Source} {t : X → ℕ}

def parameter (n : ℕ) := accuracy B.C a n

def height (e : ℕ → ℕ) (s : Source) (t : ℕ) :=
  budget B.C₀ B.C a s.k s.V t (e (parameter (a := a) B t))

variable (R : Read raw s t a) {e : ℕ → ℕ}

def setup (w : Word) :=
  let z := frameBody w
  let b := parameter (a := a) B (R.count z)
  let H := budget B.C₀ B.C a (R.k z) (R.V z) (R.count z) (frameRest w).length
  frame (natBits b) ++ pack [R.bits z,natBits (R.count z),natBits H]

theorem setup_fp : setup B R ∈ FP := by
  have ht := R.count_fp.comp frameBody_fp
  have hp : UnaryFn (fun z => parameter (a := a) B (R.count (frameBody z))) :=
    (UnaryFn.const (2*B.C*B.C)).mul (ht.pow_const a)
  have hh := budget_fp B.C₀ B.C a (R.k_fp.comp frameBody_fp)
    (R.V_fp.comp frameBody_fp) ht (UnaryFn.length frameRest_fp)
  exact Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hp))
    (Cobham.appendFn_mem_FP (frame_fp (mem_FP_comp frameBody_fp R.bits_fp))
      (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP ht))
        (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hh)) (constFn_mem_FP []))))

include R in
theorem prepare (he : Computable e) :
    ∃ δ : ℕ → ℕ, Computable δ ∧ ∀ T : Scale X,
      T.Small (fun x => (raw x).length) →
      T.Small (fun x => δ (parameter (a := a) B (t x))) →
      T.Call raw (fun x => prepared (s x) (t x) (height (a := a) B e (s x) (t x))
        (parameter (a := a) B (t x))) := by
  obtain ⟨P,δ,hδ,run⟩ := computable_machine he
  refine ⟨δ,hδ,?_⟩
  intro T hl hd
  let b x := parameter (a := a) B (t x)
  have hu := (UnaryFn.const (2*B.C*B.C)).mul (R.count_fp.pow_const a)
  have h₁ : T.Call raw (fun x => List.replicate (b x) true) :=
    Scale.fp hl hu.mem_FP (fun x => by simp only [R.count_eq]; rfl)
  have h₂ : T.Call (fun x => List.replicate (b x) true)
      (fun x => List.replicate (e (b x)) true) :=
    ⟨P,_,hd,fun x => run (b x)⟩
  refine ((h₁.trans h₂).retain hl).map (setup_fp B R) ?_
  intro x
  simp only [setup,(frame_split _ _).1,(frame_split _ _).2,
    R.k_eq,R.bits_eq,R.V_eq,R.count_eq,List.length_replicate]
  rfl

include R in
theorem constructor_run (e : ℕ → ℕ) (x : X) :
    let H := height (a := a) B e (s x) (t x)
    GroupingRun B.M B.C (s x) (t x) H H := by
  apply B.run _ (R.valid x) _ (R.start x) (R.stop x)
  rw [R.degree x]
  exact (budget_bounds (e := e (parameter (a := a) B (t x)))
    (C := B.C) (C₀ := B.C₀) (a := a) (R.positive x) (R.start x) (R.stop x)).1

include R in
theorem decide_source {u v : SizeMode} {g : ℕ → ℕ} {p : ℕ → ℝ}
    (F : Family u v e g p) (he : Computable e) (chk : Check) :
    ∃ δ : ℕ → ℕ, Computable δ ∧ ∀ T : Scale X,
      T.Small (fun x => (raw x).length) →
      T.Small (fun x => δ (parameter (a := a) B (t x))) →
      T.Small (fun x => let b := parameter (a := a) B (t x)
        cost B.C (height (a := a) B e (s x) (t x)) (p b) (g b)) →
      T.Call raw (fun x => [decide (s x).yes]) := by
  obtain ⟨δ,hδ,run⟩ := prepare B R he
  refine ⟨δ,hδ,?_⟩
  intro T hl hd hc
  apply F.decision chk B.pos R.start _ _ (run T hl hd) (constructor_run B R e) hc
  · intro x
    rw [R.degree x]
    rfl
  · intro x
    rw [R.degree x]
    exact Nat.le_add_left _ _

end SantaClaus.Trial
