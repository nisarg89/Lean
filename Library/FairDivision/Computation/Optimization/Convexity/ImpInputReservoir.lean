import ArithmeticPrograms.RAM.RamInputSuffix
import Lax759944Proofs.Encoding
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# An unread binary-width reservoir for an unchanged IMP program

Appending a tape suffix to an existing successful run preserves every step,
all computed values and the output, leaving that suffix unread. The small
front below discards the outer physical tape length and resets its scratch
scalar before entering the original command. Thus no freshness assumption
about that scalar is needed. A single appended natural `2^W` contributes W
binary bits to the simulator's input budget without changing the algorithm.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.ImpInputReservoir

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding

abbrev appendInput (σ : Env) (tail : List ℕ) : Env :=
  RamInputSuffix.appendInput σ tail

@[simp] theorem appendInput_vars (σ : Env) (tail : List ℕ) :
    (appendInput σ tail).vars = σ.vars := rfl

@[simp] theorem appendInput_arrs (σ : Env) (tail : List ℕ) :
    (appendInput σ tail).arrs = σ.arrs := rfl

@[simp] theorem appendInput_out (σ : Env) (tail : List ℕ) :
    (appendInput σ tail).out = σ.out := rfl

@[simp] theorem expr_evalB (e : Expr) (B : ℕ) (σ : Env) (tail : List ℕ) :
    e.evalB B (appendInput σ tail) = e.evalB B σ := by
  exact RamInputSuffix.expr_evalB_appendInput e σ tail

@[simp] theorem cond_evalB (b : Cond) (B : ℕ) (σ : Env) (tail : List ℕ) :
    b.evalB B (appendInput σ tail) = b.evalB B σ := by
  exact RamInputSuffix.cond_evalB_appendInput b σ tail

/-- This statement is about the same bounded derivation and the exact same
cost. Every original read has a nonempty original prefix, so no appended
reservoir cell is ever used by the extended run. -/
theorem BigStepB.append_input {B : ℕ} {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k) (tail : List ℕ) :
    BigStepB B c (appendInput σ tail) (appendInput τ tail) k := by
  exact RamInputSuffix.bigStepB_appendInput h tail

theorem Run.append_input {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ}
    (h : Run B c σ τ K) (tail : List ℕ) :
    Run B c (appendInput σ tail) (appendInput τ tail) K := by
  exact RamInputSuffix.run_appendInput h tail

/-- Literal physical words: the original program receives its original
length header. Only the surrounding simulator sees the extra cell. -/
def paddedWords (xs : List ℕ) (W : ℕ) : List ℕ :=
  xs.length :: (xs ++ [2^W])

def front : Com :=
  .seq (.read "fe.reservoir.outerLength")
    (.assign "fe.reservoir.outerLength" (.lit 0))

def program (c : Com) : Com := .seq front c

/-- Resetting the scratch scalar recovers the original all-zero scalar
state even if the original command itself uses this scalar name. -/
theorem front_run (B : ℕ) (ext : String → ℕ) (xs : List ℕ) (tail : List ℕ)
    (hB : 0<B) :
    Run B front
      (initEnv ext ((xs.length :: (xs++tail)).length :: xs.length :: (xs++tail)))
      (appendInput (initEnv ext (xs.length::xs)) tail) 3 := by
  let σ:=initEnv ext ((xs.length :: (xs++tail)).length :: xs.length :: (xs++tail))
  let η : Env := {σ.setVar "fe.reservoir.outerLength" (xs.length :: (xs++tail)).length
    with inp := xs.length :: (xs++tail)}
  have hRead : Run B (.read "fe.reservoir.outerLength") σ η 1 := Run.read rfl
  have hZero : Run B (.assign "fe.reservoir.outerLength" (.lit 0))
      η (η.setVar "fe.reservoir.outerLength" 0) 2 := by
    simpa only [Expr.size] using
      (Run.assign (x := "fe.reservoir.outerLength") (e := Expr.lit 0)
        (σ := η) (evalB_lit hB))
  have hState : η.setVar "fe.reservoir.outerLength" 0 =
      appendInput (initEnv ext (xs.length::xs)) tail := by
    apply Env.ext
    · funext name
      by_cases hn : name="fe.reservoir.outerLength" <;>
        simp [η,σ,initEnv,Env.setVar,appendInput,RamInputSuffix.appendInput,hn]
    · rfl
    · simp [η,σ,appendInput,RamInputSuffix.appendInput,initEnv]
    · rfl
  exact (hRead.seq hZero).congr hState

/-- The original actual counted run, with unchanged mathematical output,
now starts from the literal padded physical input. -/
theorem run_padded {B K : ℕ} {c : Com} {ext : String → ℕ}
    {xs : List ℕ} {τ : Env} (hB : 0<B)
    (h : Run B c (initEnv ext (xs.length::xs)) τ K) (W : ℕ) :
    Run B (program c)
      (initEnv ext ((paddedWords xs W).length :: paddedWords xs W))
      (appendInput τ [2^W]) (K+3) := by
  have hFront := front_run B ext xs [2^W] hB
  have hBody := RamInputSuffix.run_appendInput h [2^W]
  simpa only [program,paddedWords,Nat.add_comm] using hFront.seq hBody

/-- Output-only Specs transfer without asking a human to review any new
allocation property or changing the original proof invariant. -/
theorem spec_padded {B K : ℕ} (c : Com) (ext : String → ℕ) (xs ys : List ℕ)
    (hB : 0<B)
    (h : Spec B (fun σ => σ=initEnv ext (xs.length::xs)) c
      (fun _ τ => τ.out=ys) K) (W : ℕ) :
    Spec B (fun σ => σ=initEnv ext
      ((paddedWords xs W).length :: paddedWords xs W)) (program c)
      (fun _ τ => τ.out=ys) (K+3) := by
  intro σ hσ
  obtain ⟨τ,hRun,hOut⟩:=h (initEnv ext (xs.length::xs)) rfl
  exact ⟨appendInput τ [2^W],by simpa [hσ] using run_padded hB hRun W,hOut⟩

@[simp] theorem paddedWords_length (xs : List ℕ) (W : ℕ) :
    (paddedWords xs W).length=xs.length+2 := by simp [paddedWords]

/-- The reservoir's magnitude is exponential; its encoded width is linear
in W. This is the resource used by the pointwise compiler wrapper. -/
theorem width_le_bitSize (xs : List ℕ) (W : ℕ) :
    W+1 ≤ bitSize (paddedWords xs W) := by
  have hMem : 2^W ∈ paddedWords xs W := by simp [paddedWords]
  have hWord := Lax759944Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem hMem
  rw [Nat.size_eq_bits_len,Nat.size_pow] at hWord
  omega

/-- A coarse upper bound suffices to charge the padded input to the
already proved dimension-sensitive width ruler. -/
theorem bitSize_padded_le (xs : List ℕ) (W : ℕ) :
    bitSize (paddedWords xs W) ≤ 4*(bitSize xs+W+3) := by
  have hLength:=Lax759944Proofs.Encoding.length_le_bitSize xs
  have hSize:=Lax109476Proofs.RationalSizeBounds.size_le_self xs.length
  have hAppend (ys zs : List ℕ) : bitSize (ys++zs)=bitSize ys+bitSize zs := by
    simp [bitSize,encode,List.flatMap_append]
  rw [paddedWords,Lax759944Proofs.Encoding.bitSize_cons,hAppend]
  simp only [Nat.size_eq_bits_len,Lax759944Proofs.Encoding.bitSize_cons,
    Lax759944Proofs.Encoding.bitSize_nil,Nat.size_pow]
  omega

end FairDivision.Optimization.ImpInputReservoir
