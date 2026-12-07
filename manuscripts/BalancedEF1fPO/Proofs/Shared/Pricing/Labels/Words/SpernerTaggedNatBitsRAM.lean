import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBinaryStepRAM
import Algorithms.Complexity.WordPrograms.HardnessNatHeaderWriterRAM
import Mathlib.Tactic

/-!
# Costed tagged natural-bit emission for the FE rational input grammar

The rational entry format uses [1,tag,bit] for each low-order-first binary
digit. Its arithmetic is exactly the existing dimension writer's proved
halving step. We insert the two literal tag bits, reuse that step unchanged,
and reuse its binary-prefix/decreasing-size argument for the loop.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerTaggedNatBitsRAM

open FairDivision.FE.Hardness
open LiteralBitEmitterRAM NatHeaderBinaryStepRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def block (tag b : Bool) : List ℕ := [1, bitWord tag, bitWord b]
def words (tag : Bool) (n : ℕ) : List ℕ := n.bits.flatMap (block tag)

def step (tag : Bool) : Com :=
  .seq (emitLiteralBits [true, tag]) emitBinaryStep

theorem step_spec (tag : Bool) (B v : ℕ) (hB : 2 < B) (hvB : v < B) :
    Spec B (fun σ => σ.vars "hdr.v" = v) (step tag)
      (fun σ τ => τ.vars "hdr.v" = v / 2 ∧
        τ.out = σ.out ++ block tag v.bodd) 19 := by
  intro σ hv
  obtain ⟨υ, htag, houtTag⟩ := emitLiteralBits_run B (by omega) [true, tag] σ
  have hvυ : υ.vars "hdr.v" = v :=
    (htag.frame_var _ (by simp [emitLiteralBits, Com.wvars])).trans hv
  obtain ⟨τ, hbit, hhalf, houtBit⟩ := emitBinaryStep_spec B v hB hvB υ hvυ
  exact ⟨τ, by simpa [step] using htag.seq hbit, hhalf, by
    rw [houtBit, houtTag, lowBitWord_eq_remainder]
    simp [block, bitWords, bitWord, List.append_assoc]⟩

def emit (tag : Bool) : Com := .while (.lt (.lit 0) (.var "hdr.v")) (step tag)

theorem emit_spec (tag : Bool) (B n : ℕ) (hB : 2 < B) (hnB : n < B) :
    Spec B (fun σ => σ.vars "hdr.v" = n) (emit tag)
      (fun σ τ => τ.out = σ.out ++ words tag n ∧ τ.vars "hdr.v" = 0)
      (23 * n.size + 4) := by
  intro σ₀ hnσ
  let O := σ₀.out
  let I (σ : Env) : Prop := ∃ «prefix» : List Bool,
    n.bits = «prefix» ++ (σ.vars "hdr.v").bits ∧
      σ.out = O ++ «prefix».flatMap (block tag) ∧ σ.vars "hdr.v" ≤ n
  have hloop : Spec B
      (fun σ => σ.vars "hdr.v" = n ∧ σ.out = O) (emit tag)
      (fun _ τ => I τ ∧ (Cond.lt (.lit 0) (.var "hdr.v")).evalB B τ = some false)
      (23 * n.size + 4) := by
    apply Spec.while_count I (fun σ => (σ.vars "hdr.v").size) 19
    · intro σ hI
      obtain ⟨_, _, _, hv⟩ := hI
      exact ⟨decide (0 < σ.vars "hdr.v"),
        evalB_condLt (evalB_lit (by omega)) (evalB_var (hv.trans_lt hnB))⟩
    · intro σ ⟨hI, htest⟩
      obtain ⟨«prefix», hbits, hout, hvle⟩ := hI
      let v := σ.vars "hdr.v"
      have hvB : v < B := hvle.trans_lt hnB
      have hcond : (Cond.lt (.lit 0) (.var "hdr.v")).evalB B σ = some (decide (0 < v)) :=
        evalB_condLt (evalB_lit (by omega)) (evalB_var hvB)
      rw [hcond] at htest
      have hvpos : 0 < v := of_decide_eq_true (Option.some.inj htest)
      obtain ⟨τ, hr, hτv, hτout⟩ := step_spec tag B v hB hvB σ rfl
      refine ⟨τ, hr, ?_, ?_⟩
      · refine ⟨«prefix» ++ [v.bodd], ?_, ?_, ?_⟩
        · simpa only [v, hτv] using (binaryPrefix_step n v hvpos «prefix» hbits).1
        · rw [hτout, hout]
          simp [List.flatMap_append, List.append_assoc]
        · rw [hτv]
          exact (Nat.div_le_self _ _).trans hvle
      · rw [hτv]
        have hsize := binaryLoop_step_decreases v hvpos
        simpa only [v] using Nat.lt_of_succ_le
          (by omega : (v / 2).size + 1 ≤ v.size)
    · intro σ ⟨hn, hout⟩
      exact ⟨[], by simpa [hn], by simpa [hout], by simpa [hn]⟩
    · intro σ ⟨hn, _⟩
      simp only [hn, Cond.size, Expr.size]
      omega
  obtain ⟨τ, hr, ⟨«prefix», hbits, hout, hvle⟩, hfalse⟩ := hloop σ₀ ⟨hnσ, rfl⟩
  have hcond : (Cond.lt (.lit 0) (.var "hdr.v")).evalB B τ =
      some (decide (0 < τ.vars "hdr.v")) :=
    evalB_condLt (evalB_lit (by omega)) (evalB_var (hvle.trans_lt hnB))
  rw [hcond] at hfalse
  have hvzero : τ.vars "hdr.v" = 0 := by
    have hnot := of_decide_eq_false (Option.some.inj hfalse)
    omega
  have hprefix : «prefix» = n.bits := by simpa [hvzero] using hbits.symm
  exact ⟨τ, hr, by simpa [words, hprefix, O] using hout, hvzero⟩

end FairDivision.FE.SpernerTaggedNatBitsRAM
