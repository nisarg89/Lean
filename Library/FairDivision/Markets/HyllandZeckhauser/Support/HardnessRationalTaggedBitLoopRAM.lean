import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalTaggedBitStepRAM

/-!
# Costed tagged binary stream for the FE rational alphabet

This fixed IMP+ loop writes one three-bit rational alphabet symbol per
binary digit, in the low-order-first order used by Mathlib's natural-number
encoding. The tag is a compile-time constant: `false` for numerator symbols
and `true` for denominator symbols.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalTaggedBitLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM RationalTaggedBitStepRAM

/-- Expand each Boolean digit to a tagged three-bit symbol. -/
def taggedBits (tag : Bool) (bits : List Bool) : List Bool :=
  bits.flatMap fun b => [true, tag, b]

/-- The corresponding IMP+ natural-word output tape. -/
def taggedBitWords (tag : Bool) (bits : List Bool) : List ℕ :=
  bitWords (taggedBits tag bits)

theorem taggedBitWords_append (tag : Bool)
    (xs ys : List Bool) :
    taggedBitWords tag (xs ++ ys) =
      taggedBitWords tag xs ++ taggedBitWords tag ys := by
  simp [taggedBitWords, taggedBits, bitWords,
    List.flatMap_append, List.map_append]

/-- Write tagged binary digits until the current quotient is zero. -/
def emitTaggedBinaryBits (tag : Bool) : Com :=
  .while (.lt (.lit 0) (.var "hdr.v"))
    (emitTaggedBitStep tag)

/-- The fixed loop emits exactly the tagged rational-alphabet stream and
takes at most 23 instructions per binary digit, plus the final test. -/
theorem emitTaggedBinaryBits_spec (B n : ℕ)
    (tag : Bool) (hB : 2 < B) (hnB : n < B) :
    Spec B (fun σ => σ.vars "hdr.v" = n)
      (emitTaggedBinaryBits tag)
      (fun σ τ =>
        τ.out = σ.out ++ taggedBitWords tag n.bits ∧
        τ.vars "hdr.v" = 0)
      (23 * n.size + 4) := by
  intro σ₀ hσ₀
  let O := σ₀.out
  let I := fun σ : Env =>
    ∃ «prefix» : List Bool,
      n.bits = «prefix» ++ (σ.vars "hdr.v").bits ∧
      σ.out = O ++ taggedBitWords tag «prefix» ∧
      σ.vars "hdr.v" ≤ n
  have hloop :
      Spec B
        (fun σ => σ.vars "hdr.v" = n ∧ σ.out = O)
        (emitTaggedBinaryBits tag)
        (fun _ τ => I τ ∧
          (Cond.lt (.lit 0) (.var "hdr.v")).evalB B τ =
            some false)
        (23 * n.size + 4) := by
    apply Spec.while_count I
      (fun σ => (σ.vars "hdr.v").size) 19
    · intro σ hI
      obtain ⟨_, _, _, hvle⟩ := hI
      have hvB : σ.vars "hdr.v" < B := hvle.trans_lt hnB
      exact ⟨decide (0 < σ.vars "hdr.v"),
        evalB_condLt (evalB_lit (by omega))
          (evalB_var hvB)⟩
    · intro σ ⟨hI, htest⟩
      obtain ⟨«prefix», hbits, hout, hvle⟩ := hI
      let v := σ.vars "hdr.v"
      have hvB : v < B := hvle.trans_lt hnB
      have hcond :
          (Cond.lt (.lit 0) (.var "hdr.v")).evalB B σ =
            some (decide (0 < v)) := by
        simpa only [v] using
          (evalB_condLt (evalB_lit (by omega))
            (evalB_var hvB))
      rw [hcond] at htest
      have hvpos : 0 < v :=
        of_decide_eq_true (Option.some.inj htest)
      obtain ⟨τ, hr, hτv, hτout⟩ :=
        emitTaggedBitStep_spec B v tag hB hvB σ rfl
      have hprefix :
          n.bits = («prefix» ++ [v.bodd]) ++ (v / 2).bits := by
        rw [hbits, bits_cons_of_pos v hvpos]
        simp [List.append_assoc]
      refine ⟨τ, hr, ?_, ?_⟩
      · refine ⟨«prefix» ++ [v.bodd], ?_, ?_, ?_⟩
        · simpa only [v, hτv] using hprefix
        · rw [hτout, hout, taggedBitWords_append]
          simp [taggedBitWords, taggedBits, bitWords,
            List.append_assoc]
        · rw [hτv]
          exact (Nat.div_le_self _ _).trans hvle
      · rw [hτv]
        have hsize := binaryLoop_step_decreases v hvpos
        simpa only [v] using Nat.lt_of_succ_le
          (by omega : (v / 2).size + 1 ≤ v.size)
    · intro σ ⟨hσv, hσout⟩
      refine ⟨[], ?_, ?_, ?_⟩
      · simpa [hσv]
      · simpa [hσout, taggedBitWords, taggedBits, bitWords]
      · simpa [hσv]
    · intro σ ⟨hσv, _⟩
      simp only [hσv, Cond.size, Expr.size]
      omega
  obtain ⟨τ, hr, hIτ, hfalse⟩ :=
    hloop σ₀ ⟨hσ₀, rfl⟩
  obtain ⟨«prefix», hbits, hout, hvle⟩ := hIτ
  have hvB : τ.vars "hdr.v" < B := hvle.trans_lt hnB
  have hcond :
      (Cond.lt (.lit 0) (.var "hdr.v")).evalB B τ =
        some (decide (0 < τ.vars "hdr.v")) :=
    evalB_condLt (evalB_lit (by omega))
      (evalB_var hvB)
  rw [hcond] at hfalse
  have hnot : ¬ 0 < τ.vars "hdr.v" :=
    of_decide_eq_false (Option.some.inj hfalse)
  have hvzero : τ.vars "hdr.v" = 0 := by omega
  have hprefix : «prefix» = n.bits := by
    simpa [hvzero] using hbits.symm
  refine ⟨τ, hr, ?_, hvzero⟩
  simpa [O, hprefix] using hout

end RationalTaggedBitLoopRAM
end FairDivision.FE.Hardness
