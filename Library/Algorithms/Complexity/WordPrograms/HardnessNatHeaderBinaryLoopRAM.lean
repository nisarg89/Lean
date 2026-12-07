import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBinaryStepRAM

/-!
# Costed binary suffix of the FE dimension header

A fixed IMP+ loop writes the dimension's `Nat.bits` stream in low-order-first
order. Its ghost invariant splits the original binary list into an emitted
prefix and the bits of the current quotient. The loop cost is linear in the
binary length.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NatHeaderBinaryLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open NatHeaderBinaryStepRAM LiteralBitEmitterRAM

/-- Write low bits until the quotient becomes zero. -/
def emitBinaryBits : Com :=
  .while (.lt (.lit 0) (.var "hdr.v")) emitBinaryStep

/-- The fixed loop emits precisely Mathlib's least-significant-first
binary digit list and has one iteration per bit. -/
theorem emitBinaryBits_spec (B n : ℕ)
    (hB : 2 < B) (hnB : n < B) :
    Spec B (fun σ => σ.vars "hdr.v" = n)
      emitBinaryBits
      (fun σ τ =>
        τ.out = σ.out ++ bitWords n.bits ∧
        τ.vars "hdr.v" = 0)
      (18 * n.size + 4) := by
  intro σ₀ hσ₀
  let O := σ₀.out
  let I := fun σ : Env =>
    ∃ «prefix» : List Bool,
      n.bits = «prefix» ++ (σ.vars "hdr.v").bits ∧
      σ.out = O ++ bitWords «prefix» ∧
      σ.vars "hdr.v" ≤ n
  have hloop :
      Spec B
        (fun σ => σ.vars "hdr.v" = n ∧ σ.out = O)
        emitBinaryBits
        (fun _ τ => I τ ∧
          (Cond.lt (.lit 0) (.var "hdr.v")).evalB B τ =
            some false)
        (18 * n.size + 4) := by
    apply Spec.while_count I
      (fun σ => (σ.vars "hdr.v").size) 14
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
        emitBinaryStep_spec B v hB hvB σ rfl
      have hprefix := binaryPrefix_step n v hvpos «prefix» hbits
      refine ⟨τ, hr, ?_, ?_⟩
      · refine ⟨«prefix» ++ [v.bodd], ?_, ?_, ?_⟩
        · simpa only [v, hτv] using hprefix.1
        · rw [hτout, hout, hprefix.2]
          simp [List.append_assoc]
        · rw [hτv]
          exact (Nat.div_le_self _ _).trans hvle
      · rw [hτv]
        have hsize := binaryLoop_step_decreases v hvpos
        simpa only [v] using Nat.lt_of_succ_le
          (by omega : (v / 2).size + 1 ≤ v.size)
    · intro σ ⟨hσv, hσout⟩
      refine ⟨[], ?_, ?_, ?_⟩
      · simpa [hσv]
      · simpa [hσout, bitWords]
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

end NatHeaderBinaryLoopRAM
end FairDivision.FE.Hardness
