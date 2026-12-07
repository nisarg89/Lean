import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTagRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Safe two-bit gate tag on arbitrary Boolean source words

The two tag reads use the physical remaining-length counter. The
unused code `11` marks the record invalid; a short tape also marks it
invalid through the guarded read. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM

/-- Fixed guarded tag reader. -/
def readSafeGateTag : Com :=
  .seq (safeRead "gate.tag0")
    (.seq (safeRead "gate.tag1")
      (.seq
        (.assign "gate.kind"
          (.add
            (.mul (.var "gate.tag0")
              (.lit 2))
            (.var "gate.tag1")))
        (.ite
          (.lt (.var "gate.kind")
            (.lit 3))
          .skip
          (.assign "input.valid"
            (.lit 0)))))

/-- A complete two-bit source tag yields its numeric code, while
`11` sets the validity flag to zero. -/
theorem readSafeGateTag_complete
    (B : ℕ) (a b : Bool)
    (tail : List ℕ) (σ : Env)
    (hB : 3 < B)
    (hinput :
      (bitWord a :: bitWord b :: tail).length < B)
    (hin :
      σ.inp = bitWord a :: bitWord b :: tail)
    (hremaining :
      σ.vars "input.remaining" =
        (bitWord a :: bitWord b :: tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readSafeGateTag σ τ 60 ∧
      τ.vars "gate.kind" =
        2 * bitWord a + bitWord b ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" =
        (if 2 * bitWord a + bitWord b < 3
        then 1 else 0) ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  have haB : bitWord a ≤ 1 := by
    cases a <;> decide
  have hbB : bitWord b ≤ 1 := by
    cases b <;> decide
  obtain ⟨υ, hrFirst, htag0υ,
    hinυ, hremainingυ, hvalidυ⟩ :=
    (safeRead_spec B "gate.tag0"
      (bitWord a :: bitWord b :: tail)
      1 (by omega) hinput
      (by decide) (by decide)
      (by decide))
      σ ⟨hin, hremaining,
        hvalid, hbounded⟩
  have hsecondInput :
      υ.inp = bitWord b :: tail := by
    simpa using hinυ
  have hsecondRemaining :
      υ.vars "input.remaining" =
        (bitWord b :: tail).length := by
    simpa using hremainingυ
  obtain ⟨θ, hrSecond, htag1θ,
    hinθ, hremainingθ, hvalidθ⟩ :=
    (safeRead_spec B "gate.tag1"
      (bitWord b :: tail) 1
      (by omega) (by omega)
      (by decide) (by decide)
      (by decide))
      υ ⟨hsecondInput,
        hsecondRemaining, hvalidυ,
        hrFirst.inpBounded hbounded⟩
  have htag0θ :
      θ.vars "gate.tag0" =
        bitWord a := by
    rw [hrSecond.frame_var "gate.tag0"
      (by decide)]
    simpa using htag0υ
  have htag1θ' :
      θ.vars "gate.tag1" =
        bitWord b := by
    simpa using htag1θ
  have htag0Eval :
      (Expr.var "gate.tag0").evalB B θ =
        some (bitWord a) :=
    by simpa only [htag0θ] using (evalB_var (B := B) (σ := θ) (x := "gate.tag0") (by
      rw [htag0θ]; omega))
  have htag1Eval :
      (Expr.var "gate.tag1").evalB B θ =
        some (bitWord b) :=
    by simpa only [htag1θ'] using (evalB_var (B := B) (σ := θ) (x := "gate.tag1") (by
      rw [htag1θ']; omega))
  have htwiceEval :
      (Expr.mul (.var "gate.tag0")
        (.lit 2)).evalB B θ =
          some (bitWord a * 2) := by
    change (Expr.bin .mul _ _).evalB B θ = some (Bop.mul.apply (bitWord a) 2)
    exact (evalB_bin htag0Eval
        (evalB_lit (by omega : 2 < B))
        (by simpa only [Bop.apply_mul]
          using
            (show bitWord a * 2 < B by omega)))
  have hkindEval :
      (Expr.add
        (.mul (.var "gate.tag0")
          (.lit 2))
        (.var "gate.tag1")).evalB B θ =
          some (bitWord a * 2 +
            bitWord b) := by
    change (Expr.bin .add _ _).evalB B θ = some (Bop.add.apply (bitWord a*2) (bitWord b))
    exact (evalB_bin htwiceEval htag1Eval
        (by simpa only [Bop.apply_add]
          using
            (show bitWord a * 2 +
              bitWord b < B by omega)))
  let κ := θ.setVar "gate.kind"
    (bitWord a * 2 + bitWord b)
  have hrKind : Run B
      (.assign "gate.kind"
        (.add
          (.mul (.var "gate.tag0")
            (.lit 2))
          (.var "gate.tag1")))
      θ κ 6 := by
    simpa [κ, Expr.size] using
      Run.assign hkindEval
  have hkindκ :
      κ.vars "gate.kind" =
        2 * bitWord a + bitWord b := by
    simp [κ, Env.setVar,
      Nat.mul_comm]
  have hkindB :
      2 * bitWord a + bitWord b < B := by
    omega
  have hcond :
      (Cond.lt (.var "gate.kind")
        (.lit 3)).evalB B κ =
          some (decide
            (2 * bitWord a + bitWord b < 3)) := by
    simpa [hkindκ] using
      (evalB_condLt
        (evalB_var (B := B) (σ := κ)
          (x := "gate.kind")
          (by simpa only [hkindκ]
            using hkindB))
        (evalB_lit hB))
  by_cases hgood :
      2 * bitWord a + bitWord b < 3
  · have hcondTrue :
        (Cond.lt (.var "gate.kind")
          (.lit 3)).evalB B κ =
            some true := by
      simpa [hgood] using hcond
    have hrBranch : Run B
        (.ite
          (.lt (.var "gate.kind")
            (.lit 3))
          .skip
          (.assign "input.valid"
            (.lit 0))) κ κ 20 :=
      (Run.ite_true
        (d := (.assign "input.valid"
          (.lit 0)))
        hcondTrue
        (Run.skip (B := B) (σ := κ))).mono
          (by decide)
    have hr : Run B
        readSafeGateTag σ κ 60 := by
      simpa [readSafeGateTag]
        using
          (hrFirst.seq
            (hrSecond.seq
              (hrKind.seq hrBranch))).mono
                (by omega)
    refine ⟨κ, hr, hkindκ, ?_,
      ?_, ?_, hr.inpBounded hbounded,
      ?_⟩
    · simpa [κ, Env.setVar] using hinθ
    · simpa [κ, Env.setVar] using
        hremainingθ
    · have hvalidκ :
          κ.vars "input.valid" = 1 := by
        rw [hrKind.frame_var "input.valid"
          (by decide)]
        exact hvalidθ
      simpa [hgood] using hvalidκ
    · rw [hrKind.out_eq (by decide),
        hrSecond.out_eq (by decide),
        hrFirst.out_eq (by decide)]
  · have hcondFalse :
        (Cond.lt (.var "gate.kind")
          (.lit 3)).evalB B κ =
            some false := by
      simpa [hgood] using hcond
    let τ := κ.setVar "input.valid" 0
    have hrInvalid : Run B
        (.assign "input.valid" (.lit 0))
        κ τ 2 := by
      simpa [τ, Expr.size] using
        Run.assign
          (evalB_lit
            (by omega : 0 < B))
    have hrBranch : Run B
        (.ite
          (.lt (.var "gate.kind")
            (.lit 3))
          .skip
          (.assign "input.valid"
            (.lit 0))) κ τ 20 :=
      (Run.ite_false
        (c := (.skip : Com))
        hcondFalse hrInvalid).mono
          (by decide)
    have hr : Run B
        readSafeGateTag σ τ 60 := by
      simpa [readSafeGateTag]
        using
          (hrFirst.seq
            (hrSecond.seq
              (hrKind.seq hrBranch))).mono
                (by omega)
    refine ⟨τ, hr, ?_, ?_, ?_,
      ?_, hr.inpBounded hbounded,
      ?_⟩
    · simpa [τ, Env.setVar] using
        hkindκ
    · simpa [τ, κ, Env.setVar]
        using hinθ
    · simpa [τ, κ, Env.setVar]
        using hremainingθ
    · simp [τ, Env.setVar, hgood]
    · rw [hrInvalid.out_eq (by decide),
        hrKind.out_eq (by decide),
        hrSecond.out_eq (by decide),
        hrFirst.out_eq (by decide)]

end CircuitSafeGateTagRAM
end FairDivision.FE.Hardness
