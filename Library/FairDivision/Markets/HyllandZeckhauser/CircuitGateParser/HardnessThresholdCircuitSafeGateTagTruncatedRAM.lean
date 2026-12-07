import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTagRAM
import Mathlib.Tactic

/-!
# Truncated physical gate tags

A gate record requires two Boolean tag words. Safe reads turn an
exhausted tag into a failed validity flag while the fixed command
still terminates. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateTagTruncatedRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open CircuitSafeGateTagRAM LiteralBitEmitterRAM

/-- A completely absent gate tag is rejected by the first guarded
read and remains rejected through the second read and code check. -/
theorem readSafeGateTag_empty
    (B : ℕ) (σ : Env)
    (hB : 3 < B)
    (hin : σ.inp = [])
    (hremaining :
      σ.vars "input.remaining" = 0)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readSafeGateTag
        σ τ 60 ∧
      τ.vars "gate.kind" = 0 ∧
      τ.vars "input.valid" = 0 ∧
      τ.inp = [] ∧
      τ.vars "input.remaining" = 0 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  obtain ⟨υ, hrFirst, htag0υ,
    hinυ, hremainingυ, hvalidυ⟩ :=
    (safeRead_spec B "gate.tag0" [] 1
      (by omega) (by simp; omega)
      (by decide) (by decide)
      (by decide))
      σ ⟨hin, hremaining,
        hvalid, hbounded⟩
  obtain ⟨θ, hrSecond, htag1θ,
    hinθ, hremainingθ,
    hvalidθ⟩ :=
    (safeRead_spec B "gate.tag1" [] 0
      (by omega) (by simp; omega)
      (by decide) (by decide)
      (by decide))
      υ ⟨by simpa using hinυ,
        by simpa using hremainingυ,
        by simpa using hvalidυ,
        hrFirst.inpBounded hbounded⟩
  have htag0θ :
      θ.vars "gate.tag0" = 0 := by
    rw [hrSecond.frame_var "gate.tag0"
      (by decide)]
    simpa using htag0υ
  have htag1θ' :
      θ.vars "gate.tag1" = 0 := by
    simpa using htag1θ
  have hkindEval :
      (Expr.add
        (.mul (.var "gate.tag0")
          (.lit 2))
        (.var "gate.tag1")).evalB B θ =
          some 0 := by
    have hzero :
        (Expr.var "gate.tag0").evalB B θ =
          some 0 := by
      simpa only [htag0θ] using
        (evalB_var (B := B) (σ := θ) (x := "gate.tag0")
          (by simpa only [htag0θ] using (show 0 < B by omega)))
    have hone :
        (Expr.var "gate.tag1").evalB B θ =
          some 0 := by
      simpa only [htag1θ'] using
        (evalB_var (B := B) (σ := θ) (x := "gate.tag1")
          (by simpa only [htag1θ'] using (show 0 < B by omega)))
    have hmul :
        (Expr.mul (.var "gate.tag0")
          (.lit 2)).evalB B θ =
            some 0 := by
      simpa only [Bop.apply_mul] using
        (evalB_bin (op := .mul) hzero
          (evalB_lit
            (by omega : 2 < B))
          (by simp [Bop.apply]; omega))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hmul hone
        (by simp [Bop.apply]; omega))
  let κ := θ.setVar "gate.kind" 0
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
      κ.vars "gate.kind" = 0 := by
    simp [κ, Env.setVar]
  have hcond :
      (Cond.lt (.var "gate.kind")
        (.lit 3)).evalB B κ =
          some true := by
    simpa [hkindκ] using
      (evalB_condLt
        (evalB_var (B := B) (σ := κ)
          (x := "gate.kind")
          (by simpa only [hkindκ]
            using (show 0 < B by omega)))
        (evalB_lit hB))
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
      hcond
      (Run.skip (B := B) (σ := κ))).mono
        (by decide)
  have hr : Run B
      readSafeGateTag σ κ 60 := by
    simpa [readSafeGateTag] using
      (hrFirst.seq
        (hrSecond.seq
          (hrKind.seq hrBranch))).mono
            (by omega)
  refine ⟨κ, hr, hkindκ, ?_, ?_,
    ?_, hr.inpBounded hbounded,
    ?_⟩
  · simpa [κ, Env.setVar] using
      hvalidθ
  · simpa [κ, Env.setVar] using
      hinθ
  · simpa [κ, Env.setVar] using
      hremainingθ
  · rw [hrKind.out_eq (by decide),
      hrSecond.out_eq (by decide),
      hrFirst.out_eq (by decide)]


/-- A tag with only its first Boolean bit is rejected by the second
guarded read, independently of the bit's value. -/
theorem readSafeGateTag_singleton
    (B : ℕ) (a : Bool) (σ : Env)
    (hB : 3 < B)
    (hin : σ.inp = [bitWord a])
    (hremaining :
      σ.vars "input.remaining" = 1)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readSafeGateTag
        σ τ 60 ∧
      τ.vars "gate.kind" =
        2 * bitWord a ∧
      τ.vars "input.valid" = 0 ∧
      τ.inp = [] ∧
      τ.vars "input.remaining" = 0 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  have haBound : bitWord a ≤ 1 := by
    cases a <;> decide
  obtain ⟨υ, hrFirst, htag0υ,
    hinυ, hremainingυ, hvalidυ⟩ :=
    (safeRead_spec B "gate.tag0"
      [bitWord a] 1
      (by omega) (by simp; omega)
      (by decide) (by decide)
      (by decide))
      σ ⟨hin, by simpa using hremaining,
        hvalid, hbounded⟩
  obtain ⟨θ, hrSecond, htag1θ,
    hinθ, hremainingθ,
    hvalidθ⟩ :=
    (safeRead_spec B "gate.tag1"
      [] 1 (by omega) (by simp; omega)
      (by decide) (by decide)
      (by decide))
      υ ⟨by simpa using hinυ,
        by simpa using hremainingυ,
        by simpa using hvalidυ,
        hrFirst.inpBounded hbounded⟩
  have htag0θ :
      θ.vars "gate.tag0" =
        bitWord a := by
    rw [hrSecond.frame_var "gate.tag0"
      (by decide)]
    simpa using htag0υ
  have htag1θ' :
      θ.vars "gate.tag1" = 0 := by
    simpa using htag1θ
  have htag0Eval :
      (Expr.var "gate.tag0").evalB B θ =
        some (bitWord a) := by
    simpa only [htag0θ] using
      (evalB_var (B := B) (σ := θ) (x := "gate.tag0")
        (by simpa only [htag0θ] using (show bitWord a < B by omega)))
  have htag1Eval :
      (Expr.var "gate.tag1").evalB B θ =
        some 0 := by
    simpa only [htag1θ'] using
      (evalB_var (B := B) (σ := θ) (x := "gate.tag1")
        (by simpa only [htag1θ'] using (show 0 < B by omega)))
  have hprodEval :
      (Expr.mul (.var "gate.tag0")
        (.lit 2)).evalB B θ =
          some (bitWord a * 2) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) htag0Eval
        (evalB_lit (by omega : 2 < B))
        (by simpa only [Bop.apply_mul]
          using
            (show bitWord a * 2 < B by omega)))
  have hkindEval :
      (Expr.add
        (.mul (.var "gate.tag0")
          (.lit 2))
        (.var "gate.tag1")).evalB B θ =
          some (bitWord a * 2) := by
    simpa only [Bop.apply_add, Nat.add_zero] using
      (evalB_bin (op := .add) hprodEval htag1Eval
        (by simpa only [Bop.apply_add]
          using
            (show bitWord a * 2 + 0 < B by
              omega)))
  let κ := θ.setVar "gate.kind"
    (bitWord a * 2)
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
        2 * bitWord a := by
    simp [κ, Env.setVar,
      Nat.mul_comm]
  have hkindGood :
      2 * bitWord a < 3 := by
    omega
  have hcond :
      (Cond.lt (.var "gate.kind")
        (.lit 3)).evalB B κ =
          some true := by
    simpa [hkindκ, hkindGood] using
      (evalB_condLt
        (evalB_var (B := B) (σ := κ)
          (x := "gate.kind")
          (by simpa only [hkindκ]
            using
              (show 2 * bitWord a < B by
                omega)))
        (evalB_lit hB))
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
      hcond
      (Run.skip (B := B) (σ := κ))).mono
        (by decide)
  have hr : Run B
      readSafeGateTag σ κ 60 := by
    simpa [readSafeGateTag] using
      (hrFirst.seq
        (hrSecond.seq
          (hrKind.seq hrBranch))).mono
            (by omega)
  refine ⟨κ, hr, hkindκ, ?_, ?_,
    ?_, hr.inpBounded hbounded,
    ?_⟩
  · simpa [κ, Env.setVar] using
      hvalidθ
  · simpa [κ, Env.setVar] using
      hinθ
  · simpa [κ, Env.setVar] using
      hremainingθ
  · rw [hrKind.out_eq (by decide),
      hrSecond.out_eq (by decide),
      hrFirst.out_eq (by decide)]

end CircuitSafeGateTagTruncatedRAM
end FairDivision.FE.Hardness
