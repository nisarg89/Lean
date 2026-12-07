import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateCoreRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordTotalRAM
import Mathlib.Tactic

/-!
# Fixed guarded gate-table pass

The gate cursor advances after each accepted record. A rejected record
jumps directly to the declared end, so no later malformed suffix is
read. At the end a nonempty suffix is rejected. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateTableProgram

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateReadWriteRAM

/-- Advance after an accepted record or jump to the declared end
after a rejected record. -/
def advanceOrStopGateCursor : Com :=
  .ite (.eq (.var "input.valid")
      (.lit 1))
    (.assign "gate.g"
      (.add (.var "gate.g") (.lit 1)))
    (.assign "gate.g"
      (.var "gate.count"))

/-- One gate-table iteration with invalid-input early exit. -/
def safeReadWriteGateLoopBody : Com :=
  .seq safeReadAndWriteGate
    advanceOrStopGateCursor

/-- Parse and write up to the declared number of gate records. -/
def safeReadWriteGateTable : Com :=
  .seq (.assign "gate.g" (.lit 0))
    (.while (.lt (.var "gate.g")
      (.var "gate.count"))
      safeReadWriteGateLoopBody)

/-- A complete source circuit must end after its last gate record. -/
def rejectTrailingSourceBits : Com :=
  .ite (.eq (.var "input.remaining")
      (.lit 0))
    .skip
    (.assign "input.valid" (.lit 0))

/-- The empty suffix passes the final source-word guard unchanged. -/
theorem rejectTrailingSourceBits_empty
    (B : ℕ) (σ : Env)
    (hB : 0 < B)
    (hremaining :
      σ.vars "input.remaining" = 0) :
    Run B rejectTrailingSourceBits
      σ σ 20 := by
  have hcond :
      (Cond.eq (.var "input.remaining")
        (.lit 0)).evalB B σ =
          some true := by
    simpa [hremaining] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "input.remaining")
          (by simpa only [hremaining]
            using hB))
        (evalB_lit hB))
  simpa [rejectTrailingSourceBits] using
    (Run.ite_true
      (d := (.assign "input.valid"
        (.lit 0))) hcond
      (Run.skip (B := B) (σ := σ))).mono
        (by simp [Cond.size, Expr.size])

/-- A nonempty remaining source suffix is marked invalid. -/
theorem rejectTrailingSourceBits_nonempty
    (B : ℕ) (σ : Env)
    (hB : 0 < B)
    (hremaining :
      0 < σ.vars "input.remaining")
    (hremainingB :
      σ.vars "input.remaining" < B) :
    ∃ τ,
      Run B rejectTrailingSourceBits
        σ τ 20 ∧
      τ.vars "input.valid" = 0 ∧
      τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hcond :
      (Cond.eq (.var "input.remaining")
        (.lit 0)).evalB B σ =
          some false := by
    simpa [Nat.ne_of_gt hremaining] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "input.remaining")
          hremainingB)
        (evalB_lit hB))
  let τ := σ.setVar "input.valid" 0
  have hrAssign : Run B
      (.assign "input.valid" (.lit 0))
      σ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign (evalB_lit hB))
  have hr : Run B
      rejectTrailingSourceBits σ τ 20 := by
    simpa [rejectTrailingSourceBits] using
      (Run.ite_false
        (c := (.skip : Com))
        hcond hrAssign).mono
          (by simp [Cond.size, Expr.size])
  exact ⟨τ, hr,
    by simp [τ, Env.setVar],
    by simp [τ, Env.setVar],
    by simp [τ, Env.setVar]⟩

end CircuitSafeGateTableProgram
end FairDivision.FE.Hardness
