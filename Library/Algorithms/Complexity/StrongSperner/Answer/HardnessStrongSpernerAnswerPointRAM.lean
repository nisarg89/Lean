import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerCoordinateRAM
import Mathlib.Tactic

/-!
# Physical serialization of one complete selected grid point

The coordinate loop repeatedly runs the actual leaf counter and
self-delimiting field writer. Its output is exactly the manuscript's
point word in increasing coordinate order.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerPointRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerAnswerCopyAddresses
open StrongSpernerAnswerPurityRAM
open StrongSpernerAnswerCoordinateRAM
open StrongSpernerRootMapWordBounds

/-- The already serialized coordinate prefix of a point. -/
def pointPrefix {N M : ℕ} (point : Fin N → Fin M) (j : ℕ) : List Bool :=
  ((List.ofFn point).take j).flatMap strongSpernerCoordBits

@[simp] theorem pointPrefix_zero {N M : ℕ} (point : Fin N → Fin M) :
    pointPrefix point 0 = [] := by simp [pointPrefix]

theorem pointPrefix_step {N M : ℕ} (point : Fin N → Fin M) (j : Fin N) :
    pointPrefix point (j.val + 1) = pointPrefix point j.val ++ strongSpernerCoordBits (point j) := by
  unfold pointPrefix
  rw [List.take_succ_eq_append_getElem (by simp), List.flatMap_append]
  simp

private theorem pointBits_eq_flatMap {N M : ℕ} (point : Fin N → Fin M) :
    strongSpernerPointBits M N point = (List.ofFn point).flatMap strongSpernerCoordBits := by
  induction N with
  | zero => simp [strongSpernerPointBits]
  | succ N ih =>
      simp [strongSpernerPointBits, List.ofFn_succ, List.flatMap_cons, ih] <;> rfl

theorem pointPrefix_full {N M : ℕ} (point : Fin N → Fin M) :
    pointPrefix point N = strongSpernerPointBits M N point := by
  have hTake : (List.ofFn point).take N = List.ofFn point :=
    List.take_of_length_le (by simp)
  simp [pointPrefix, pointBits_eq_flatMap, hTake]


def emitSelectedPointStep : Com :=
  .seq emitSelectedCoordinate
    (.assign "answer.coordinate" (.add (.var "answer.coordinate") (.lit 1)))

def emitSelectedPoint : Com :=
  .seq (.assign "answer.coordinate" (.lit 0))
    (.while (.lt (.var "answer.coordinate") (.var "source.N")) emitSelectedPointStep)

/-- One fixed program emits the complete grid point named by the
selected copy, including all N*M physical leaf reads. -/
theorem emitSelectedPoint_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M))
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    Spec B
      (fun σ => CopyReadReady C hN hM value copy σ ∧
        σ.vars "source.N" = N ∧ σ.vars "source.M" = M)
      emitSelectedPoint
      (fun σ τ => τ.out = σ.out ++ bitWords (strongSpernerPointBits M N
          (unaryPoint hM (C.paperSelectionCopiesFin hN hM
            (C.restrictedPaperRawValueFin hN hM value)) copy)) ∧
        CopyReadReady C hN hM value copy τ ∧
        τ.vars "source.N" = N ∧ τ.vars "source.M" = M ∧ τ.inp = σ.inp)
      ((100 * M + 48) * N + 6) := by
  intro σ ⟨hReady, hNσ, hMσ⟩
  let point := unaryPoint hM (C.paperSelectionCopiesFin hN hM
    (C.restrictedPaperRawValueFin hN hM value)) copy
  have hq : 0 < paperPurifyGates N M := by
    have hNM : 2 ≤ N * M := by nlinarith
    have hK : 12 ≤ paperCopyCount N M := by dsimp [paperCopyCount]; nlinarith
    dsimp [paperPurifyGates]
    omega
  have hBounds := inputMapWordBounds_of_budget N M (paperPurifyGates N M) B
    hN (by omega) hq hBudget
  let I := fun ρ : Env => CopyReadReady C hN hM value copy ρ ∧
    ρ.vars "source.N" = N ∧ ρ.vars "source.M" = M ∧
    ρ.vars "answer.coordinate" ≤ N ∧ ρ.inp = σ.inp ∧
    ρ.out = σ.out ++ bitWords (pointPrefix point (ρ.vars "answer.coordinate"))
  have hStep : Spec B (fun ρ => I ρ ∧ ρ.vars "answer.coordinate" < N)
      emitSelectedPointStep
      (fun ρ τ => I τ ∧ τ.vars "answer.coordinate" = ρ.vars "answer.coordinate" + 1)
      (100 * M + 44) := by
    intro ρ ⟨⟨hReadyρ, hNρ, hMρ, hLe, hInput, hOutput⟩, hLt⟩
    let j : Fin N := ⟨ρ.vars "answer.coordinate", hLt⟩
    obtain ⟨υ, rCoordinate, hOutputυ, hReadyυ, hMυ, hCoordυ, hInputυ⟩ :=
      (emitSelectedCoordinate_spec C hN hM value copy j hBudget) ρ ⟨hReadyρ, hMρ, rfl⟩
    have hNext : j.val + 1 < B := (Nat.succ_le_of_lt j.isLt).trans_lt hBounds.n
    have hCoordinateBound : υ.vars "answer.coordinate" < B := by
      rw [hCoordυ]
      exact j.isLt.trans hBounds.n
    have eNext : (Expr.add (.var "answer.coordinate") (.lit 1)).evalB B υ =
        some (j.val + 1) := by
      apply evalB_bin
      · exact evalB_var_iff.mpr ⟨hCoordυ.symm, hCoordinateBound⟩
      · exact evalB_lit (by have hh := hBounds.wordTwelve; omega)
      · exact hNext
    let τ := υ.setVar "answer.coordinate" (j.val + 1)
    have rInc : Run B (.assign "answer.coordinate"
        (.add (.var "answer.coordinate") (.lit 1))) υ τ 4 := by
      simpa [τ, Expr.size] using Run.assign eNext
    have rAll : Run B emitSelectedPointStep ρ τ (100 * M + 44) := by
      simpa [emitSelectedPointStep] using rCoordinate.seq rInc
    refine ⟨τ, rAll, ?_, by simp [τ, j]⟩
    refine ⟨by simpa [CopyReadReady, τ] using hReadyυ,
      ?_, by simpa [τ] using hMυ, by simp [τ],
      by simpa [τ, hInputυ] using hInput, ?_⟩
    · rw [rAll.frame_var "source.N" (by decide)]; exact hNρ
    · change υ.out = σ.out ++ bitWords (pointPrefix point (j.val + 1))
      rw [pointPrefix_step point j, hOutputυ, hOutput]
      simp [point, j, bitWords, List.map_append, List.append_assoc]
  have hLoop := Spec.forRangeZero "answer.coordinate" "source.N" I N (100 * M + 44)
    hBounds.n (fun ρ hρ => hρ.2.2.2.1) (fun ρ hρ => hρ.2.1) hStep
  have hInitial : I (σ.setVar "answer.coordinate" 0) := by
    refine ⟨by simpa [CopyReadReady] using hReady,
      by simpa using hNσ, by simpa using hMσ, by simp, by simp, by simp [bitWords]⟩
  obtain ⟨τ, hr, hFinal, hCursor⟩ := hLoop σ hInitial
  refine ⟨τ, by simpa [emitSelectedPoint] using hr, ?_, hFinal.1,
    hFinal.2.1, hFinal.2.2.1, hFinal.2.2.2.2.1⟩
  simpa [hCursor, pointPrefix_full, point] using hFinal.2.2.2.2.2

end StrongSpernerAnswerPointRAM
end FairDivision.FE.Hardness
