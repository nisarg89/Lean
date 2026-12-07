import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerPurityRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateWordWriterRAM
import Mathlib.Data.Vector.Mem
import Mathlib.Tactic

/-!
# Counting and serializing one selected grid coordinate physically

For one selected copy and coordinate, the fixed loop reads its M
actual leaf values, counts the ones, subtracts one with natural-number
truncation, and emits the existing self-delimiting coordinate field.
This is exactly the manuscript's all-zero convention.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerCoordinateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerAnswerCopyAddresses
open StrongSpernerAnswerLeafReadRAM
open StrongSpernerAnswerPurityRAM
open StrongSpernerRootMapWordBounds
open StrongSpernerGateWordWriterRAM

/-- One-count in a physically inspected coordinate prefix. -/
def onePrefix {M : ℕ} (digits : Fin M → PureValue) (i : ℕ) : ℕ :=
  ((List.ofFn digits).take i).count .one

@[simp] theorem onePrefix_zero {M : ℕ} (digits : Fin M → PureValue) :
    onePrefix digits 0 = 0 := by simp [onePrefix]

theorem onePrefix_le {M : ℕ} (digits : Fin M → PureValue) (i : ℕ) :
    onePrefix digits i ≤ i :=
  (List.count_le_length).trans (List.length_take_le _ _)

theorem onePrefix_step {M : ℕ} (digits : Fin M → PureValue) (j : Fin M) :
    onePrefix digits (j.val + 1) = onePrefix digits j.val +
      if digits j = .one then 1 else 0 := by
  unfold onePrefix
  rw [List.take_succ_eq_append_getElem (by simp), List.count_append]
  simp
  cases digits j <;> decide

/-- Mathlib's finite vector counting bridge identifies the loop count
with the exact finite-set count used by the manuscript. -/
theorem onePrefix_full {M : ℕ} (digits : Fin M → PureValue) :
    onePrefix digits M = unaryOneCount digits := by
  let vec := List.Vector.ofFn digits
  have hh := Fin.card_filter_univ_eq_vector_get_eq_count PureValue.one vec
  have hTake : (List.ofFn digits).take M = List.ofFn digits :=
    List.take_of_length_le (by simp)
  simpa [vec, List.Vector.get_ofFn, List.Vector.toList_ofFn, onePrefix, hTake, unaryOneCount]
    using hh.symm

/-- Prepare the flattened unary position and count the value read at
that exact source leaf. -/
def countCoordinateStep : Com :=
  .seq
    (.assign "answer.unary"
      (.add (.mul (.var "source.M") (.var "answer.coordinate")) (.var "answer.digit")))
    (.seq readCopyLeaf
      (.seq
        (.ite (.eq (.var "answer.value") (.lit 1))
          (.assign "answer.ones" (.add (.var "answer.ones") (.lit 1))) .skip)
        (.assign "answer.digit" (.add (.var "answer.digit") (.lit 1)))))

def countCoordinate : Com :=
  .seq (.assign "answer.ones" (.lit 0))
    (.seq (.assign "answer.digit" (.lit 0))
      (.while (.lt (.var "answer.digit") (.var "source.M")) countCoordinateStep))

/-- The actual M leaf reads compute the manuscript's unary one-count. -/
theorem countCoordinate_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M)) (coordinate : Fin N)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    Spec B
      (fun σ => CopyReadReady C hN hM value copy σ ∧
        σ.vars "source.M" = M ∧ σ.vars "answer.coordinate" = coordinate.val)
      countCoordinate
      (fun σ τ => τ.vars "answer.ones" = unaryOneCount
          (C.paperSelectionCopiesFin hN hM
            (C.restrictedPaperRawValueFin hN hM value) copy coordinate) ∧
        CopyReadReady C hN hM value copy τ ∧
        τ.vars "source.M" = M ∧ τ.vars "answer.coordinate" = coordinate.val ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (52 * M + 8) := by
  intro σ ⟨hReady, hMσ, hCoordσ⟩
  let digits := C.paperSelectionCopiesFin hN hM
    (C.restrictedPaperRawValueFin hN hM value) copy coordinate
  have hq : 0 < paperPurifyGates N M := by
    have hNM : 2 ≤ N * M := by nlinarith
    have hK : 12 ≤ paperCopyCount N M := by dsimp [paperCopyCount]; nlinarith
    dsimp [paperPurifyGates]
    omega
  have hBounds := inputMapWordBounds_of_budget N M (paperPurifyGates N M) B
    hN (by omega) hq hBudget
  have hB : 3 < B := by have hh := hBounds.wordTwelve; omega
  have hCoordB : coordinate.val < B := coordinate.isLt.trans hBounds.n
  let I := fun ρ : Env => CopyReadReady C hN hM value copy ρ ∧
    ρ.vars "source.M" = M ∧ ρ.vars "answer.coordinate" = coordinate.val ∧
    ρ.vars "answer.digit" ≤ M ∧
    ρ.vars "answer.ones" = onePrefix digits (ρ.vars "answer.digit") ∧
    ρ.arrs = σ.arrs ∧ ρ.inp = σ.inp ∧ ρ.out = σ.out
  have hStep : Spec B (fun ρ => I ρ ∧ ρ.vars "answer.digit" < M)
      countCoordinateStep
      (fun ρ τ => I τ ∧ τ.vars "answer.digit" = ρ.vars "answer.digit" + 1) 48 := by
    intro ρ ⟨⟨hReadyρ, hMρ, hCoordρ, hLe, hOnesρ, hArrays, hInput, hOutput⟩, hLt⟩
    let j : Fin M := ⟨ρ.vars "answer.digit", hLt⟩
    let u := finProdFinEquiv (coordinate, j)
    have hUnary : u.val = M * coordinate.val + j.val := by
      simp [u, Nat.add_comm]
    have hProduct : M * coordinate.val < B := by
      have hh : M * coordinate.val ≤ u.val := by omega
      exact hh.trans_lt (u.isLt.trans hBounds.nm)
    have eUnary : (Expr.add (.mul (.var "source.M") (.var "answer.coordinate"))
        (.var "answer.digit")).evalB B ρ = some u.val := by
      rw [hUnary]
      apply evalB_bin
      · apply evalB_bin
        · exact evalB_var_iff.mpr ⟨hMρ.symm, by simpa only [hMρ] using hBounds.m⟩
        · exact evalB_var_iff.mpr ⟨hCoordρ.symm, by simpa only [hCoordρ] using hCoordB⟩
        · exact hProduct
      · exact evalB_var_iff.mpr ⟨rfl, j.isLt.trans hBounds.m⟩
      · change M * coordinate.val + j.val < B
        rw [← hUnary]
        exact u.isLt.trans hBounds.nm
    let υ := ρ.setVar "answer.unary" u.val
    have rUnary : Run B (.assign "answer.unary"
        (.add (.mul (.var "source.M") (.var "answer.coordinate"))
          (.var "answer.digit"))) ρ υ 6 := by
      simpa [υ, Expr.size] using Run.assign eUnary
    obtain ⟨θ, rRead, hValueθ, hArraysθ, hInputθ, hOutputθ⟩ :=
      (readCopyLeaf_spec C hN hM value copy (coordinate, j) hBudget) υ
        ⟨by simpa [υ] using hReadyρ.1, by simp [υ, u],
          by simpa [υ] using hReadyρ.2.1,
          by simpa [υ] using hReadyρ.2.2.1,
          by simpa [υ] using hReadyρ.2.2.2.1,
          by simpa [υ] using hReadyρ.2.2.2.2.1,
          by simpa [υ] using hReadyρ.2.2.2.2.2.2⟩
    have hValue : θ.vars "answer.value" = valueCode (digits j) := hValueθ
    have hOnesθ : θ.vars "answer.ones" = onePrefix digits j.val := by
      rw [rRead.frame_var "answer.ones" (by decide)]
      simpa [υ] using hOnesρ
    have hDigitθ : θ.vars "answer.digit" = j.val := by
      rw [rRead.frame_var "answer.digit" (by decide)]
      rfl
    have hNextB : j.val + 1 < B := (Nat.succ_le_of_lt j.isLt).trans_lt hBounds.m
    have hCountB : onePrefix digits j.val + 1 < B :=
      (Nat.add_le_add_right (onePrefix_le digits j.val) 1).trans_lt hNextB
    have hCodeB : valueCode (digits j) < B := by
      have hh := valueCode_le_two (digits j)
      omega
    have hOneStep := onePrefix_step digits j
    have hCodeOne : 1 = valueCode (digits j) ↔ digits j = .one :=
      eq_comm.trans (valueCode_eq_one_iff (digits j))
    have rTail : ∃ τ,
        Run B (.seq
          (.ite (.eq (.var "answer.value") (.lit 1))
            (.assign "answer.ones" (.add (.var "answer.ones") (.lit 1))) .skip)
          (.assign "answer.digit" (.add (.var "answer.digit") (.lit 1)))) θ τ 12 ∧
        τ.vars "answer.ones" = onePrefix digits (j.val + 1) ∧
        τ.vars "answer.digit" = j.val + 1 ∧
        τ.arrs = θ.arrs ∧ τ.inp = θ.inp ∧ τ.out = θ.out := by
      run_vcg
      all_goals simp_all [digits, valueCode_eq_one_iff]
    obtain ⟨τ, rTail, hOnesτ, hDigitτ, hArraysτ, hInputτ, hOutputτ⟩ := rTail
    have rAll : Run B countCoordinateStep ρ τ 48 := by
      simpa [countCoordinateStep, Nat.add_assoc] using rUnary.seq (rRead.seq rTail)
    have hReadyτ : CopyReadReady C hN hM value copy τ := by
      rcases hReadyρ with ⟨hc, hq, hr, hw, hl, hn, ha⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rAll.frame_var "answer.copy" (by decide)]; exact hc
      · rw [rAll.frame_var "copy.q" (by decide)]; exact hq
      · rw [rAll.frame_var "copy.rootBase" (by decide)]; exact hr
      · rw [rAll.frame_var "copy.pairWidth" (by decide)]; exact hw
      · rw [rAll.frame_var "copy.lastPort" (by decide)]; exact hl
      · rw [rAll.frame_var "copy.input.count" (by decide)]; exact hn
      · simpa [hArraysτ, hArraysθ, υ] using ha
    refine ⟨τ, rAll, ?_, by simpa [j] using hDigitτ⟩
    refine ⟨hReadyτ, ?_, ?_, by omega, by simpa [hDigitτ] using hOnesτ,
      ?_, ?_, ?_⟩
    · rw [rAll.frame_var "source.M" (by decide)]; exact hMρ
    · rw [rAll.frame_var "answer.coordinate" (by decide)]; exact hCoordρ
    · simpa [hArraysτ, hArraysθ, υ] using hArrays
    · simpa [hInputτ, hInputθ, υ] using hInput
    · simpa [hOutputτ, hOutputθ, υ] using hOutput
  let υ := σ.setVar "answer.ones" 0
  have rZero : Run B (.assign "answer.ones" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign (evalB_lit (by omega : 0 < B))
  have hInitial : I (υ.setVar "answer.digit" 0) := by
    refine ⟨by simpa [CopyReadReady, υ] using hReady,
      by simpa [υ] using hMσ, by simpa [υ] using hCoordσ,
      by simp, by simp [υ], by simp [υ], by simp [υ], by simp [υ]⟩
  have hLoop := Spec.forRangeZero "answer.digit" "source.M" I M 48 hBounds.m
    (fun ρ hρ => hρ.2.2.2.1) (fun ρ hρ => hρ.2.1) hStep
  obtain ⟨τ, rLoop, hFinal, hCursor⟩ := hLoop υ hInitial
  refine ⟨τ, ?_, ?_, hFinal.1, hFinal.2.1, hFinal.2.2.1,
    hFinal.2.2.2.2.2.1, hFinal.2.2.2.2.2.2.1, hFinal.2.2.2.2.2.2.2⟩
  · exact (rZero.seq rLoop).mono (by omega)
  · rw [hFinal.2.2.2.2.1, hCursor, onePrefix_full]

def emitSelectedCoordinate : Com :=
  .seq countCoordinate
    (.seq (.assign "answer.coordinateValue" (.sub (.var "answer.ones") (.lit 1)))
      (emitWireField "answer.coordinateValue"))

/-- Count and serialize the exact natural coordinate field, including
all-zero unary input. -/
theorem emitSelectedCoordinate_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M)) (coordinate : Fin N)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    Spec B
      (fun σ => CopyReadReady C hN hM value copy σ ∧
        σ.vars "source.M" = M ∧ σ.vars "answer.coordinate" = coordinate.val)
      emitSelectedCoordinate
      (fun σ τ => τ.out = σ.out ++ bitWords (strongSpernerCoordBits
          (unaryPoint hM (C.paperSelectionCopiesFin hN hM
            (C.restrictedPaperRawValueFin hN hM value)) copy coordinate)) ∧
        CopyReadReady C hN hM value copy τ ∧ τ.vars "source.M" = M ∧
        τ.vars "answer.coordinate" = coordinate.val ∧ τ.inp = σ.inp)
      (100 * M + 40) := by
  intro σ hPre
  let digits := C.paperSelectionCopiesFin hN hM
    (C.restrictedPaperRawValueFin hN hM value) copy coordinate
  let x := unaryGridCoord hM digits
  obtain ⟨υ, rCount, hOnes, hReady, hMυ, hCoordυ, hArrays, hInput, hOutput⟩ :=
    (countCoordinate_spec C hN hM value copy coordinate hBudget) σ hPre
  have hCount : unaryOneCount digits ≤ M := by
    unfold unaryOneCount
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin M)) (fun j => digits j = .one)
  have hBounds := rootBankWordBounds_of_budget N M (paperPurifyGates N M) B hBudget
  have hB : 3 < B := (show 3 < 12 by decide).trans hBounds.wordTwelve
  have hMB : M < B := (show M ≤ N * M by nlinarith).trans_lt hBounds.nm
  have hX : x.val = unaryOneCount digits - 1 := by
    dsimp [x, unaryGridCoord]
    omega
  have eX : (Expr.sub (.var "answer.ones") (.lit 1)).evalB B υ = some x.val := by
    rw [hX]
    apply evalB_bin
    · exact evalB_var_iff.mpr ⟨hOnes.symm, by
        rw [hOnes]
        exact hCount.trans_lt hMB⟩
    · exact evalB_lit (by omega)
    · change unaryOneCount digits - 1 < B
      omega
  let θ := υ.setVar "answer.coordinateValue" x.val
  have rX : Run B (.assign "answer.coordinateValue"
      (.sub (.var "answer.ones") (.lit 1))) υ θ 4 := by
    simpa [θ, Expr.size] using Run.assign eX
  obtain ⟨τ, rWrite, hWrite⟩ :=
    (emitWireField_spec "answer.coordinateValue" B x.val (by omega)
      (x.isLt.trans hMB)) θ (by simp [θ])
  have hSize : x.val.size ≤ M :=
    (Lax109476Proofs.RationalSizeBounds.size_le_self x.val).trans x.isLt.le
  have rAll := rCount.seq (rX.seq rWrite)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rAll.mono (by omega)
  · simpa [θ, hOutput, x, digits, strongSpernerCoordBits, unaryPoint] using hWrite
  · have hFrame := (rX.seq rWrite).frame_arrs_eqOn (by decide)
    rcases hReady with ⟨hc, hq, hr, hw, hl, hn, ha⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(rX.seq rWrite).frame_var "answer.copy" (by decide)]; exact hc
    · rw [(rX.seq rWrite).frame_var "copy.q" (by decide)]; exact hq
    · rw [(rX.seq rWrite).frame_var "copy.rootBase" (by decide)]; exact hr
    · rw [(rX.seq rWrite).frame_var "copy.pairWidth" (by decide)]; exact hw
    · rw [(rX.seq rWrite).frame_var "copy.lastPort" (by decide)]; exact hl
    · rw [(rX.seq rWrite).frame_var "copy.input.count" (by decide)]; exact hn
    · simpa [hFrame] using ha
  · rw [(rX.seq rWrite).frame_var "source.M" (by decide)]; exact hMυ
  · rw [(rX.seq rWrite).frame_var "answer.coordinate" (by decide)]; exact hCoordυ
  · rw [(rX.seq rWrite).frame_inp (by decide)]; exact hInput

end StrongSpernerAnswerCoordinateRAM
end FairDivision.FE.Hardness
