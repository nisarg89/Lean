import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerLeafReadRAM
import Mathlib.Tactic

/-!
# Physical purity scan of one complete numbered copy

The command visits all N*M direct leaf addresses, records whether
any leaf is garbage, and returns the exact bit used by the paper's
good-copy filter. It changes no assignment or work-array cell.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerPurityRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerAnswerCopyAddresses
open StrongSpernerAnswerLeafReadRAM
open StrongSpernerRootMapWordBounds

/-- The numeric code of the purity predicate on an inspected prefix. -/
def purityPrefix {T : ℕ} (digits : Fin T → ℕ) (j : ℕ) : ℕ :=
  if ∀ u : Fin T, u.val < j → digits u < 2 then 1 else 0

@[simp] theorem purityPrefix_zero {T : ℕ} (digits : Fin T → ℕ) :
    purityPrefix digits 0 = 1 := by simp [purityPrefix]

theorem purityPrefix_le_one {T : ℕ} (digits : Fin T → ℕ) (j : ℕ) :
    purityPrefix digits j ≤ 1 := by unfold purityPrefix; split_ifs <;> omega

theorem purityPrefix_step {T : ℕ} (digits : Fin T → ℕ) (i : Fin T) :
    purityPrefix digits (i.val + 1) =
      if digits i < 2 then purityPrefix digits i.val else 0 := by
  have hSplit : (∀ u : Fin T, u.val < i.val + 1 → digits u < 2) ↔
      (∀ u : Fin T, u.val < i.val → digits u < 2) ∧ digits i < 2 := by
    constructor
    · intro h
      exact ⟨fun u hu => h u (by omega), h i (by omega)⟩
    · rintro ⟨h, hi⟩ u hu
      by_cases hLt : u.val < i.val
      · exact h u hLt
      · have hSame : u = i := Fin.ext (by omega)
        simpa [hSame] using hi
  simp only [purityPrefix, hSplit]
  split_ifs <;> simp_all

def rejectGarbage : Com :=
  .ite (.lt (.var "answer.value") (.lit 2)) .skip
    (.assign "answer.good" (.lit 0))

theorem rejectGarbage_spec (B v g : ℕ) (hB : 3 < B) (hv : v < B) (hg : g < B) :
    Spec B (fun σ => σ.vars "answer.value" = v ∧ σ.vars "answer.good" = g)
      rejectGarbage
      (fun σ τ => τ.vars "answer.good" = (if v < 2 then g else 0) ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out) 6 := by
  intro σ ⟨hValue, hGood⟩
  dsimp [rejectGarbage]
  run_vcg
  all_goals simp_all

def scanCopyPurityStep : Com :=
  .seq readCopyLeaf
    (.seq rejectGarbage
      (.assign "answer.unary" (.add (.var "answer.unary") (.lit 1))))

def scanCopyPurity : Com :=
  .seq (.assign "answer.good" (.lit 1))
    (.seq (.assign "answer.unary" (.lit 0))
      (.while (.lt (.var "answer.unary") (.var "copy.input.count")) scanCopyPurityStep))

/-- The fixed source dimensions and assignment representation that are
preserved throughout every per-copy answer scan. -/
def CopyReadReady {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M)) (σ : Env) : Prop :=
  σ.vars "answer.copy" = copy.val ∧
  σ.vars "copy.q" = paperPurifyGates N M ∧
  σ.vars "copy.rootBase" = 12 + 2 * (N * M) ∧
  σ.vars "copy.pairWidth" = 2 * paperPurifyGates N M ∧
  σ.vars "copy.lastPort" = 2 * (paperPurifyGates N M - 1) + 1 ∧
  σ.vars "copy.input.count" = N * M ∧
  σ.arrs "answer.assignment" = assignmentWords value

def copyDigitCodes {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M)) (u : Fin (N * M)) : ℕ :=
  valueCode (C.paperSelectionCopiesFin hN hM
    (C.restrictedPaperRawValueFin hN hM value) copy
    (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2)

/-- Inspect all actual leaf cells and return exactly the complete
purity-prefix bit, including the initial/default state. -/
theorem scanCopyPurity_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M))
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    Spec B (CopyReadReady C hN hM value copy) scanCopyPurity
      (fun σ τ => τ.vars "answer.good" =
        purityPrefix (copyDigitCodes C hN hM value copy) (N * M) ∧
        CopyReadReady C hN hM value copy τ ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (44 * (N * M) + 8) := by
  intro σ hReady
  let digits := copyDigitCodes C hN hM value copy
  have hq : 0 < paperPurifyGates N M := by
    have hNM : 2 ≤ N * M := by nlinarith
    have hK : 12 ≤ paperCopyCount N M := by dsimp [paperCopyCount]; nlinarith
    dsimp [paperPurifyGates]
    omega
  have hBounds := inputMapWordBounds_of_budget N M (paperPurifyGates N M) B
    hN (by omega) hq hBudget
  have hB : 3 < B := by have hh := hBounds.wordTwelve; omega
  let I := fun ρ : Env => CopyReadReady C hN hM value copy ρ ∧
    ρ.vars "answer.unary" ≤ N * M ∧
    ρ.vars "answer.good" = purityPrefix digits (ρ.vars "answer.unary") ∧
    ρ.arrs = σ.arrs ∧ ρ.inp = σ.inp ∧ ρ.out = σ.out
  have hStep : Spec B (fun ρ => I ρ ∧ ρ.vars "answer.unary" < N * M)
      scanCopyPurityStep
      (fun ρ τ => I τ ∧ τ.vars "answer.unary" = ρ.vars "answer.unary" + 1) 40 := by
    intro ρ ⟨⟨hReadyρ, hLe, hGood, hArrays, hInput, hOutput⟩, hLt⟩
    let u : Fin (N * M) := ⟨ρ.vars "answer.unary", hLt⟩
    let input : Fin N × Fin M := finProdFinEquiv.symm u
    have hUnary : ρ.vars "answer.unary" = (finProdFinEquiv input).val := by
      change u.val = (finProdFinEquiv input).val
      simp only [input, Equiv.apply_symm_apply]
    obtain ⟨υ, rRead, hValueυ, hArraysυ, hInputυ, hOutputυ⟩ :=
      (readCopyLeaf_spec C hN hM value copy input hBudget) ρ
        ⟨hReadyρ.1, hUnary, hReadyρ.2.1, hReadyρ.2.2.1,
          hReadyρ.2.2.2.1, hReadyρ.2.2.2.2.1, hReadyρ.2.2.2.2.2.2⟩
    have hValue : υ.vars "answer.value" = digits u := hValueυ
    have hGoodυ : υ.vars "answer.good" = purityPrefix digits u.val := by
      rw [rRead.frame_var "answer.good" (by decide)]
      exact hGood
    obtain ⟨θ, rReject, hGoodθ, hArraysθ, hInputθ, hOutputθ⟩ :=
      (rejectGarbage_spec B (digits u) (purityPrefix digits u.val) hB
        (by exact (valueCode_le_two _).trans_lt (by omega : 2 < B))
        (by have hh := purityPrefix_le_one digits u.val; omega)) υ ⟨hValue, hGoodυ⟩
    have hCursorθ : θ.vars "answer.unary" = u.val := by
      rw [rReject.frame_var "answer.unary" (by decide),
        rRead.frame_var "answer.unary" (by decide)]
    have hNextB : u.val + 1 < B := (Nat.succ_le_of_lt u.isLt).trans_lt hBounds.nm
    have eNext : (Expr.add (.var "answer.unary") (.lit 1)).evalB B θ =
        some (u.val + 1) := by
      have hValB : θ.vars "answer.unary" < B := hCursorθ ▸ u.isLt.trans hBounds.nm
      have hVar : (Expr.var "answer.unary").evalB B θ = some u.val := by
        simpa only [hCursorθ] using evalB_var (B := B) (x := "answer.unary") (σ := θ) hValB
      exact evalB_bin (op := .add) hVar (evalB_lit (by omega)) hNextB
    let τ := θ.setVar "answer.unary" (u.val + 1)
    have rInc : Run B (.assign "answer.unary"
        (.add (.var "answer.unary") (.lit 1))) θ τ 4 := by
      simpa [τ, Expr.size] using Run.assign eNext
    have rAll : Run B scanCopyPurityStep ρ τ 40 := by
      simpa [scanCopyPurityStep, Nat.add_assoc] using rRead.seq (rReject.seq rInc)
    have hReadyτ : CopyReadReady C hN hM value copy τ := by
      rcases hReadyρ with ⟨hc, hq, hr, hw, hl, hn, ha⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rAll.frame_var "answer.copy" (by decide)]; exact hc
      · rw [rAll.frame_var "copy.q" (by decide)]; exact hq
      · rw [rAll.frame_var "copy.rootBase" (by decide)]; exact hr
      · rw [rAll.frame_var "copy.pairWidth" (by decide)]; exact hw
      · rw [rAll.frame_var "copy.lastPort" (by decide)]; exact hl
      · rw [rAll.frame_var "copy.input.count" (by decide)]; exact hn
      · simpa [τ, hArraysθ, hArraysυ] using ha
    refine ⟨τ, rAll, ?_, by simp [τ, u]⟩
    refine ⟨hReadyτ, by simp [τ] <;> omega, ?_, ?_, ?_, ?_⟩
    · change θ.vars "answer.good" = purityPrefix digits (u.val + 1)
      rw [purityPrefix_step digits u]
      exact hGoodθ
    · simpa [τ, hArraysθ, hArraysυ] using hArrays
    · simpa [τ, hInputθ, hInputυ] using hInput
    · simpa [τ, hOutputθ, hOutputυ] using hOutput
  let υ := σ.setVar "answer.good" 1
  have rGood : Run B (.assign "answer.good" (.lit 1)) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign (evalB_lit (by omega : 1 < B))
  have hInitial : I (υ.setVar "answer.unary" 0) := by
    refine ⟨?_, by simp, by simp [υ], by simp [υ], by simp [υ], by simp [υ]⟩
    simpa [CopyReadReady, υ] using hReady
  have hLoop := Spec.forRangeZero "answer.unary" "copy.input.count" I (N * M) 40
    hBounds.nm (fun ρ hρ => hρ.2.1) (fun ρ hρ => hρ.1.2.2.2.2.2.1) hStep
  obtain ⟨τ, rLoop, hFinal, hCursor⟩ := hLoop υ hInitial
  refine ⟨τ, ?_, ?_, hFinal.1, hFinal.2.2.2.1, hFinal.2.2.2.2.1, hFinal.2.2.2.2.2⟩
  · exact (rGood.seq rLoop).mono (by omega)
  · simpa [hCursor] using hFinal.2.2.1

/-- The returned bit is one exactly for the good-copy set in the
manuscript's selection proof. -/
theorem purityPrefix_complete_eq_good
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M)) :
    purityPrefix (copyDigitCodes C hN hM value copy) (N * M) =
      if copy ∈ C.paperSelectionGoodFin hN hM
        (C.restrictedPaperRawValueFin hN hM value) then 1 else 0 := by
  have hPred : (∀ u : Fin (N * M), u.val < N * M →
      copyDigitCodes C hN hM value copy u < 2) ↔
      copy ∈ C.paperSelectionGoodFin hN hM
        (C.restrictedPaperRawValueFin hN hM value) := by
    simp only [StrongSpernerCircuit.paperSelectionGoodFin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h i
      have hh := h (finProdFinEquiv i) (finProdFinEquiv i).isLt
      apply (valueCode_lt_two_iff _).mp
      simpa only [copyDigitCodes, Equiv.symm_apply_apply] using hh
    · intro h u _
      exact (valueCode_lt_two_iff _).mpr (h (finProdFinEquiv.symm u))
  simp only [purityPrefix, hPred]

end StrongSpernerAnswerPurityRAM
end FairDivision.FE.Hardness
