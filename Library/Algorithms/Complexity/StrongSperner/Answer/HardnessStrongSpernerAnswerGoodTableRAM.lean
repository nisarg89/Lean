import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerPurityRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# Constructing the complete good-copy bit table physically

An outer loop calls the actual N*M-leaf purity scanner for every
numbered copy and stores the result in the good-copy bank. This is the
same finite purity filter as the manuscript, with all table cells
computed from the public assignment.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerGoodTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerAnswerCopyAddresses
open StrongSpernerAnswerPurityRAM
open StrongSpernerRootMapWordBounds
open MarketTagArrayPrefix

/-- The exact bit bank of the computable manuscript good-copy set. -/
def goodCopyWords {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue) :
    List ℕ :=
  List.ofFn (fun copy : Fin (paperCopyCount N M) =>
    if copy ∈ C.paperSelectionGoodFin hN hM
      (C.restrictedPaperRawValueFin hN hM value) then 1 else 0)

@[simp] theorem goodCopyWords_length {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue) :
    (goodCopyWords C hN hM value).length = paperCopyCount N M := by
  simp [goodCopyWords]

def produceGoodCopyStep : Com :=
  .seq scanCopyPurity
    (.seq (.store "answer.goodCopies" (.var "answer.copy") (.var "answer.good"))
      (.assign "answer.copy" (.add (.var "answer.copy") (.lit 1))))

def produceGoodCopyTable : Com :=
  .seq (.assign "answer.copy" (.lit 0))
    (.while (.lt (.var "answer.copy") (.var "copy.copy.count")) produceGoodCopyStep)

/-- Scalar and assignment data common to every copy. -/
def GoodTableReady {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (σ : Env) : Prop :=
  σ.vars "copy.copy.count" = paperCopyCount N M ∧
  σ.vars "copy.q" = paperPurifyGates N M ∧
  σ.vars "copy.rootBase" = 12 + 2 * (N * M) ∧
  σ.vars "copy.pairWidth" = 2 * paperPurifyGates N M ∧
  σ.vars "copy.lastPort" = 2 * (paperPurifyGates N M - 1) + 1 ∧
  σ.vars "copy.input.count" = N * M ∧
  σ.arrs "answer.assignment" = assignmentWords value

/-- The complete good-copy bank is produced by one fixed nested
loop. No hit predicate or semantic good-copy set is preloaded. -/
theorem produceGoodCopyTable_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    Spec B
      (fun σ => GoodTableReady C hN hM value σ ∧
        (σ.arrs "answer.goodCopies").length = paperCopyCount N M)
      produceGoodCopyTable
      (fun σ τ => τ.arrs "answer.goodCopies" = goodCopyWords C hN hM value ∧
        GoodTableReady C hN hM value τ ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      ((44 * (N * M) + 19) * paperCopyCount N M + 6) := by
  intro σ ⟨hReady, hLength⟩
  let K := paperCopyCount N M
  let target := goodCopyWords C hN hM value
  have hq : 0 < paperPurifyGates N M := by
    have hNM : 2 ≤ N * M := by nlinarith
    have hK : 12 ≤ paperCopyCount N M := by dsimp [paperCopyCount]; nlinarith
    dsimp [paperPurifyGates]
    omega
  have hBounds := inputMapWordBounds_of_budget N M (paperPurifyGates N M) B
    hN (by omega) hq hBudget
  have hqK := paperPurifyGates_add_one N M hN hM
  have hKB : K < B := by simpa [K, hqK] using hBounds.copies
  let I := fun ρ : Env => GoodTableReady C hN hM value ρ ∧
    ρ.vars "answer.copy" ≤ K ∧
    PrefixFilled target (ρ.arrs "answer.goodCopies") (ρ.vars "answer.copy") ∧
    ρ.inp = σ.inp ∧ ρ.out = σ.out
  have hStep : Spec B (fun ρ => I ρ ∧ ρ.vars "answer.copy" < K)
      produceGoodCopyStep
      (fun ρ τ => I τ ∧ τ.vars "answer.copy" = ρ.vars "answer.copy" + 1)
      (44 * (N * M) + 15) := by
    intro ρ ⟨⟨hReadyρ, hLe, hPrefix, hInput, hOutput⟩, hLt⟩
    let copy : Fin K := ⟨ρ.vars "answer.copy", hLt⟩
    have hReadReady : CopyReadReady C hN hM value copy ρ :=
      ⟨rfl, hReadyρ.2.1, hReadyρ.2.2.1, hReadyρ.2.2.2.1,
        hReadyρ.2.2.2.2.1, hReadyρ.2.2.2.2.2.1, hReadyρ.2.2.2.2.2.2⟩
    obtain ⟨υ, rScan, hGoodυ, _, hArraysυ, hInputυ, hOutputυ⟩ :=
      (scanCopyPurity_spec C hN hM value copy hBudget) ρ hReadReady
    have hCopyυ : υ.vars "answer.copy" = copy.val := by
      rw [rScan.frame_var "answer.copy" (by decide)]
    have hCopyTarget : copy.val < target.length := by
      change copy.val < (goodCopyWords C hN hM value).length
      rw [goodCopyWords_length]
      exact copy.isLt
    have hTarget : target[copy.val]'hCopyTarget =
        purityPrefix (copyDigitCodes C hN hM value copy) (N * M) := by
      rw [purityPrefix_complete_eq_good]
      simp [target, goodCopyWords]
    have hGoodBound : υ.vars "answer.good" < B := by
      rw [hGoodυ]
      have hh := purityPrefix_le_one (copyDigitCodes C hN hM value copy) (N * M)
      have hb := hBounds.wordTwelve
      omega
    have hIndex : copy.val < (υ.arrs "answer.goodCopies").length := by
      rw [hArraysυ]
      have hh := hPrefix.1
      simp only [target, goodCopyWords_length] at hh
      omega
    have eCopy : (Expr.var "answer.copy").evalB B υ = some copy.val :=
      evalB_var_iff.mpr ⟨hCopyυ.symm, hCopyυ ▸ copy.isLt.trans hKB⟩
    have eGood : (Expr.var "answer.good").evalB B υ =
        some (purityPrefix (copyDigitCodes C hN hM value copy) (N * M)) :=
      evalB_var_iff.mpr ⟨hGoodυ.symm, by simpa [hGoodυ] using hGoodBound⟩
    let θ := υ.setArr "answer.goodCopies" copy.val
      (purityPrefix (copyDigitCodes C hN hM value copy) (N * M))
    have rStore : Run B (.store "answer.goodCopies"
        (.var "answer.copy") (.var "answer.good")) υ θ 3 := by
      simpa [θ, Expr.size] using Run.store eCopy eGood hIndex
    have hNextB : copy.val + 1 < B := by omega
    have eNext : (Expr.add (.var "answer.copy") (.lit 1)).evalB B θ =
        some (copy.val + 1) := by
      apply evalB_bin
      · simpa [θ] using eCopy
      · exact evalB_lit (by have hh := hBounds.wordTwelve; omega)
      · exact hNextB
    let τ := θ.setVar "answer.copy" (copy.val + 1)
    have rInc : Run B (.assign "answer.copy"
        (.add (.var "answer.copy") (.lit 1))) θ τ 4 := by
      simpa [τ, Expr.size] using Run.assign eNext
    have rAll : Run B produceGoodCopyStep ρ τ (44 * (N * M) + 15) := by
      simpa [produceGoodCopyStep, Nat.add_assoc] using rScan.seq (rStore.seq rInc)
    have hReadyτ : GoodTableReady C hN hM value τ := by
      rcases hReadyρ with ⟨hk, hq, hr, hw, hl, hn, ha⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rAll.frame_var "copy.copy.count" (by decide)]; exact hk
      · rw [rAll.frame_var "copy.q" (by decide)]; exact hq
      · rw [rAll.frame_var "copy.rootBase" (by decide)]; exact hr
      · rw [rAll.frame_var "copy.pairWidth" (by decide)]; exact hw
      · rw [rAll.frame_var "copy.lastPort" (by decide)]; exact hl
      · rw [rAll.frame_var "copy.input.count" (by decide)]; exact hn
      · simp [τ, θ, hArraysυ, ha]
    have hPrefixτ : PrefixFilled target (τ.arrs "answer.goodCopies") (copy.val + 1) := by
      simp only [τ, Env.setVar, θ, Env.setArr]
      rw [← hTarget, hArraysυ]
      exact PrefixFilled.step _ _ _ hPrefix hCopyTarget
    refine ⟨τ, rAll, ?_, by simp [τ, copy]⟩
    refine ⟨hReadyτ, by simp [τ], ?_, ?_, ?_⟩
    · simpa [τ] using hPrefixτ
    · simpa [τ, θ, hInputυ] using hInput
    · simpa [τ, θ, hOutputυ] using hOutput
  have hLoop := Spec.forRangeZero "answer.copy" "copy.copy.count" I K
    (44 * (N * M) + 15) hKB (fun ρ hρ => hρ.2.1)
    (fun ρ hρ => hρ.1.1) hStep
  have hInitial : I (σ.setVar "answer.copy" 0) := by
    refine ⟨by simpa [GoodTableReady] using hReady, by simp,
      PrefixFilled.zero _ _ (by simpa [target] using hLength), by simp, by simp⟩
  obtain ⟨τ, hr, hFinal, hCursor⟩ := hLoop σ hInitial
  refine ⟨τ, by simpa [produceGoodCopyTable, K] using hr, ?_, hFinal.1,
    hFinal.2.2.2.1, hFinal.2.2.2.2⟩
  have hh := hFinal.2.2.1
  rw [hCursor] at hh
  exact PrefixFilled.finish _ _ (by simpa [target] using hh)

end StrongSpernerAnswerGoodTableRAM
end FairDivision.FE.Hardness
