import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMarketInputRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPFreshQueryResources
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryOptimalReplyTailRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDualSlicesRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoReplyHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSquareDataWriterRAM
import Lax109476Proofs.RamEllipsoidUpdate
import Mathlib.Tactic

/-!
# Actual common-dual parser on a retained market frame

The input is the literal market/allocation word followed by one optimal
certificate. The fixed command rereads the market, establishes the LP
row and column counts, reads the certificate tail, extracts the two
required dual banks, and emits those banks with the original matrices.
Every coordinate on the output comes from the literal input frame.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace CommonDualFrameRAM

open RationalCommonLP
open FairDivision.Optimization
open Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidUpdate (represents_frame)
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- This parser's canonical domain records the actual optimal payload,
without imposing any optimality property on the parser itself. -/
structure Input where
  market : RationalMarketInputRAM.Input
  primal : Fin (Fintype.card (CommonLPVar market.agents)) → ℚ
  dual : Fin (Fintype.card (CommonLPRow market.agents)) → ℚ

def words (a : Input) : List ℕ :=
  RationalMarketInputRAM.words a.market ++ encodeCertificate (.optimal a.primal a.dual)

def answer (a : Input) : List ℕ :=
  RationalMarketInputRAM.words a.market ++
    encodeVector (weight a.dual) ++ encodeVector (potential a.dual)

private def sourceArrays : List String :=
  ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
    "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"]
private def replyArrays : List String :=
  ["fe.common.reply.s", "fe.common.reply.n", "fe.common.reply.d"]
private def dualArrays : List String :=
  ["fe.common.alpha.s", "fe.common.alpha.n", "fe.common.alpha.d",
    "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d",
    "fe.common.rawprice.s", "fe.common.rawprice.n", "fe.common.rawprice.d"]

def extent (a : Input) (name : String) : ℕ :=
  if name ∈ sourceArrays then a.market.agents * a.market.agents
  else if name ∈ replyArrays then
    Fintype.card (CommonLPVar a.market.agents) + Fintype.card (CommonLPRow a.market.agents)
  else if name ∈ dualArrays then a.market.agents
  else 0

/-- These fields are calculated from the actual parsed buyer count.
In particular `fe.cols` is installed explicitly before the reply reader. -/
def prepareReplyDimensions : Com :=
  .seq (.assign "fe.cols" (.add (.var "fe.a2") (.lit 2)))
    (.assign "fe.rows" (.mul (.lit 3) (.var "fe.a")))

private theorem prepareReplyDimensions_spec (A B : ℕ)
    (hB : 3 < B) (hDim : A * A + 2 + 3 * A + 1 < B) :
    Spec B (fun σ => σ.vars "fe.a" = A ∧ σ.vars "fe.a2" = A * A)
      prepareReplyDimensions
      (fun _ τ => τ.vars "fe.cols" = Fintype.card (CommonLPVar A) ∧
        τ.vars "fe.rows" = Fintype.card (CommonLPRow A)) 8 := by
  intro σ hσ
  run_vcg
  all_goals simp_all [prepareReplyDimensions, row_card, var_card,
    Bop.apply_add, Bop.apply_mul]
  all_goals omega

def emit : Com :=
  RationalSquareDataWriterRAM.program "fe.recovery.w" "fe.recovery.x"
    "fe.common.alpha" "fe.common.xi"

@[local simp] def emitCost (A : ℕ) : ℕ := 70 * (A * A) + 70 * A + 30

private theorem emit_spec (a : Input) (B M : ℕ)
    (hB : 1 < B) (hMB : M < B) (hDim : a.market.agents * a.market.agents + a.market.agents + 1 < B)
    (hw : ∀ i g, Height (a.market.values i g) M)
    (hx : ∀ i g, Height (a.market.allocation i g) M)
    (hDual : ∀ r, Height (a.dual r) M) :
    Spec B
      (fun σ => Represents "fe.recovery.w" (RationalMatrixRows.flat a.market.values) σ ∧
        Represents "fe.recovery.x" (RationalMatrixRows.flat a.market.allocation) σ ∧
        Represents "fe.common.alpha" (List.ofFn (weight a.dual)) σ ∧
        Represents "fe.common.xi" (List.ofFn (potential a.dual)) σ ∧
        σ.vars "fe.a" = a.market.agents ∧
        σ.vars "fe.a2" = a.market.agents * a.market.agents)
      emit (fun σ τ => τ.out = σ.out ++ answer a) (emitCost a.market.agents) := by
  have hCost : RationalSquareDataWriterRAM.cost a.market.agents = emitCost a.market.agents := by
    simp only [RationalSquareDataWriterRAM.cost, emitCost]
    omega
  simpa only [emit, answer, hCost] using
    RationalSquareDataWriterRAM.raw_program_spec a.market (weight a.dual) (potential a.dual)
      "fe.recovery.w" "fe.recovery.x" "fe.common.alpha" "fe.common.xi" B M
      hB hMB hDim hw hx (fun i => hDual _) (fun i => hDual _)

/-- One size-independent parser/serializer command. -/
def program : Com :=
  .seq RationalMarketInputRAM.program
    (.seq prepareReplyDimensions
      (.seq (RecoveryOptimalReplyRAM.readOptimalReplyTailRAM "fe.common.reply")
        (.seq copyCommonDualBanksRAM emit)))

@[local simp] def programCost (A M : ℕ) : ℕ :=
  RationalMarketInputRAM.programCost A M + 8 +
    RecoveryOptimalReplyRAM.readOptimalReplyTailCost
      (Fintype.card (CommonLPRow A)) (Fintype.card (CommonLPVar A)) M +
    copyCommonDualBanksCost A + emitCost A

/-- Complete source correctness from literal input and zero memory. -/
theorem from_initEnv (a : Input) (B M : ℕ)
    (hB : 3 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hDim : a.market.agents * a.market.agents + 2 + 3 * a.market.agents + 1 < B)
    (hLength : (words a).length < B)
    (hWords : ∀ u ∈ words a, u ≤ M) :
    ∃ τ, Run B program
      (initEnv (extent a) ((words a).length :: words a)) τ
      (programCost a.market.agents M) ∧ τ.out = answer a := by
  let σ := initEnv (extent a) ((words a).length :: words a)
  have hBounded : σ.InpBounded B := by
    intro u hu
    simp only [σ, initEnv, List.mem_cons] at hu
    exact hu.elim (fun h => h ▸ hLength) (fun h => (hWords u h).trans_lt hMB)
  have hMarketWords : ∀ u ∈ RationalMarketInputRAM.words a.market, u ≤ M := by
    intro u hu
    exact hWords u (List.mem_append_left _ hu)
  have hCertificateWords : ∀ u ∈ encodeCertificate (.optimal a.primal a.dual), u ≤ M := by
    intro u hu
    exact hWords u (List.mem_append_right _ hu)
  have hPayloadWords : ∀ u ∈ encodeVector (flatOptimalPayload a.primal a.dual), u ≤ M := by
    intro u hu
    exact hCertificateWords u (by rw [encodeOptimalCertificate_flat]; simp [hu])
  have hCertificateLength : (encodeCertificate (.optimal a.primal a.dual)).length < B := by
    simp only [words, List.length_append] at hLength
    omega
  have hDual : ∀ r, Height (a.dual r) M := by
    intro r
    have h := FairDivision.FE.rationalPareto_optimalPayload_height_of_reply_words
      a.primal a.dual M hCertificateWords (Fin.natAdd (Fintype.card (CommonLPVar a.market.agents)) r)
    simpa [flatOptimalPayload] using h
  have hw := CommonLPFreshQueryResources.matrix_height a.market.values
    (fun u hu => hMarketWords u (by simp [RationalMarketInputRAM.words, hu]))
  have hx := CommonLPFreshQueryResources.matrix_height a.market.allocation
    (fun u hu => hMarketWords u (by simp [RationalMarketInputRAM.words, hu]))
  have hInput := RationalMarketInputRAM.program_prefix_spec a.market
    (encodeCertificate (.optimal a.primal a.dual)) B M (by omega) hMB hM
    (by omega) hLength hWords
  have hRead := RecoveryOptimalReplyRAM.readOptimalReplyTailRAM_spec "fe.common.reply"
    a.primal a.dual B M (by omega) hMB hM
    (by rw [var_card, row_card]; omega) hCertificateLength hPayloadWords
  have hCopy := copyCommonDualBanksRAM_spec a.primal a.dual B (by omega) hDim hMB hDual
  have hEmit := emit_spec a B M (by omega) hMB (by omega) hw hx hDual
  obtain ⟨υ, hInputRun, hWυ, hXυ, hAυ, hA2υ, hReplyInput, hRemaining, hValid, hBoundedυ, hOutυ⟩ :=
    hInput σ ⟨rfl, hBounded, by
      intro port hPort
      change port ∈ sourceArrays at hPort
      simp [σ, initEnv, extent, hPort]⟩
  obtain ⟨θ, hDimsRun, hCols, hRows⟩ :=
    prepareReplyDimensions_spec a.market.agents B hB hDim υ ⟨hAυ, hA2υ⟩
  have hToDims := hInputRun.seq hDimsRun
  have hCapθ (port : String) : (θ.arrs port).length = extent a port :=
    (run_array_length hToDims port).trans (by simp [σ, initEnv])
  have hReplyθ := (hDimsRun.frame_inp (by decide)).trans hReplyInput
  have hBoundedθ : θ.InpBounded B := by
    simpa only [Env.InpBounded, hDimsRun.frame_inp (by decide)] using hBoundedυ
  obtain ⟨ψ, hReplyRun, hPayload, _, _, _, _, _, _⟩ := hRead θ
    ⟨(hCapθ "fe.common.reply.s").trans (by simp [extent, sourceArrays, replyArrays]),
      (hCapθ "fe.common.reply.n").trans (by simp [extent, sourceArrays, replyArrays]),
      (hCapθ "fe.common.reply.d").trans (by simp [extent, sourceArrays, replyArrays]),
      hReplyθ, (hDimsRun.frame_var "input.remaining" (by decide)).trans hRemaining,
      (hDimsRun.frame_var "input.valid" (by decide)).trans hValid, hBoundedθ, hCols, hRows⟩
  have hToPayload := hDimsRun.seq hReplyRun
  have hCapψ (port : String) (hPort : port ∈ dualArrays) :
      (ψ.arrs port).length = a.market.agents := by
    rw [run_array_length hReplyRun port, hCapθ]
    have hSource : port ∉ sourceArrays := by
      simp only [dualArrays, List.mem_cons, List.not_mem_nil, or_false] at hPort
      rcases hPort with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hReply : port ∉ replyArrays := by
      simp only [dualArrays, List.mem_cons, List.not_mem_nil, or_false] at hPort
      rcases hPort with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [extent, if_neg hSource, if_neg hReply, if_pos hPort]
  obtain ⟨δ, hCopyRun, hXi, _, hAlpha, _, hAδ, hA2δ⟩ := hCopy ψ
    ⟨hPayload, hCapψ _ (by decide), hCapψ _ (by decide), hCapψ _ (by decide),
      hCapψ _ (by decide), hCapψ _ (by decide), hCapψ _ (by decide),
      hCapψ _ (by decide), hCapψ _ (by decide), hCapψ _ (by decide),
      (hToPayload.frame_var "fe.a" (by decide)).trans hAυ,
      (hToPayload.frame_var "fe.a2" (by decide)).trans hA2υ⟩
  have hBeforeEmit := hDimsRun.seq (hReplyRun.seq hCopyRun)
  have hWδ := represents_frame hBeforeEmit "fe.recovery.w" _ hWυ
    (by decide) (by decide) (by decide)
  have hXδ := represents_frame hBeforeEmit "fe.recovery.x" _ hXυ
    (by decide) (by decide) (by decide)
  obtain ⟨τ, hEmitRun, hAnswer⟩ := hEmit δ ⟨hWδ, hXδ, hAlpha, hXi, hAδ, hA2δ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa only [program, programCost, Nat.add_assoc] using
      hInputRun.seq (hDimsRun.seq (hReplyRun.seq (hCopyRun.seq hEmitRun)))
  · have hOutδ : δ.out = [] := (hBeforeEmit.out_eq (by decide)).trans hOutυ
    simpa only [hOutδ, List.nil_append] using hAnswer

end CommonDualFrameRAM
end FairDivision.FE.Hardness
