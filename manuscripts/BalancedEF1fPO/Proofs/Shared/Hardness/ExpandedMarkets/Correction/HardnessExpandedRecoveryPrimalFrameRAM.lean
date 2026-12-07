import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryDataPortsRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryOptimalReplyTailRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryReplyMatrixLayout
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSquareDataWriterRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoReplyHeight
import Lax109476Proofs.RamEllipsoidUpdate
import Mathlib.Tactic

/-!
# Shared actual-primal frame reader for both recovery LPs

The original source record is retained beside the actual solver reply.
This fixed reader parses the record and certificate, copies precisely
the allocation prefix of its primal, and writes the same source record
with that matrix replaced. Column completion and support correction
share this proof and all physical parsing/copying/serialization code.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryPrimalFrameRAM

open FairDivision.Optimization
open Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidUpdate (represents_frame)
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamFrame
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

inductive Kind where
  | column
  | correction
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.column, .correction}
  complete kind := by cases kind <;> simp

def rows (kind : Kind) (n : ℕ) : ℕ :=
  match kind with
  | .column => Fintype.card (SourceColumnLP.Constraint n)
  | .correction => Fintype.card (SupportCorrectionLP.Constraint n)

def cols (kind : Kind) (n : ℕ) : ℕ :=
  match kind with
  | .column => Fintype.card (SourceColumnLP.Variable n)
  | .correction => Fintype.card (SupportCorrectionLP.Variable n)

theorem prefixLength (kind : Kind) (n : ℕ) : n * n ≤ cols kind n := by
  cases kind
  · exact RecoveryReplyMatrixLayout.column_prefix_length n
  · exact RecoveryReplyMatrixLayout.correction_prefix_length n

structure Input (kind : Kind) where
  source : RecoveryDataPortsRAM.Input
  primal : Fin (cols kind source.market.1.agents) → ℚ
  dual : Fin (rows kind source.market.1.agents) → ℚ

def allocation {kind : Kind} (a : Input kind) :
    Fin a.source.market.1.agents → Fin a.source.market.1.agents → ℚ :=
  fun i g => a.primal (Fin.castLE (prefixLength kind a.source.market.1.agents)
    (finProdFinEquiv (i, g)))

def updated {kind : Kind} (a : Input kind) : RecoveryDataPortsRAM.Input where
  market := ⟨{ a.source.market.1 with allocation := allocation a }, a.source.market.2⟩
  alpha := a.source.alpha
  xi := a.source.xi

def words {kind : Kind} (a : Input kind) : List ℕ :=
  CommonPriceInputRAM.words a.source ++ encodeCertificate (.optimal a.primal a.dual)

def answer {kind : Kind} (a : Input kind) : List ℕ := CommonPriceInputRAM.words (updated a)

private def matrixArrays : List String :=
  ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
    "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d",
    "fe.recovery.Y.s", "fe.recovery.Y.n", "fe.recovery.Y.d"]
private def vectorArrays : List String :=
  ["fe.common.alpha.s", "fe.common.alpha.n", "fe.common.alpha.d",
    "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d"]
private def replyArrays : List String :=
  ["fe.recovery.reply.s", "fe.recovery.reply.n", "fe.recovery.reply.d"]

def extent {kind : Kind} (a : Input kind) (name : String) : ℕ :=
  if name ∈ matrixArrays then a.source.market.1.agents * a.source.market.1.agents
  else if name ∈ vectorArrays then a.source.market.1.agents
  else if name ∈ replyArrays then cols kind a.source.market.1.agents + rows kind a.source.market.1.agents
  else 0

/-- Both instances calculate their dimensions from the parsed n and n². -/
def prepareDimensions : Kind → Com
  | .column =>
    .seq (.assign "fe.n2" (.var "fe.a2"))
      (.seq (.assign "fe.cols" (.add (.var "fe.a2") (.var "fe.a")))
        (.assign "fe.rows"
          (.add (.add (.mul (.var "fe.a") (.lit 2)) (.mul (.var "fe.a2") (.lit 2)))
            (.add (.mul (.var "fe.a") (.lit 2)) (.lit 1)))))
  | .correction =>
    .seq (.assign "fe.n2" (.var "fe.a2"))
      (.seq (.assign "fe.cols" (.add (.var "fe.a2") (.var "fe.a2")))
        (.assign "fe.rows" (.add (.mul (.var "fe.a") (.lit 4))
          (.add (.mul (.var "fe.a2") (.lit 3)) (.lit 1)))))

private theorem prepareDimensions_spec (kind : Kind) (n B : ℕ)
    (hDim : cols kind n + rows kind n + n * n + n + 10 < B) :
    Spec B (fun σ => σ.vars "fe.a" = n ∧ σ.vars "fe.a2" = n * n)
      (prepareDimensions kind)
      (fun _ τ => τ.vars "fe.cols" = cols kind n ∧
        τ.vars "fe.rows" = rows kind n ∧ τ.vars "fe.n2" = n * n) 20 := by
  intro σ hσ
  cases kind <;> run_vcg
  all_goals simp_all [prepareDimensions, cols, rows, SourceColumnLP.row_card,
    SourceColumnLP.var_card, SupportCorrectionLP.row_card, SupportCorrectionLP.var_card,
    Bop.apply_add, Bop.apply_mul]
  all_goals omega

def program (kind : Kind) : Com :=
  .seq CommonPriceInputRAM.program
    (.seq (prepareDimensions kind)
      (.seq (RecoveryOptimalReplyRAM.readOptimalReplyTailRAM "fe.recovery.reply")
        (.seq (RecoveryOptimalReplyRAM.copyAllocationPrefixRAM "fe.recovery.reply")
          (FairDivision.FE.RationalSquareDataWriterRAM.program
            "fe.recovery.w" "fe.recovery.Y" "fe.common.alpha" "fe.common.xi"))))

def programCost (kind : Kind) (n M : ℕ) : ℕ :=
  CommonPriceInputRAM.programCost n M + 20 +
    RecoveryOptimalReplyRAM.readOptimalReplyTailCost (rows kind n) (cols kind n) M +
    RecoveryOptimalReplyRAM.copyAllocationPrefixCost n +
    FairDivision.FE.RationalSquareDataWriterRAM.cost n

/-- Prefix interpretation agrees with the source-column solver's own decoder. -/
theorem allocation_column (a : Input .column) :
    allocation a = SourceColumnLP.completed a.primal := by
  funext i g
  apply congrArg a.primal
  apply Fin.ext
  simp [allocation, SourceColumnLP.completed, SourceColumnLP.entryVar_index,
    finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- The same prefix interpretation agrees with the correction solver's decoder. -/
theorem allocation_correction (a : Input .correction) :
    allocation a = SupportCorrectionLP.corrected a.primal := by
  funext i g
  apply congrArg a.primal
  apply Fin.ext
  simp [allocation, SupportCorrectionLP.corrected, SupportCorrectionLP.correctedVar_index,
    finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- The copied prefix is bounded by the literal optimal payload words. -/
theorem allocation_height {kind : Kind} (a : Input kind) (M : ℕ)
    (hWords : ∀ u ∈ encodeCertificate (.optimal a.primal a.dual), u ≤ M) :
    ∀ i g, Height (allocation a i g) M := by
  intro i g
  have h := FairDivision.FE.rationalPareto_optimalPayload_height_of_reply_words
    a.primal a.dual M hWords
    (Fin.castAdd (rows kind a.source.market.1.agents)
      (Fin.castLE (prefixLength kind a.source.market.1.agents) (finProdFinEquiv (i, g))))
  simpa [allocation, flatOptimalPayload] using h

/-- Complete literal input/certificate parsing and context-retaining output. -/
theorem from_initEnv {kind : Kind} (a : Input kind) (B M : ℕ)
    (hB : 4 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hDim : cols kind a.source.market.1.agents + rows kind a.source.market.1.agents +
      a.source.market.1.agents * a.source.market.1.agents + a.source.market.1.agents + 10 < B)
    (hLength : (words a).length < B) (hWords : ∀ u ∈ words a, u ≤ M) :
    ∃ τ, Run B (program kind) (initEnv (extent a) ((words a).length :: words a)) τ
      (programCost kind a.source.market.1.agents M) ∧ τ.out = answer a := by
  let n := a.source.market.1.agents
  have hWriterDim : n * n + n + 1 < B := by
    dsimp [n]
    omega
  let σ := initEnv (extent a) ((words a).length :: words a)
  have hSourceWords : ∀ u ∈ CommonPriceInputRAM.words a.source, u ≤ M := by
    intro u hu
    exact hWords u (List.mem_append_left _ hu)
  have hReplyWords : ∀ u ∈ encodeCertificate (.optimal a.primal a.dual), u ≤ M := by
    intro u hu
    exact hWords u (List.mem_append_right _ hu)
  have hReplyLength : (encodeCertificate (.optimal a.primal a.dual)).length < B := by
    simp only [words, List.length_append] at hLength
    omega
  have hPayloadWords : ∀ u ∈ encodeVector (flatOptimalPayload a.primal a.dual), u ≤ M := by
    intro u hu
    exact hReplyWords u (by rw [encodeOptimalCertificate_flat]; simp [hu])
  have hBounded : σ.InpBounded B := by
    intro u hu
    simp only [σ, initEnv, List.mem_cons] at hu
    exact hu.elim (fun h => h ▸ hLength) (fun h => (hWords u h).trans_lt hMB)
  rcases CommonPriceInputRAM.heights a.source M hSourceWords with ⟨hU, _, hQ, hMeta⟩
  have hNew := allocation_height a M hReplyWords
  have hRead := CommonPriceInputRAM.program_prefix_spec a.source
    (encodeCertificate (.optimal a.primal a.dual)) B M (by omega) hMB hM
    (by omega) hLength hWords
  obtain ⟨υ, hInput, hData, hReply, hRemaining, hValid, hBoundedυ, hOutυ⟩ := hRead σ
    ⟨rfl, hBounded,
      by simp [σ, initEnv, extent, matrixArrays],
      by simp [σ, initEnv, extent, matrixArrays, vectorArrays]⟩
  rcases hData with ⟨hUυ, _, hQυ, hMetaυ, hnυ, hn2υ⟩
  have hDimensions := spec_with_fields
    ["fe.a", "fe.a2", "input.remaining", "input.valid"]
    (prepareDimensions_spec kind n B hDim)
    (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> cases kind <;> decide)
    (by cases kind <;> decide)
  obtain ⟨η, hSetDims, ⟨hColsη, hRowsη, hN2η⟩, hFieldsη, _⟩ :=
    hDimensions υ ⟨hnυ, hn2υ⟩
  have hPrefixRun := hInput.seq hSetDims
  have hPayload := spec_with_write_frame ["fe.a", "fe.a2", "fe.n2"]
    (RecoveryOptimalReplyRAM.readOptimalReplyTailRAM_spec "fe.recovery.reply"
      a.primal a.dual B M (by omega) hMB hM (by omega) hReplyLength hPayloadWords)
    (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨θ, hParse, ⟨hPayloadθ, _, _, _, _, _, _⟩, hFieldsθ, _⟩ :=
    hPayload η ⟨by rw [run_array_length hPrefixRun _]; simp [σ, initEnv, extent, matrixArrays, vectorArrays, replyArrays],
      by rw [run_array_length hPrefixRun _]; simp [σ, initEnv, extent, matrixArrays, vectorArrays, replyArrays],
      by rw [run_array_length hPrefixRun _]; simp [σ, initEnv, extent, matrixArrays, vectorArrays, replyArrays],
      (hSetDims.frame_inp (by cases kind <;> decide)).trans hReply,
      (hFieldsη _ (by simp)).trans hRemaining,
      (hFieldsη _ (by simp)).trans hValid,
      by simpa only [Env.InpBounded, hSetDims.frame_inp (by cases kind <;> decide)] using hBoundedυ,
      hColsη, hRowsη⟩
  have hUntilPayload := hPrefixRun.seq hParse
  have hPrefixCoords : ∀ t : Fin (n * n),
      a.primal (Fin.castLE (prefixLength kind n) t) =
        allocation a (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
    intro t
    let index : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
    change a.primal (Fin.castLE (prefixLength kind n) t) =
      a.primal (Fin.castLE (prefixLength kind n) (index (index.symm t)))
    rw [index.apply_symm_apply]
  have hDisjoint : Lax109476Proofs.RamCopy.Disjoint "fe.recovery.reply" "fe.recovery.Y" := by
    intro x hx y hy
    simp only [Lax109476Proofs.RamCopy.suffixes, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  obtain ⟨ρ, hCopy, hNewρ⟩ :=
    (RecoveryOptimalReplyRAM.copyAllocationPrefixRAM_spec "fe.recovery.reply"
      a.primal a.dual (allocation a) (prefixLength kind n) hPrefixCoords B
      (by omega) hMB (by omega) hNew hDisjoint)
      θ ⟨hPayloadθ,
        by rw [run_array_length hUntilPayload _]; simp [σ, initEnv, extent, matrixArrays],
        by rw [run_array_length hUntilPayload _]; simp [σ, initEnv, extent, matrixArrays],
        by rw [run_array_length hUntilPayload _]; simp [σ, initEnv, extent, matrixArrays],
        (hFieldsθ _ (by simp)).trans hN2η⟩
  have hAfterInput := hSetDims.seq (hParse.seq hCopy)
  have hUρ := represents_frame hAfterInput "fe.recovery.w" _ hUυ
    (by cases kind <;> decide) (by cases kind <;> decide) (by cases kind <;> decide)
  have hQρ := represents_frame hAfterInput "fe.common.alpha" _ hQυ
    (by cases kind <;> decide) (by cases kind <;> decide) (by cases kind <;> decide)
  have hMetaρ := represents_frame hAfterInput "fe.common.xi" _ hMetaυ
    (by cases kind <;> decide) (by cases kind <;> decide) (by cases kind <;> decide)
  have hnρ : ρ.vars "fe.a" = n :=
    (hAfterInput.frame_var _ (by cases kind <;> decide)).trans hnυ
  have hn2ρ : ρ.vars "fe.a2" = n * n :=
    (hAfterInput.frame_var _ (by cases kind <;> decide)).trans hn2υ
  obtain ⟨τ, hEmit, hOutτ⟩ :=
    (FairDivision.FE.RationalSquareDataWriterRAM.program_spec (updated a)
      "fe.recovery.w" "fe.recovery.Y" "fe.common.alpha" "fe.common.xi"
      B M (by omega) hMB hWriterDim hU hNew hQ hMeta)
      ρ ⟨hUρ, hNewρ, hQρ, hMetaρ, hnρ, hn2ρ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa only [program, programCost, updated, σ, Nat.add_assoc] using
      hInput.seq (hSetDims.seq (hParse.seq (hCopy.seq hEmit)))
  · rw [hOutτ, hAfterInput.out_eq (by cases kind <;> decide), hOutυ]
    simp [σ, initEnv, answer]

end RecoveryPrimalFrameRAM
end FairDivision.FE.Hardness
