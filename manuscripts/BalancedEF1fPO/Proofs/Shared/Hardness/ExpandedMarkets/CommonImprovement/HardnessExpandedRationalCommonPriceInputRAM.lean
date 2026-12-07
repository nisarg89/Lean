import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMarketInputRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPFreshQueryResources
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoReplyHeight
import Lax109476Proofs.RamReadArray
import Lax109476Proofs.RamEllipsoidUpdate
import Mathlib.Tactic

/-!
# Read the literal market and its actual dual data

This is the next isolated arithmetic stage's input format. Its two
extra vectors are the exact weights and potentials written by the
common-dual frame parser. The physical reader uses the same canonical
rational-array parser for both vectors.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CommonPriceInputRAM

open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.RAMArrayLengthPreservation

structure Input where
  market : CommonLPFreshQueryResources.Domain
  alpha : Fin market.1.agents → ℚ
  xi : Fin market.1.agents → ℚ

def words (a : Input) : List ℕ :=
  RationalMarketInputRAM.words a.market.1 ++ encodeVector a.alpha ++ encodeVector a.xi

/-- Only input data; the maximum scan and all expenditure arithmetic
are subsequently calculated by their own fixed commands. -/
def Data (a : Input) (σ : Env) : Prop :=
  Represents "fe.recovery.w" (RationalMatrixRows.flat a.market.1.values) σ ∧
  Represents "fe.recovery.x" (RationalMatrixRows.flat a.market.1.allocation) σ ∧
  Represents "fe.common.alpha" (List.ofFn a.alpha) σ ∧
  Represents "fe.common.xi" (List.ofFn a.xi) σ ∧
  σ.vars "fe.a" = a.market.1.agents ∧
  σ.vars "fe.a2" = a.market.1.agents * a.market.1.agents

def program : Com :=
  .seq RationalMarketInputRAM.program
    (.seq (.assign "vec.n" (.var "fe.a"))
      (.seq (Lax109476Proofs.RamReadArray.readArray "fe.common.alpha")
        (Lax109476Proofs.RamReadArray.readArray "fe.common.xi")))

def programCost (A M : ℕ) : ℕ :=
  RationalMarketInputRAM.programCost A M + 2 +
    ((36 * M.size + 115) * A + 24) + ((36 * M.size + 115) * A + 24)

/-- Literal canonical input, represented data and no residual unread words. -/
theorem program_prefix_spec (a : Input) (tail : List ℕ) (B M : ℕ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hDim : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < B)
    (hLength : (words a ++ tail).length < B)
    (hWords : ∀ u ∈ words a ++ tail, u ≤ M) :
    Spec B
      (fun σ => σ.inp = (words a ++ tail).length :: (words a ++ tail) ∧ σ.InpBounded B ∧
        (∀ name ∈ ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
          "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"],
          (σ.arrs name).length = a.market.1.agents * a.market.1.agents) ∧
        (∀ name ∈ ["fe.common.alpha.s", "fe.common.alpha.n", "fe.common.alpha.d",
          "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d"],
          (σ.arrs name).length = a.market.1.agents))
      program (fun σ τ => Data a τ ∧ τ.inp = tail ∧ τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧ τ.out = σ.out)
      (programCost a.market.1.agents M) := by
  let A := a.market.1.agents
  let xiWords := encodeVector a.xi ++ tail
  let suffix := encodeVector a.alpha ++ xiWords
  let marketWords := RationalMarketInputRAM.words a.market.1
  have hnB : A < B := by dsimp [A]; omega
  have hFull : (marketWords ++ suffix).length < B := by
    simpa only [words, marketWords, suffix, xiWords, List.append_assoc] using hLength
  have hSuffixLength : suffix.length < B := by
    exact (show suffix.length ≤ (marketWords ++ suffix).length by simp only [List.length_append]; omega).trans_lt hFull
  have hXiLength : xiWords.length < B := by
    exact (show xiWords.length ≤ suffix.length by simp only [suffix, List.length_append]; omega).trans_lt hSuffixLength
  have hFullWords : ∀ u ∈ marketWords ++ suffix, u ≤ M := by
    simpa only [words, marketWords, suffix, xiWords, List.append_assoc] using hWords
  have hSuffixWords : ∀ u ∈ suffix, u ≤ M := fun u hu => hFullWords u (List.mem_append_right _ hu)
  have hXiWords : ∀ u ∈ xiWords, u ≤ M := fun u hu => hSuffixWords u (List.mem_append_right _ hu)
  intro σ ⟨hTape, hBound, hMarketCap, hVectorCap⟩
  have hFullTape : σ.inp = (marketWords ++ suffix).length :: (marketWords ++ suffix) := by
    simpa only [words, marketWords, suffix, xiWords, List.append_assoc] using hTape
  obtain ⟨υ, hMarketRun, hW, hX, hAυ, hA2υ, hSuffix, hRemaining, hValid, hBounded, _⟩ :=
    (RationalMarketInputRAM.program_prefix_spec a.market.1 suffix B M hB hMB hM hDim
      hFull hFullWords) σ ⟨hFullTape, hBound, hMarketCap⟩
  let ready := υ.setVar "vec.n" A
  have hEval : (Expr.var "fe.a").evalB B υ = some A :=
    evalB_var_iff.mpr ⟨hAυ.symm, hAυ ▸ hnB⟩
  have hCount : Run B (.assign "vec.n" (.var "fe.a")) υ ready 2 := Run.assign hEval
  have hBeforeAlpha := hMarketRun.seq hCount
  have alength (name : String) (hname : name ∈ ["fe.common.alpha.s", "fe.common.alpha.n",
      "fe.common.alpha.d", "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d"]) :
      (ready.arrs name).length = A :=
    (run_array_length hBeforeAlpha name).trans (hVectorCap name hname)
  obtain ⟨θ, hAlphaRun, hAlpha, hXiInput, hXiCount, hXiValid, hXiBound, hVecθ⟩ :=
    (Lax109476Proofs.RamReadArray.readArray_valid_spec B M A "fe.common.alpha" suffix a.alpha
      xiWords hB hMB hM hnB hSuffixLength hSuffixWords (readVector_encode A a.alpha xiWords))
      ready ⟨alength _ (by simp), alength _ (by simp), alength _ (by simp),
        hSuffix, by simpa [ready] using hRemaining, by simpa [ready] using hValid,
        hBounded, by simp [ready]⟩
  have xlength (name : String) (hname : name ∈ ["fe.common.alpha.s", "fe.common.alpha.n",
      "fe.common.alpha.d", "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d"]) :
      (θ.arrs name).length = A :=
    (run_array_length hAlphaRun name).trans (alength name hname)
  obtain ⟨τ, hXiRun, hXi, hTail, hTailCount, hTailValid, hTailBound, _⟩ :=
    (Lax109476Proofs.RamReadArray.readArray_valid_spec B M A "fe.common.xi" xiWords a.xi
      tail hB hMB hM hnB hXiLength hXiWords (readVector_encode A a.xi tail))
      θ ⟨xlength _ (by simp), xlength _ (by simp), xlength _ (by simp),
        hXiInput, hXiCount, hXiValid, hXiBound, hVecθ⟩
  have hSuffixRun := hCount.seq (hAlphaRun.seq hXiRun)
  have hWτ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hSuffixRun
    "fe.recovery.w" _ hW (by decide) (by decide) (by decide)
  have hXτ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hSuffixRun
    "fe.recovery.x" _ hX (by decide) (by decide) (by decide)
  have hAlphaτ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hXiRun
    "fe.common.alpha" _ hAlpha (by decide) (by decide) (by decide)
  have hRun : Run B program σ τ (programCost A M) := by
    simpa only [program, programCost, Nat.add_assoc] using hMarketRun.seq hSuffixRun
  exact ⟨τ, hRun, ⟨hWτ, hXτ, hAlphaτ, hXi,
    (hSuffixRun.frame_var "fe.a" (by decide)).trans hAυ,
    (hSuffixRun.frame_var "fe.a2" (by decide)).trans hA2υ⟩,
    hTail, hTailCount, hTailValid, hTailBound, hRun.out_eq (by decide)⟩

theorem program_spec (a : Input) (B M : ℕ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hDim : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < B)
    (hLength : (words a).length < B)
    (hWords : ∀ u ∈ words a, u ≤ M) :
    Spec B
      (fun σ => σ.inp = (words a).length :: words a ∧ σ.InpBounded B ∧
        (∀ name ∈ ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
          "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"],
          (σ.arrs name).length = a.market.1.agents * a.market.1.agents) ∧
        (∀ name ∈ ["fe.common.alpha.s", "fe.common.alpha.n", "fe.common.alpha.d",
          "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d"],
          (σ.arrs name).length = a.market.1.agents))
      program (fun σ τ => Data a τ ∧ τ.inp = [] ∧ τ.out = σ.out)
      (programCost a.market.1.agents M) := by
  intro σ hσ
  obtain ⟨τ, hRun, hData, hEmpty, _, _, _, hOut⟩ :=
    (program_prefix_spec a [] B M hB hMB hM hDim
      (by simpa using hLength) (by simpa using hWords)) σ
      (by simpa only [List.append_nil] using hσ)
  exact ⟨τ, hRun, hData, hEmpty, hOut⟩

/-- Every coordinate cap can be obtained from the actual input words. -/
theorem heights (a : Input) (M : ℕ) (hWords : ∀ u ∈ words a, u ≤ M) :
    (∀ i g, Height (a.market.1.values i g) M) ∧
    (∀ i g, Height (a.market.1.allocation i g) M) ∧
    (∀ i, Height (a.alpha i) M) ∧ (∀ i, Height (a.xi i) M) := by
  have hMarket : ∀ u ∈ RationalMarketInputRAM.words a.market.1, u ≤ M := by
    intro u hu
    exact hWords u (by simp [words, hu])
  refine ⟨CommonLPFreshQueryResources.matrix_height _
      (fun u hu => hMarket u (by simp [RationalMarketInputRAM.words, hu])),
    CommonLPFreshQueryResources.matrix_height _
      (fun u hu => hMarket u (by simp [RationalMarketInputRAM.words, hu])),
    FairDivision.FE.rationalPareto_encodeVector_height _ M
      (fun u hu => hWords u (by simp [words, hu])),
    FairDivision.FE.rationalPareto_encodeVector_height _ M
      (fun u hu => hWords u (by simp [words, hu]))⟩

end CommonPriceInputRAM
end FairDivision.FE.Hardness
