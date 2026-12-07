import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonPriceInputRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedMinimalPriceFromDualRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedMaximumSpendingRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryScalarArrayRAM
import Lax109476Proofs.RamWriteVector
import Lax109476Proofs.RamEncoding
import Lax109476Proofs.RamEllipsoidUpdate
import Mathlib.Tactic

/-!
# Initialized minimal-price and largest-expenditure computation

The input is precisely the market plus the two actual dual banks emitted
by the common-gain call. The fixed program reads them, computes the
manuscript's minimal nonnegative prices and largest expenditure, and
serializes those computed data with the original market and allocation.
There is no supplied price vector or supplied maximizing buyer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CommonPriceFreshRAM

open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RamFrame
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.RAMArrayLengthPreservation

abbrev Input := CommonPriceInputRAM.Input

def prices (a : Input) : Fin a.market.1.agents → ℚ :=
  RationalCommonLP.minimalPriceRat a.market.2 a.market.1.values a.alpha a.xi

def maximumSpending (a : Input) : ℚ :=
  MaximumSpendingRAM.maximumSpendingRat (prices a) a.market.1.allocation

def answer (a : Input) : List ℕ :=
  RationalMarketInputRAM.words a.market.1 ++ encodeVector (prices a) ++
    encodeRational (maximumSpending a)

private def squareArrays : List String :=
  ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
    "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d",
    "recipient.values.s", "recipient.values.n", "recipient.values.d",
    "recipient.scores.s", "recipient.scores.n", "recipient.scores.d"]

private def vectorArrays : List String :=
  ["fe.common.alpha.s", "fe.common.alpha.n", "fe.common.alpha.d",
    "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d",
    "recipient.beta.s", "recipient.beta.n", "recipient.beta.d",
    "recipient.zeta.s", "recipient.zeta.n", "recipient.zeta.d",
    "fe.common.price.s", "fe.common.price.n", "fe.common.price.d"]

def extent (a : Input) (name : String) : ℕ :=
  if name ∈ squareArrays then a.market.1.agents * a.market.1.agents
  else if name ∈ vectorArrays then a.market.1.agents else 0

def emit : Com :=
  .seq (.write (.var "fe.a"))
    (.seq (.assign "output.count" (.var "fe.a2"))
      (.seq (Lax109476Proofs.RamWriteVector.writePrefix "fe.recovery.w")
        (.seq (Lax109476Proofs.RamWriteVector.writePrefix "fe.recovery.x")
          (.seq (.assign "output.count" (.var "fe.a"))
            (.seq (Lax109476Proofs.RamWriteVector.writePrefix "fe.common.price")
              (.seq (RecoveryScalarArrayRAM.scalarToResult "fe.common.bmax")
                Lax109476Proofs.RamEncoding.writeReducedFraction))))))

def emitCost (A : ℕ) : ℕ :=
  2 + 2 + (35 * (A * A) + 6) + (35 * (A * A) + 6) +
    2 + (35 * A + 6) + 6 + 10

private theorem emit_spec (a : Input) (B H : ℕ)
    (hB : 1 < B) (hHB : H < B)
    (hDim : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < B)
    (hw : ∀ i g, Height (a.market.1.values i g) H)
    (hx : ∀ i g, Height (a.market.1.allocation i g) H)
    (hp : ∀ g, Height (prices a g) H) (hb : Height (maximumSpending a) H) :
    Spec B
      (fun σ => Represents "fe.recovery.w" (RationalMatrixRows.flat a.market.1.values) σ ∧
        Represents "fe.recovery.x" (RationalMatrixRows.flat a.market.1.allocation) σ ∧
        Represents "fe.common.price" (List.ofFn (prices a)) σ ∧
        Value "fe.common.bmax" (maximumSpending a) σ ∧
        σ.vars "fe.a" = a.market.1.agents ∧
        σ.vars "fe.a2" = a.market.1.agents * a.market.1.agents)
      emit (fun σ τ => τ.out = σ.out ++ answer a) (emitCost a.market.1.agents) := by
  have hW := Lax109476Proofs.RamWriteVector.writePrefix_spec
    B H (a.market.1.agents * a.market.1.agents) "fe.recovery.w"
    (RationalMatrixRows.flat a.market.1.values) hB hHB (by omega)
    (by simp [RationalMatrixRows.flat])
    (by intro q hq; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq; exact hw _ _)
  have hX := Lax109476Proofs.RamWriteVector.writePrefix_spec
    B H (a.market.1.agents * a.market.1.agents) "fe.recovery.x"
    (RationalMatrixRows.flat a.market.1.allocation) hB hHB (by omega)
    (by simp [RationalMatrixRows.flat])
    (by intro q hq; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq; exact hx _ _)
  have hP := Lax109476Proofs.RamWriteVector.writePrefix_spec B H a.market.1.agents
    "fe.common.price" (List.ofFn (prices a)) hB hHB (by omega) (by simp)
    (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hp g)
  have hScalar := RecoveryScalarArrayRAM.scalarToResult_spec
    "fe.common.bmax" (maximumSpending a) B H hB hHB hb (by
      intro s hs t ht
      simp only [Lax109476Proofs.RamCopy.suffixes, List.mem_cons, List.not_mem_nil, or_false] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide)
  have hScalarWrite := Lax109476Proofs.RamEncoding.writeReducedFraction_spec
    B (maximumSpending a) hB (hb.1.trans_lt hHB) (hb.2.trans_lt hHB)
  let A := a.market.1.agents
  have hAB : A < B := by dsimp [A]; omega
  have hA2B : A * A < B := by dsimp [A]; omega
  intro σ ⟨hWσ, hXσ, hPσ, hMaxσ, hAσ, hA2σ⟩
  let header := { σ with out := σ.out ++ [A] }
  have hHeaderEval : (Expr.var "fe.a").evalB B σ = some A :=
    evalB_var_iff.mpr ⟨hAσ.symm, hAσ ▸ hAB⟩
  have hHeader : Run B (.write (.var "fe.a")) σ header 2 := Run.write hHeaderEval
  let matrixReady := header.setVar "output.count" (A * A)
  have hSquareEval : (Expr.var "fe.a2").evalB B header = some (A * A) :=
    evalB_var_iff.mpr ⟨hA2σ.symm, hA2σ ▸ hA2B⟩
  have hSetMatrix : Run B (.assign "output.count" (.var "fe.a2")) header matrixReady 2 :=
    Run.assign hSquareEval
  obtain ⟨υ, hWriteW, hOutW⟩ := hW matrixReady ⟨hWσ, by simp [matrixReady, A]⟩
  have hBeforeX := hHeader.seq (hSetMatrix.seq hWriteW)
  have hXυ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hBeforeX
    "fe.recovery.x" _ hXσ (by decide) (by decide) (by decide)
  have hCountυ : υ.vars "output.count" = A * A :=
    (hWriteW.frame_var "output.count" (by decide)).trans (by simp [matrixReady])
  obtain ⟨θ, hWriteX, hOutX⟩ := hX υ ⟨hXυ, hCountυ⟩
  have hBeforeP := hBeforeX.seq hWriteX
  have hAθ : θ.vars "fe.a" = A := (hBeforeP.frame_var "fe.a" (by decide)).trans hAσ
  let vectorReady := θ.setVar "output.count" A
  have hVectorEval : (Expr.var "fe.a").evalB B θ = some A :=
    evalB_var_iff.mpr ⟨hAθ.symm, hAθ ▸ hAB⟩
  have hSetVector : Run B (.assign "output.count" (.var "fe.a")) θ vectorReady 2 :=
    Run.assign hVectorEval
  have hPReady := Lax109476Proofs.RamEllipsoidUpdate.represents_frame (hBeforeP.seq hSetVector)
    "fe.common.price" _ hPσ (by decide) (by decide) (by decide)
  obtain ⟨ξ, hWriteP, hOutP⟩ := hP vectorReady ⟨hPReady, by simp [vectorReady, A]⟩
  have hBeforeMax := hBeforeP.seq (hSetVector.seq hWriteP)
  have hMaxξ : Value "fe.common.bmax" (maximumSpending a) ξ := by
    simpa only [Value,
      hBeforeMax.frame_var ("fe.common.bmax" ++ ".s") (by decide),
      hBeforeMax.frame_var ("fe.common.bmax" ++ ".n") (by decide),
      hBeforeMax.frame_var ("fe.common.bmax" ++ ".d") (by decide)] using hMaxσ
  obtain ⟨ρ, hScalarLoad, hScalarValue⟩ := hScalar ξ hMaxξ
  obtain ⟨τ, hWriteScalar, hOutScalar⟩ := hScalarWrite ρ hScalarValue
  refine ⟨τ, ?_, ?_⟩
  · simpa only [emit, emitCost, A, Nat.add_assoc] using
      hHeader.seq (hSetMatrix.seq (hWriteW.seq (hWriteX.seq
        (hSetVector.seq (hWriteP.seq (hScalarLoad.seq hWriteScalar))))))
  · change τ.out = σ.out ++ answer a
    rw [hOutScalar, hScalarLoad.out_eq (by decide), hOutP, show vectorReady.out = θ.out by rfl,
      hOutX, hOutW, show matrixReady.out = σ.out ++ [A] by rfl]
    have hTakeMatrix (v : Fin A → Fin A → ℚ) :
        (RationalMatrixRows.flat v).take (A * A) = RationalMatrixRows.flat v :=
      List.take_of_length_le (by simp [RationalMatrixRows.flat_length])
    have hTakePrice : (List.ofFn (prices a)).take A = List.ofFn (prices a) :=
      List.take_of_length_le (by simp [A])
    simp only [hTakeMatrix, hTakePrice, RationalMatrixRows.flat_encodeRows, answer,
      RationalMarketInputRAM.words, encodeVector, A, List.nil_append, List.cons_append,
      List.append_assoc]

/-- A single command independent of the market dimension. -/
def program : Com :=
  .seq CommonPriceInputRAM.program
    (.seq MinimalPriceFromDualRAM.program
      (.seq MaximumSpendingRAM.program emit))

def programCost (A H : ℕ) : ℕ :=
  CommonPriceInputRAM.programCost A H + MinimalPriceFromDualRAM.programCost A H +
    MaximumSpendingRAM.programCost A (2 * H ^ 3) + emitCost A

/-- Every intermediate requirement is an explicit source-word or
arithmetic bound; the output is the manuscript's calculated data. -/
theorem from_initEnv (a : Input) (B H : ℕ)
    (hH : 1 ≤ H) (hHB : H < B)
    (hLength : (CommonPriceInputRAM.words a).length < B)
    (hWords : ∀ u ∈ CommonPriceInputRAM.words a, u ≤ H)
    (hPriceWidth : MinimalPriceFromDualRAM.WordBounds a.market.1.agents H B)
    (hArithmetic : 2 * (cap a.market.1.agents (2 * H ^ 3)) ^ 2 + 3 < B) :
    ∃ τ, Run B program
      (initEnv (extent a) ((CommonPriceInputRAM.words a).length :: CommonPriceInputRAM.words a))
      τ (programCost a.market.1.agents H) ∧ τ.out = answer a := by
  let A := a.market.1.agents
  let K := 2 * H ^ 3
  let C := cap A K
  have hK : 1 ≤ K := by
    have hPow := Nat.one_le_pow 3 H (Nat.zero_lt_one.trans_le hH)
    dsimp [K]
    omega
  have hHK : H ≤ K := by
    have hH2 : H ≤ H * H := Nat.le_mul_of_pos_right H hH
    have hH3 : H * H ≤ (H * H) * H := Nat.le_mul_of_pos_right _ hH
    dsimp [K]
    nlinarith
  have hKC : K ≤ C := (cap_ge A K hK).2
  have hCB : C < B := by dsimp [C] at *; nlinarith
  have hB : 2 < B := by nlinarith [hPriceWidth.maximum]
  rcases CommonPriceInputRAM.heights a H hWords with ⟨hw, hx, hAlpha, hXi⟩
  have hp : ∀ g, Height (prices a g) K := by
    intro g
    dsimp [prices]
    rw [← MinimalPricePrefix.done a.market.2]
    exact MinimalPricePrefix.height a.market.1.values a.alpha a.xi g A hH hw hAlpha hXi
  have hxK : ∀ i g, Height (a.market.1.allocation i g) K :=
    fun i g => height_mono _ (hx i g) hHK
  have hb : Height (maximumSpending a) C :=
    MaximumSpendingRAM.maximumSpending_height (prices a) a.market.1.allocation hK hp hxK
  let σ := initEnv (extent a)
    ((CommonPriceInputRAM.words a).length :: CommonPriceInputRAM.words a)
  have hInputBounded : σ.InpBounded B := by
    intro u hu
    simp only [σ, initEnv, List.mem_cons] at hu
    exact hu.elim (fun h => h ▸ hLength) (fun h => (hWords u h).trans_lt hHB)
  have hRead := CommonPriceInputRAM.program_spec a B H hB hHB hH
    hPriceWidth.dimensions hLength hWords
  have hPrice := MinimalPriceFromDualRAM.program_spec a.market.2 a.market.1.values a.alpha a.xi
    B hH hw hAlpha hXi hPriceWidth
  have hSpending := spec_with_fields ["fe.a2"]
    (MaximumSpendingRAM.program_spec (prices a) a.market.1.allocation B hK hp hxK
      hPriceWidth.dimensions hArithmetic)
    (by intro s hs; simp at hs; subst s; decide) (by decide)
  have hWrite := emit_spec a B C (by omega) hCB hPriceWidth.dimensions
    (fun i g => height_mono _ (hw i g) (hHK.trans hKC))
    (fun i g => height_mono _ (hx i g) (hHK.trans hKC))
    (fun g => height_mono _ (hp g) hKC) hb
  have hSourceCapacity : ∀ name ∈ ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
      "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"],
      (σ.arrs name).length = A * A := by
    intro name hname
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hname
    rcases hname with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [σ, initEnv, extent, squareArrays, A]
  have hDualCapacity : ∀ name ∈ ["fe.common.alpha.s", "fe.common.alpha.n", "fe.common.alpha.d",
      "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d"],
      (σ.arrs name).length = A := by
    intro name hname
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hname
    rcases hname with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [σ, initEnv, extent, squareArrays, vectorArrays, A]
  obtain ⟨υ, hInput, hData, hEmpty, hInputOut⟩ :=
    hRead σ ⟨rfl, hInputBounded, hSourceCapacity, hDualCapacity⟩
  rcases hData with ⟨hWυ, hXυ, hAlphaυ, hXiυ, hAυ, hA2υ⟩
  have hSquare (name : String) (hname : name ∈ squareArrays) :
      (υ.arrs name).length = A * A := by
    rw [run_array_length hInput name]
    simp [σ, initEnv, extent, hname, A]
  have hVector (name : String) (hname : name ∈ vectorArrays) :
      (υ.arrs name).length = A := by
    rw [run_array_length hInput name]
    simp only [vectorArrays, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hname
    rcases hname with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [σ, initEnv, extent, squareArrays, vectorArrays, A]
  obtain ⟨θ, hPrices, hPθ, hAθ, hA2θ⟩ :=
    hPrice υ ⟨hWυ, hAlphaυ, hXiυ,
      hSquare _ (by simp [squareArrays]), hSquare _ (by simp [squareArrays]),
      hSquare _ (by simp [squareArrays]),
      hVector _ (by simp [vectorArrays]), hVector _ (by simp [vectorArrays]),
      hVector _ (by simp [vectorArrays]),
      hVector _ (by simp [vectorArrays]), hVector _ (by simp [vectorArrays]),
      hVector _ (by simp [vectorArrays]),
      hSquare _ (by simp [squareArrays]), hSquare _ (by simp [squareArrays]),
      hSquare _ (by simp [squareArrays]),
      hVector _ (by simp [vectorArrays]), hVector _ (by simp [vectorArrays]),
      hVector _ (by simp [vectorArrays]), hAυ, hA2υ⟩
  have hWθ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hPrices
    "fe.recovery.w" _ hWυ (by decide) (by decide) (by decide)
  have hXθ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hPrices
    "fe.recovery.x" _ hXυ (by decide) (by decide) (by decide)
  obtain ⟨ρ, hSpend, ⟨hBmax, hArrays, hAρ⟩, hFields, _⟩ :=
    hSpending θ ⟨RationalMatrixRows.matrixRows_of_represents _ _ θ hXθ, hPθ, hAθ⟩
  have hWρ : Represents "fe.recovery.w" (RationalMatrixRows.flat a.market.1.values) ρ := by
    simpa only [Represents, hArrays] using hWθ
  have hXρ : Represents "fe.recovery.x" (RationalMatrixRows.flat a.market.1.allocation) ρ := by
    simpa only [Represents, hArrays] using hXθ
  have hPρ : Represents "fe.common.price" (List.ofFn (prices a)) ρ := by
    simpa only [Represents, hArrays, prices] using hPθ
  have hA2ρ : ρ.vars "fe.a2" = A * A := (hFields _ (by simp)).trans hA2θ
  obtain ⟨τ, hEmit, hAnswer⟩ := hWrite ρ ⟨hWρ, hXρ, hPρ, hBmax, hAρ, hA2ρ⟩
  have hRun : Run B program σ τ (programCost a.market.1.agents H) := by
    simpa [program, programCost, A, K, Nat.add_assoc] using
      hInput.seq (hPrices.seq (hSpend.seq hEmit))
  refine ⟨τ, hRun, ?_⟩
  rw [hAnswer, hSpend.out_eq (by decide), hPrices.out_eq (by decide), hInputOut]
  simp [σ, initEnv]

end CommonPriceFreshRAM
end FairDivision.FE.Hardness
