import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedNormalizedPriceEntryRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedCodeNumeric
import ArithmeticPrograms.Rational.RamStoredRationalInverse
import Lax109476Proofs.RamCenterUpdate
import Lax109476Proofs.RamZeroArray
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Compute the actual normalized source-good cutoff prices

The physical address of original good `g` in copy `c` is `k*g+c`.
The fixed loop reads precisely this address, divides by the calculated
largest expenditure using one shared reciprocal, applies the paper's
cutoff, and stores the resulting source-price vector.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceCutoffPriceVectorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

/-- The exact source vector from the manuscript's rational recovery formula. -/
def sourcePrices {n k T d : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℚ)
    (b ρ : ℚ) (c : Fin k) : Fin n → ℚ :=
  expandedSourceCutoffPriceRat (d := d) (normalizedPriceRat p b) ρ c

def Invariant {n k T d : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℚ)
    (b ρ : ℚ) (c : Fin k) (σ : Env) : Prop :=
  Represents "fe.common.price" (List.ofFn p) σ ∧
  Value "fe.common.inverse" b⁻¹ σ ∧ Value "fe.common.rho" ρ σ ∧
  Represents "fe.recovery.q"
    (Lax109476Proofs.RamCenterUpdate.filled (sourcePrices (d := d) p b ρ c)
      (σ.vars "fe.source.good")) σ ∧
  σ.vars "fe.source.good" ≤ n ∧ σ.vars "fe.n" = n ∧
  σ.vars "fe.a" = expandedAgentCount n k T ∧
  σ.vars "fe.k" = k ∧ σ.vars "fe.source.copy" = c.val

/-- The actual copied-good address is computed by two natural operations. -/
def body : Com :=
  .seq (.assign "vec.i"
    (.add (.mul (.var "fe.k") (.var "fe.source.good"))
      (.var "fe.source.copy")))
    (.seq NormalizedPriceEntryRAM.program
      (.seq (.assign "vec.i" (.var "fe.source.good"))
        (.seq (storeReduced "fe.recovery.q")
          (.assign "fe.source.good" (.add (.var "fe.source.good") (.lit 1))))))

def bodyCost (H : ℕ) : ℕ := NormalizedPriceEntryRAM.programCost H + 25

def loop : Com :=
  .seq (.assign "fe.source.good" (.lit 0))
    (.while (.lt (.var "fe.source.good") (.var "fe.n")) body)

/-- One source price is read from its exact physical original-copy address. -/
theorem body_spec {n k T d H : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℚ) (b ρ : ℚ) (c : Fin k)
    (B : ℕ) (hH : 1 ≤ H)
    (hp : ∀ j, Height (p j) H) (hb : Height b H) (hρ : Height ρ H)
    (hDim : expandedAgentCount n k T + n + k + n * k + 1 < B)
    (hMultiply : 2 * H ^ 2 + 3 < B)
    (hCompare : 2 * (H * H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Invariant (d := d) p b ρ c σ ∧ σ.vars "fe.source.good" < n)
      body
      (fun σ τ => Invariant (d := d) p b ρ c τ ∧
        τ.vars "fe.source.good" = σ.vars "fe.source.good" + 1)
      (bodyCost H) := by
  have hB : 1 < B := by nlinarith
  have hProductB : H * H < B := by nlinarith
  intro σ ⟨⟨hPrice, hInverse, hRho, hPrefix, hGood, hnσ, hAσ, hkσ, hcσ⟩, hLt⟩
  let g : Fin n := ⟨σ.vars "fe.source.good", hLt⟩
  let j := expandedGoodCode n k T d (.inl (.inl (g, c)))
  have hAddress : j.val = k * g.val + c.val := expandedGoodCode_original_val g c
  have hAddressB : k * g.val + c.val < B := by
    rw [← hAddress]
    have := j.isLt
    omega
  have hProductIndex : k * g.val < B := by omega
  let υ := σ.setVar "vec.i" j.val
  have hIndex : Run B
      (.assign "vec.i" (.add (.mul (.var "fe.k") (.var "fe.source.good"))
        (.var "fe.source.copy"))) σ υ 6 := by
    have hK : (Expr.var "fe.k").evalB B σ = some k := by
      simpa only [hkσ] using (evalB_var (B := B) (σ := σ) (x := "fe.k") (by rw [hkσ]; omega))
    have hG : (Expr.var "fe.source.good").evalB B σ = some g.val :=
      evalB_var (by have := g.isLt; dsimp [g] at *; omega)
    have hC : (Expr.var "fe.source.copy").evalB B σ = some c.val := by
      simpa only [hcσ] using (evalB_var (B := B) (σ := σ) (x := "fe.source.copy")
        (by rw [hcσ]; have := c.isLt; omega))
    have hMul := evalB_bin (op := .mul) hK hG hProductIndex
    have hEval := evalB_bin (op := .add) hMul hC hAddressB
    simpa only [υ, hAddress, Bop.apply_add, Bop.apply_mul, Expr.size] using Run.assign hEval
  obtain ⟨θ, hNormalize, hFraction, hArrays, hInverseθ, hRhoθ⟩ :=
    (NormalizedPriceEntryRAM.program_spec p b ρ j B hH
      (by omega) hp hb hρ hMultiply hCompare)
      υ ⟨by simpa [υ, Represents] using hPrice,
        by simpa [υ, Value] using hInverse,
        by simpa [υ, Value] using hRho, by simp [υ]⟩
  have hExactFraction : Lax109476Proofs.RamRational.FractionOutput
      (sourcePrices (d := d) p b ρ c g) θ := by
    simpa [sourcePrices, expandedSourceCutoffPriceRat, j] using hFraction
  have hGoodθ : θ.vars "fe.source.good" = g.val :=
    ((hIndex.seq hNormalize).frame_var _ (by decide)).trans rfl
  have hPrefixθ : Represents "fe.recovery.q"
      (Lax109476Proofs.RamCenterUpdate.filled
        (sourcePrices (d := d) p b ρ c) g.val) θ := by
    simpa [hArrays, υ, Represents, g] using hPrefix
  let ξ := θ.setVar "vec.i" g.val
  have hSourceIndex : Run B (.assign "vec.i" (.var "fe.source.good")) θ ξ 2 := by
    simpa [ξ, Expr.size, hGoodθ] using Run.assign
      (evalB_var (B := B) (σ := θ) (x := "fe.source.good")
        (by rw [hGoodθ]; have := g.isLt; omega))
  have hHeight := NormalizedPriceEntryRAM.cutoff_height p b ρ j hH (hp j) hb
  have hSourceHeight : Height (sourcePrices (d := d) p b ρ c g) (H * H) := by
    simpa [sourcePrices, expandedSourceCutoffPriceRat, j] using hHeight
  obtain ⟨η, hStore, hStored⟩ :=
    (storeReduced_spec B "fe.recovery.q"
      (Lax109476Proofs.RamCenterUpdate.filled (sourcePrices (d := d) p b ρ c) g.val)
      (sourcePrices (d := d) p b ρ c g) g.val
      (by simp [Lax109476Proofs.RamCenterUpdate.filled]) hB
      (by have := g.isLt; omega)
      (hSourceHeight.1.trans_lt hProductB) (hSourceHeight.2.trans_lt hProductB))
      ξ ⟨by simpa [ξ, Represents] using hPrefixθ,
        by simp [ξ], Lax109476Proofs.RamScalarFrame.fraction_frame hSourceIndex _ hExactFraction
          (by decide) (by decide) (by decide)⟩
  have hGoodη : η.vars "fe.source.good" = g.val :=
    ((hSourceIndex.seq hStore).frame_var _ (by decide)).trans hGoodθ
  let τ := η.setVar "fe.source.good" (g.val + 1)
  have hInc : Run B
      (.assign "fe.source.good" (.add (.var "fe.source.good") (.lit 1))) η τ 4 := by
    have hNext : g.val + 1 < B := by have := g.isLt; omega
    have hCur : (Expr.var "fe.source.good").evalB B η = some g.val := by
      simpa only [hGoodη] using (evalB_var (B := B) (σ := η) (x := "fe.source.good")
        (by rw [hGoodη]; omega))
    exact Run.assign (evalB_bin (op := .add) hCur (evalB_lit hB) hNext)
  have hRun : Run B body σ τ (bodyCost H) := by
    convert hIndex.seq (hNormalize.seq (hSourceIndex.seq (hStore.seq hInc))) using 1 <;>
      simp only [body, bodyCost] <;> omega
  have hNext : Represents "fe.recovery.q"
      (Lax109476Proofs.RamCenterUpdate.filled (sourcePrices (d := d) p b ρ c)
        (g.val + 1)) η := by
    rw [← Lax109476Proofs.RamCenterUpdate.filled_step]
    simpa using hStored
  refine ⟨τ, hRun, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [Represents, String.reduceAppend,
      hRun.frame_arr "fe.common.price.s" (by decide),
      hRun.frame_arr "fe.common.price.n" (by decide),
      hRun.frame_arr "fe.common.price.d" (by decide)] using hPrice
  · simpa only [Value, String.reduceAppend,
      hRun.frame_var "fe.common.inverse.s" (by decide),
      hRun.frame_var "fe.common.inverse.n" (by decide),
      hRun.frame_var "fe.common.inverse.d" (by decide)] using hInverse
  · simpa only [Value, String.reduceAppend,
      hRun.frame_var "fe.common.rho.s" (by decide),
      hRun.frame_var "fe.common.rho.n" (by decide),
      hRun.frame_var "fe.common.rho.d" (by decide)] using hRho
  · simpa [τ, Represents] using hNext
  · simpa [τ] using (show g.val + 1 ≤ n from g.isLt)
  · exact (hRun.frame_var _ (by decide)).trans hnσ
  · exact (hRun.frame_var _ (by decide)).trans hAσ
  · exact (hRun.frame_var _ (by decide)).trans hkσ
  · exact (hRun.frame_var _ (by decide)).trans hcσ
  · simp [τ, g]

/-- The denominator is inverted once before the source-good scan. -/
def program : Com :=
  .seq (FairDivision.Optimization.RamStoredRationalInverse.invertStored
    "fe.common.bmax" "fe.common.inverse")
    (.seq (.assign "vec.n" (.var "fe.n"))
      (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.recovery.q") loop))

def programCost (n H : ℕ) : ℕ :=
  (36 * H.size + 52) + 2 + (33 * n + 18) + ((bodyCost H + 4) * n + 6)

/-- The represented normalized source-price vector is computed from
minimal copied-good prices and the calculated expenditure denominator. -/
theorem program_spec {n k T d H : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℚ) (b ρ : ℚ) (c : Fin k)
    (B : ℕ) (hH : 1 ≤ H)
    (hp : ∀ j, Height (p j) H) (hb : Height b H) (hρ : Height ρ H)
    (hDim : expandedAgentCount n k T + n + k + n * k + 1 < B)
    (hMultiply : 2 * H ^ 2 + 3 < B)
    (hCompare : 2 * (H * H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Represents "fe.common.price" (List.ofFn p) σ ∧
        Value "fe.common.bmax" b σ ∧ Value "fe.common.rho" ρ σ ∧
        (σ.arrs "fe.recovery.q.s").length = n ∧
        (σ.arrs "fe.recovery.q.n").length = n ∧
        (σ.arrs "fe.recovery.q.d").length = n ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.a" = expandedAgentCount n k T ∧
        σ.vars "fe.k" = k ∧ σ.vars "fe.source.copy" = c.val)
      program
      (fun _ τ => Represents "fe.recovery.q" (List.ofFn (sourcePrices (d := d) p b ρ c)) τ ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.a" = expandedAgentCount n k T ∧
        τ.vars "fe.k" = k)
      (programCost n H) := by
  have hB : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hnB : n < B := by omega
  intro σ ⟨hPriceσ, hBmaxσ, hRhoσ, hQS, hQN, hQD, hNσ, hAσ, hKσ, hCσ⟩
  obtain ⟨υ, hInvRun, hInverseυ⟩ :=
    (FairDivision.Optimization.RamStoredRationalInverse.invertStored_spec
      B H "fe.common.bmax" "fe.common.inverse" b hB hHB hb
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])
      (by
        intro s hs t ht
        simp at hs ht
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide))
      σ hBmaxσ
  have hNυ : υ.vars "fe.n" = n := (hInvRun.frame_var "fe.n" (by decide)).trans hNσ
  let θ := υ.setVar "vec.n" n
  have hSetN : Run B (.assign "vec.n" (.var "fe.n")) υ θ 2 := by
    simpa [θ, hNυ] using Run.assign
      (evalB_var (B := B) (σ := υ) (x := "fe.n") (hNυ ▸ hnB))
  have hBeforeZero := hInvRun.seq hSetN
  have hArraysθ : θ.arrs = σ.arrs := hBeforeZero.frame_arrs_eqOn rfl
  obtain ⟨η, hZero, hClear, _, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B n "fe.recovery.q" hnB hB) θ
      ⟨by simpa [String.reduceAppend, hArraysθ] using hQS,
        by simpa [String.reduceAppend, hArraysθ] using hQN,
        by simpa [String.reduceAppend, hArraysθ] using hQD, by simp [θ]⟩
  have hPrefix := hInvRun.seq (hSetN.seq hZero)
  have hPriceη : Represents "fe.common.price" (List.ofFn p) η := by
    simpa only [Represents, String.reduceAppend,
      hPrefix.frame_arr "fe.common.price.s" (by decide),
      hPrefix.frame_arr "fe.common.price.n" (by decide),
      hPrefix.frame_arr "fe.common.price.d" (by decide)] using hPriceσ
  have hInverseη : Value "fe.common.inverse" b⁻¹ η :=
    Lax109476Proofs.RamScalarFrame.value_frame (hSetN.seq hZero) _ _ hInverseυ
      (by decide) (by decide) (by decide)
  have hRhoη : Value "fe.common.rho" ρ η :=
    Lax109476Proofs.RamScalarFrame.value_frame hPrefix _ _ hRhoσ
      (by decide) (by decide) (by decide)
  have hNη : η.vars "fe.n" = n := (hPrefix.frame_var "fe.n" (by decide)).trans hNσ
  have hAη : η.vars "fe.a" = expandedAgentCount n k T :=
    (hPrefix.frame_var "fe.a" (by decide)).trans hAσ
  have hKη : η.vars "fe.k" = k := (hPrefix.frame_var "fe.k" (by decide)).trans hKσ
  have hCη : η.vars "fe.source.copy" = c.val := (hPrefix.frame_var "fe.source.copy" (by decide)).trans hCσ
  have hLoop := Spec.forRangeZero "fe.source.good" "fe.n"
    (Invariant (d := d) p b ρ c) n (bodyCost H) hnB
    (fun _ h => h.2.2.2.2.1) (fun _ h => h.2.2.2.2.2.1)
    (body_spec (d := d) p b ρ c B hH hp hb hρ hDim hMultiply hCompare)
  have hStart : Invariant (d := d) p b ρ c (η.setVar "fe.source.good" 0) :=
    ⟨hPriceη, by simpa [Value, String.reduceAppend] using hInverseη,
      by simpa [Value, String.reduceAppend] using hRhoη,
      by simpa [Represents, Lax109476Proofs.RamCenterUpdate.filled_zero] using hClear,
      by simp, by simpa using hNη, by simpa using hAη, by simpa using hKη, by simpa using hCη⟩
  obtain ⟨τ, hFinish, ⟨_, _, _, hOut, _, hNτ, hAτ, hKτ, _⟩, hDone⟩ := hLoop η hStart
  rw [hDone, Lax109476Proofs.RamCenterUpdate.filled_done] at hOut
  refine ⟨τ, ?_, hOut, hNτ, hAτ, hKτ⟩
  convert hInvRun.seq (hSetN.seq (hZero.seq hFinish)) using 1 <;>
    simp only [program, programCost, loop] <;> omega

end SourceCutoffPriceVectorRAM
end FairDivision.FE.Hardness
