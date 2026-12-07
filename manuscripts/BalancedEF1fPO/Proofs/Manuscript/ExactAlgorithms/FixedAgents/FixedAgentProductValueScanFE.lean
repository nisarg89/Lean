import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueScanRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleFEAdapter

/-!
# FE adapter for the counted product-scaled value scan

This module connects the generic maximum-word loop to the canonical
numerator array emitted by the product-scaling phase. The resulting
register is exactly the integer value parameter used in the explicit
perturbation radius for the product-scaled instance.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

/-- Initialize the scan count and lower bound, then scan the scaled
integer magnitudes. -/
def fixedAgentProductValueScanProgram : Com :=
  .seq (.assign "value.n" (.var "coordinate.n"))
    (.seq (.assign "value.max" (.lit 1))
      (fixedAgentValueScan "fe.scaled.n"))

/-- The semantic numerator words in the product-scaled RAM array. -/
theorem fixedAgentProductScaled_numerator_array
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (σ : Env)
    (hRep : Represents "fe.scaled"
      (List.ofFn fun t : Fin (n * m) =>
        let p : Fin n × Fin m := finProdFinEquiv.symm t
        (fixedAgentProductIntegerValues v p.1 p.2 : ℚ)) σ) :
    σ.arrs "fe.scaled.n" = fixedAgentProductMagnitudes v := by
  have hn := hRep.2.1
  simpa [fixedAgentProductMagnitudes,
    List.map_ofFn, Function.comp_def, Rat.num_intCast] using hn

/-- After `16*N+10` instructions, `value.max` is the exact parameter
of the product-scaled FE mathematical proof. -/
theorem fixedAgentProductValueScanProgram_spec
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (B : ℕ) (hOne : 1 < B) (hNB : n * m < B)
    (hWords : ∀ t : Fin (n * m),
      let p : Fin n × Fin m := finProdFinEquiv.symm t
      (fixedAgentProductIntegerValues v p.1 p.2).natAbs < B) :
    Spec B
      (fun σ =>
        Represents "fe.scaled"
          (List.ofFn fun t : Fin (n * m) =>
            let p : Fin n × Fin m := finProdFinEquiv.symm t
            (fixedAgentProductIntegerValues v p.1 p.2 : ℚ)) σ ∧
        σ.vars "coordinate.n" = n * m)
      fixedAgentProductValueScanProgram
      (fun σ τ =>
        τ.vars "value.max" =
          rationalTableValueBound (fixedAgentProductScaledValues v) ∧
        τ.arrs = σ.arrs ∧
        τ.vars "coordinate.n" = n * m)
      (16 * (n * m) + 10) := by
  let xs := fixedAgentProductMagnitudes v
  have hxsLength : xs.length = n * m := by
    simp [xs, fixedAgentProductMagnitudes]
  have hBound : ∀ x ∈ xs, x < B := by
    intro x hx
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
    exact hWords t
  have hScan := fixedAgentValueScan_spec B (n * m)
    "fe.scaled.n" xs hOne hNB
    (by simp [hxsLength]) hBound
  intro σ ⟨hRep, hCount⟩
  have hCountB : σ.vars "coordinate.n" < B :=
    hCount ▸ hNB
  let υ := σ.setVar "value.n" (n * m)
  have hrCount : Run B
      (.assign "value.n" (.var "coordinate.n"))
      σ υ 2 := by
    simpa [υ, Expr.size, hCount] using
      (Run.assign (evalB_var (B := B) (σ := σ)
        (x := "coordinate.n") hCountB))
  let ρ := υ.setVar "value.max" 1
  have hrOne : Run B (.assign "value.max" (.lit 1))
      υ ρ 2 := by
    simpa [ρ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := υ) hOne))
  have hArrayρ : ρ.arrs "fe.scaled.n" = xs := by
    simpa [ρ, υ] using
      fixedAgentProductScaled_numerator_array v σ hRep
  obtain ⟨τ, hrScan, hMaxτ, _, hArrτ⟩ :=
    hScan ρ ⟨hArrayρ,
      by simp [ρ, υ, Env.setVar],
      by simp [ρ, υ, Env.setVar]⟩
  have hValueτ : τ.vars "value.max" =
      rationalTableValueBound (fixedAgentProductScaledValues v) := by
    have hFull : xs.take (n * m) = xs := by
      rw [← hxsLength]
      simp
    rw [hFull] at hMaxτ
    exact hMaxτ.trans (fixedAgentProductScanBound_eq_valueBound v)
  have hCountτ : τ.vars "coordinate.n" = n * m := by
    rw [hrScan.frame_var "coordinate.n" (by decide)]
    simpa [ρ, υ, Env.setVar] using hCount
  refine ⟨τ, ?_, hValueτ, ?_, hCountτ⟩
  · have hClock : 2 + (2 + (16 * (n * m) + 6)) =
        16 * (n * m) + 10 := by omega
    simpa only [fixedAgentProductValueScanProgram, hClock] using
      hrCount.seq (hrOne.seq hrScan)
  · simpa [ρ, υ] using hArrτ

end FairDivision.FE
