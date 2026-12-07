import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceHeadersRAM
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridTableCountersRAM
import Mathlib.Tactic

/-!
# Prepare the fixed source-table rational reader

The outer frame, two dimensions, and table length are parsed from a
square FE source word. The count and safe-read register are then set
for the shared canonical rational-entry reader.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceValuationPrepareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open ExpandedSourceHeadersRAM
open FairDivision.FE.SpernerRawGridDimensionHeadersRAM
open FairDivision.FE.SpernerRawGridTableCountersRAM

/-- Prepare the valuation tape without consuming an entry. -/
def prepareSquareSourceValuations : Com :=
  .seq readThreeRawHeaders
    (.seq computeTableCounters
      (.seq (.assign "input.remaining"
        (.var "raw.tableLength"))
        (.assign "input.valid" (.lit 1))))

/-- The safe-read counter is the exact remaining table-bit count. -/
theorem prepareSquareSourceValuations_spec
    (B : ℕ) {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hOuter : 2 ^
      (Nat.size (FairDivision.FE.rationalInstanceBits u).length + 1) < B)
    (hN : 2 ^ (Nat.size n + 1) < B)
    (hB : 2 < B) (hnB : n < B)
    (hbodyB : (FairDivision.FE.rationalInstanceBits u).length < B)
    (hnWidthB : n.size < B)
    (hnHeaderB : 2 * n.size + 1 < B)
    (hheadersB : 2 * (2 * n.size + 1) < B)
    (hcountB : n * n < B)
    (htableB : (FairDivision.FE.rationalTableBits u).length < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (framedSquareSourceBits u []))
      prepareSquareSourceValuations
      (fun σ τ =>
        τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = n ∧
        τ.vars "raw.entryCount" = n * n ∧
        τ.vars "vec.n" = n * n ∧
        τ.inp = bitWords (FairDivision.FE.rationalTableBits u) ∧
        τ.vars "input.remaining" =
          (FairDivision.FE.rationalTableBits u).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out)
      ((headerCost (FairDivision.FE.rationalInstanceBits u).length +
        2 + headerCost n + 2 + headerCost n + 2) +
        (24 * n.size + 100) + 4) := by
  intro σ hinp
  obtain ⟨υ, hheaders, hbody, hn, hm,
    hinpυ, houtυ⟩ :=
    (readSquareSourceHeaders_spec B u [] hOuter hN)
      σ hinp
  obtain ⟨θ, hcounters, htable, hcount,
    hvecn, hnθ, hmθ⟩ :=
    (computeTableCounters_spec B u hB hnB hnB
      hbodyB hnWidthB hnWidthB hnHeaderB
      hnHeaderB (by simpa [two_mul] using hheadersB)
      hcountB)
      υ ⟨hn, hm, hbody⟩
  have hinpθ : θ.inp =
      bitWords (FairDivision.FE.rationalTableBits u) := by
    rw [hcounters.frame_inp (by decide)]
    simpa using hinpυ
  have htableEval :
      (Expr.var "raw.tableLength").evalB B θ =
        some (FairDivision.FE.rationalTableBits u).length := by
    simpa only [htable] using
      (evalB_var (B := B) (σ := θ)
        (x := "raw.tableLength")
        (by simpa only [htable] using htableB))
  let κ := θ.setVar "input.remaining"
    (FairDivision.FE.rationalTableBits u).length
  have hremaining : Run B
      (.assign "input.remaining" (.var "raw.tableLength"))
      θ κ 2 := by
    simpa [κ, Expr.size] using Run.assign htableEval
  let τ := κ.setVar "input.valid" 1
  have hvalid : Run B
      (.assign "input.valid" (.lit 1)) κ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign (evalB_lit (by omega : 1 < B)))
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hheaders.seq (hcounters.seq
      (hremaining.seq hvalid))).mono (by omega)
  · rw [hvalid.frame_var "fe.n" (by decide),
      hremaining.frame_var "fe.n" (by decide)]
    exact hnθ
  · rw [hvalid.frame_var "fe.m" (by decide),
      hremaining.frame_var "fe.m" (by decide)]
    exact hmθ
  · rw [hvalid.frame_var "raw.entryCount" (by decide),
      hremaining.frame_var "raw.entryCount" (by decide)]
    exact hcount
  · rw [hvalid.frame_var "vec.n" (by decide),
      hremaining.frame_var "vec.n" (by decide)]
    exact hvecn
  · rw [hvalid.frame_inp (by decide),
      hremaining.frame_inp (by decide)]
    exact hinpθ
  · simp [τ, κ]
  · simp [τ]
  · calc
      τ.out = κ.out := hvalid.out_eq (by decide)
      _ = θ.out := hremaining.out_eq (by decide)
      _ = υ.out := hcounters.out_eq (by decide)
      _ = σ.out := houtυ

end ExpandedSourceValuationPrepareRAM
end FairDivision.FE.Hardness
