import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCanonicalSourceHeadersRAM
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridTableCountersRAM
import Mathlib.Tactic

/-!
# Direct canonical source-table counter preparation

The RAM's physical input-length cell supplies the total body length;
there is no extra source-word frame in this direct pipeline.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedCanonicalSourcePrepareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open ExpandedCanonicalSourceHeadersRAM
open FairDivision.FE.SpernerRawGridTableCountersRAM
open FairDivision.FE.SpernerRawGridDimensionHeadersRAM

/-- Direct physical preparation through the shared table counters. -/
def prepareCanonicalSourceValuations : Com :=
  .seq readCanonicalSquareHeaders
    (.seq computeTableCounters
      (.seq (.assign "input.remaining"
        (.var "raw.tableLength"))
        (.assign "input.valid" (.lit 1))))

theorem prepareCanonicalSourceValuations_spec
    (B : ℕ) {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hN : 2 ^ (Nat.size n + 1) < B)
    (hB : 2 < B) (hnB : n < B)
    (hbodyB : (FairDivision.FE.rationalInstanceBits u).length < B)
    (hnWidthB : n.size < B)
    (hnHeaderB : 2 * n.size + 1 < B)
    (hheadersB : 2 * (2 * n.size + 1) < B)
    (hcountB : n * n < B)
    (htableB : (FairDivision.FE.rationalTableBits u).length < B) :
    let body := FairDivision.FE.rationalInstanceBits u
    Spec B
      (fun σ => σ.inp = body.length :: bitWords body)
      prepareCanonicalSourceValuations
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
      ((1 + headerCost n + 2 + headerCost n + 2) +
        (24 * n.size + 100) + 4) := by
  dsimp
  intro σ hinp
  obtain ⟨υ, hheaders, hbody, hn, hm,
    hinpυ, houtυ⟩ :=
    (readCanonicalSquareHeaders_spec B u hN)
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

end ExpandedCanonicalSourcePrepareRAM
end FairDivision.FE.Hardness
