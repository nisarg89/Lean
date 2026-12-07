import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTParserCountsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowEndpointsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTBuildCountRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import Mathlib.Tactic

/-!
# Fixed preparation counters after FE query parsing

The concrete mask and flat LP builders need their two count registers.
This command regenerates padded dimensions, original-row endpoints,
the mask length, and the flat program datum count from retained `n,m`.
It writes only scalar scratch registers and preserves the represented
query and all allocated arrays.


-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.SpernerQPPaddedKKTPreparationCountersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def N (q : SpernerQPPaddedKKTQuery) :=
  spernerQPRowCount q.n q.m
private def F (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q

def initializePreparationCounters : Com :=
  .seq SpernerQPPaddedKKTParserCountsRAM.initializeCounts
    (.seq initializeBaseEndpoints
      (.seq (.assign "mask.count" (.var "base.e7"))
        SpernerQPPaddedKKTBuildCountRAM.initializeBuildCount))

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (hq : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars) (ha : c.warrs = []) : q.Represented τ :=
  q.represented_frame hq hr hf (by
    intro a ha' suffix hs
    rw [ha]
    simp)

theorem initializePreparationCounters_spec
    (B H : ℕ) (q : SpernerQPPaddedKKTQuery)
    (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hGuard : 100 * (H + 4) ^ 2 < B)
    (hFlatB : F q < B) :
    Spec B (q.Represented)
      initializePreparationCounters
      (fun _ τ => q.Represented τ ∧
        τ.vars "mask.count" = N q ∧
        τ.vars "build.count" = F q)
      178 := by
  have hRowsB : R q < B := by
    dsimp [F] at hFlatB
    omega
  have hN : N q < B := by
    dsimp [R, N, spernerQPPaddedKKTRowCount] at hRowsB ⊢
    omega
  have hnB : q.n < B := by
    dsimp [N, spernerQPRowCount] at hN
    omega
  have hmB : q.m < B := by
    dsimp [N, spernerQPRowCount] at hN
    omega
  intro σ hq
  obtain ⟨τ₁, hr₁, hR₁, hS₁, _⟩ :=
    (SpernerQPPaddedKKTParserCountsRAM.initializeCounts_spec
      B q.n q.m H hn hm hGuard) σ ⟨hq.1, hq.2.1⟩
  have hn₁ : τ₁.vars "fe.n" = q.n :=
    (hr₁.frame_var "fe.n" (by decide)).trans hq.1
  have hm₁ : τ₁.vars "fe.m" = q.m :=
    (hr₁.frame_var "fe.m" (by decide)).trans hq.2.1
  obtain ⟨τ₂, hr₂, hend₂, _, _⟩ :=
    (initializeBaseEndpoints_spec B q.n q.m
      hN hnB hmB) τ₁ ⟨hn₁, hm₁⟩
  have he7 : τ₂.vars "base.e7" = N q := hend₂.2.2.2.2.2.2.2
  have he : (Expr.var "base.e7").evalB B τ₂ = some (N q) := by
    simpa only [he7] using
      (evalB_var (B := B) (σ := τ₂) (x := "base.e7")
        (by rw [he7]; exact hN))
  let τ₃ := τ₂.setVar "mask.count" (N q)
  have hr₃ : Run B (.assign "mask.count" (.var "base.e7"))
      τ₂ τ₃ 2 := by
    simpa only [τ₃, Expr.size] using Run.assign he
  have hR₃ : τ₃.vars "fe.rows" = R q :=
    ((hr₂.seq hr₃).frame_var "fe.rows" (by decide)).trans hR₁
  have hS₃ : τ₃.vars "fe.split" = S q :=
    ((hr₂.seq hr₃).frame_var "fe.split" (by decide)).trans hS₁
  obtain ⟨τ, hr₄, hcount₄⟩ :=
    (SpernerQPPaddedKKTBuildCountRAM.initializeBuildCount_spec
      B (R q) (S q) hFlatB)
      τ₃ ⟨hR₃, hS₃⟩
  have hrAll := hr₁.seq (hr₂.seq (hr₃.seq hr₄))
  have hqτ : q.Represented τ :=
    query_frame q hq hrAll
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  have hmaskτ : τ.vars "mask.count" = N q :=
    (hr₄.frame_var "mask.count" (by decide)).trans
      (by simp [τ₃, Env.setVar])
  refine ⟨τ, ?_, hqτ, hmaskτ, hcount₄⟩
  simpa only [initializePreparationCounters] using hrAll

end FairDivision.FE.SpernerQPPaddedKKTPreparationCountersRAM
