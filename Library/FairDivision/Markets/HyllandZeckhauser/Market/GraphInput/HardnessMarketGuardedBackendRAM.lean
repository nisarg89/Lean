import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFixedBackendAfterGuard
import Mathlib.Tactic

/-!
# Fixed market backend dispatched by a reusable graph degree guard

A preceding graph-word reader and degree checker stores its result in
`graph.admissible`. The accepted branch runs the fixed graph-independent
market backend; the rejected branch leaves the public output empty.
This command uses no graph or circuit literals.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM MarketLocalCountExpr

variable (s : ThresholdMarketScale)

/-- Reusable guard result is interpreted as a Boolean machine word. -/
def guardedMarketBackend : Com :=
  .ite (.lt (.lit 0) (.var "graph.admissible"))
    s.fixedMarketBackend .skip

/-- The guard's positive branch executes the same fixed backend and
emits the exact rational market word. -/
theorem guardedMarketBackend_accept_spec
    {n B : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (hGraphB : n * n + n + 1 < B)
    (hB6 : 6 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hwireTwo : s.wireMultiplicity * 2 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.admissible" = 1 ∧
        s.GraphMarketReadyInput G σ ∧
        s.MarketScratchCapacities G σ ∧
        s.MarketGlobalArrayLengths G σ ∧
        s.FlatDescriptorLengths G σ ∧
        (σ.arrs "market.tags").length =
          s.marketSize G * s.marketSize G)
      s.guardedMarketBackend
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (4 + s.marketWriterPolynomialCost (n := n)) := by
  intro σ ⟨hflag, hready, hscratch,
    hglobal, hflat, htags⟩
  have eflag : (Expr.var "graph.admissible").evalB B σ = some 1 := by
    rw [← hflag]
    apply evalB_var
    rw [hflag]
    omega
  have hcond :
      (Cond.lt (.lit 0)
        (.var "graph.admissible")).evalB B σ =
          some true := by
    exact evalB_condLt (evalB_lit (by omega : 0 < B)) eflag
  obtain ⟨τ, hr, hout⟩ :=
    (s.fixedMarketBackend_spec G hG (B := B)
      hGraphB hB6 hUniform hmarketB
      hmarketSquareB hwireTwo)
      σ ⟨hready, hscratch, hglobal,
        hflat, htags⟩
  refine ⟨τ, ?_, hout⟩
  have hcost := s.fixedMarketBackendCost_le_polynomial
    G hG
  unfold guardedMarketBackend
  exact (Run.ite_true (d := .skip) hcond hr).mono (by
    simp [Cond.size, Expr.size] <;> omega)

/-- A failed graph promise does not enter the market writer. -/
theorem guardedMarketBackend_reject_run
    (B : ℕ) (hB : 1 < B)
    (σ : Env)
    (hflag : σ.vars "graph.admissible" = 0) :
    ∃ τ,
      Run B s.guardedMarketBackend σ τ 5 ∧
      τ = σ := by
  have eflag : (Expr.var "graph.admissible").evalB B σ = some 0 := by
    rw [← hflag]
    apply evalB_var
    rw [hflag]
    omega
  have hcond :
      (Cond.lt (.lit 0)
        (.var "graph.admissible")).evalB B σ =
          some false := by
    exact evalB_condLt (evalB_lit (by omega : 0 < B)) eflag
  refine ⟨σ, ?_, rfl⟩
  simpa [guardedMarketBackend, Cond.size, Expr.size] using
    (Run.ite_false (c := s.fixedMarketBackend)
      hcond (Run.skip (B := B) (σ := σ)))

end ThresholdMarketScale
end FairDivision.FE.Hardness
