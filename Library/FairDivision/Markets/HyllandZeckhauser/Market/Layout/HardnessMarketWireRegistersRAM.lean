import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalCountsAssignRAM
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Prepare the wire-neighbor scan registers at one market vertex

The buyer-target writer needs the current source vertex in `graph.u`
and the number of wire buyers in `descriptor.wireCount`. Both are
computed by fixed IMP+ assignments from registers already loaded for
the current vertex.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketWireRegistersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def prepareWireRegisters (s : ThresholdMarketScale) : Com :=
  .seq (.assign "graph.u" (.var "market.v"))
    (.assign "descriptor.wireCount"
      (.mul (.lit s.wireMultiplicity)
        (.var "market.outdeg")))

theorem prepareWireRegisters_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)
    (B : ℕ)
    (hnB : n < B)
    (hscale : s.wireMultiplicity < B)
    (hwire : s.wireMultiplicity *
      (G.outNeighbors v).card < B)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hout : σ.vars "market.outdeg" =
      (G.outNeighbors v).card) :
    ∃ τ, Run B (prepareWireRegisters s) σ τ 6 ∧
      τ.vars "graph.u" = v.val ∧
      τ.vars "descriptor.wireCount" =
        s.wireMultiplicity *
          (G.outNeighbors v).card ∧
      τ.vars "market.v" = v.val ∧
      τ.vars "market.outdeg" =
        (G.outNeighbors v).card ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hvB : v.val < B := v.isLt.trans hnB
  have hvEval : (Expr.var "market.v").evalB B σ =
      some v.val := by
    simpa only [hv] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.v")
        (by simpa only [hv] using hvB))
  let υ := σ.setVar "graph.u" v.val
  have hrU : Run B
      (.assign "graph.u" (.var "market.v"))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign hvEval)
  have houtυ : υ.vars "market.outdeg" =
      (G.outNeighbors v).card := by
    simpa [υ, Env.setVar] using hout
  have hleft : (Expr.lit s.wireMultiplicity).evalB B υ =
      some s.wireMultiplicity :=
    evalB_lit hscale
  have hright :
      (Expr.var "market.outdeg").evalB B υ =
        some (G.outNeighbors v).card := by
    have hoB : (G.outNeighbors v).card < B := by
      have hoN : (G.outNeighbors v).card ≤ n := by
        simpa only [Fintype.card_fin] using (Finset.card_le_univ (G.outNeighbors v))
      exact hoN.trans_lt hnB
    simpa only [houtυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.outdeg")
        (by simpa only [houtυ] using hoB))
  have hmulEval :
      (Expr.mul (.lit s.wireMultiplicity)
        (.var "market.outdeg")).evalB B υ =
        some (s.wireMultiplicity *
          (G.outNeighbors v).card) := by
    exact evalB_bin (op := .mul) hleft hright hwire
  let τ := υ.setVar "descriptor.wireCount"
    (s.wireMultiplicity *
      (G.outNeighbors v).card)
  have hrCount : Run B
      (.assign "descriptor.wireCount"
        (.mul (.lit s.wireMultiplicity)
          (.var "market.outdeg")))
      υ τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign hmulEval)
  have hr := hrU.seq hrCount
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prepareWireRegisters] using hr
  · simp [τ, υ, Env.setVar]
  · simp [τ, Env.setVar]
  · simpa [τ, υ, Env.setVar] using hv
  · simpa [τ, Env.setVar] using houtυ
  · rfl
  · rfl
  · rfl

end MarketWireRegistersRAM
end FairDivision.FE.Hardness
