import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketWireTargetStepRAM
import Mathlib.Tactic

/-!
# Counted wire-buyer target block

The wire-copy ordinal is the loop counter.  Every iteration selects
its remainder-ranked outgoing neighbor and fills the next target word.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n)

def writeWireTargets : Com :=
  .seq (.assign "descriptor.wireIndex" (.lit 0))
    (.while
      (.lt (.var "descriptor.wireIndex")
        (.var "descriptor.wireCount"))
      writeWireTargetStep)

def WireTargetInvariant (ρ : Env) : Prop :=
  PrefixFilled (s.buyerBlockTargetWords G v)
    (ρ.arrs "descriptor.buyerTarget")
    (s.buyerGroupStart G v .wire +
      ρ.vars "descriptor.wireIndex") ∧
  ρ.vars "descriptor.i" =
    s.buyerGroupStart G v .wire +
      ρ.vars "descriptor.wireIndex" ∧
  ρ.vars "descriptor.wireIndex" ≤
    s.wireMultiplicity * (G.outNeighbors v).card ∧
  ρ.vars "descriptor.wireCount" =
    s.wireMultiplicity * (G.outNeighbors v).card ∧
  ρ.arrs "graph.edges" = graphEdgeWords G ∧
  ρ.vars "graph.n" = n ∧
  ρ.vars "graph.u" = v.val ∧
  ρ.vars "market.outdeg" = (G.outNeighbors v).card

include hG in
theorem writeWireTargets_spec
    (B : ℕ) (hB : 3 < B)
    (hNB : n * n + n + 1 < B)
    (hN : (s.buyerBlockTargetWords G v).length < B)
    (hwireB : s.wireMultiplicity *
      (G.outNeighbors v).card < B) :
    Spec B
      (fun σ =>
        PrefixFilled (s.buyerBlockTargetWords G v)
          (σ.arrs "descriptor.buyerTarget")
          (s.buyerGroupStart G v .wire) ∧
        σ.vars "descriptor.i" =
          s.buyerGroupStart G v .wire ∧
        σ.vars "descriptor.wireCount" =
          s.wireMultiplicity * (G.outNeighbors v).card ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        σ.vars "graph.n" = n ∧
        σ.vars "graph.u" = v.val ∧
        σ.vars "market.outdeg" =
          (G.outNeighbors v).card)
      writeWireTargets
      (fun σ τ =>
        PrefixFilled (s.buyerBlockTargetWords G v)
          (τ.arrs "descriptor.buyerTarget")
          (s.buyerGroupStart G v .wire +
            s.wireMultiplicity * (G.outNeighbors v).card) ∧
        τ.vars "descriptor.i" =
          s.buyerGroupStart G v .wire +
            s.wireMultiplicity * (G.outNeighbors v).card ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.vars "graph.n" = n ∧
        τ.vars "graph.u" = v.val ∧
        τ.vars "market.outdeg" =
          (G.outNeighbors v).card ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((wireTargetStepCost n + 4) *
        (s.wireMultiplicity * (G.outNeighbors v).card) +
        6) := by
  let count := s.wireMultiplicity * (G.outNeighbors v).card
  let I := s.WireTargetInvariant G v
  have hle : ∀ ρ, I ρ →
      ρ.vars "descriptor.wireIndex" ≤ count := by
    intro ρ hI
    exact hI.2.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "descriptor.wireCount" = count := by
    intro ρ hI
    exact hI.2.2.2.1
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "descriptor.wireIndex" < count)
      writeWireTargetStep
      (fun ρ υ => I υ ∧
        υ.vars "descriptor.wireIndex" =
          ρ.vars "descriptor.wireIndex" + 1)
      (wireTargetStepCost n) := by
    intro ρ ⟨⟨hprefix, hcursor,
      hleρ, hcountρ, hedges,
      hgraphN, hgraphU, hdegree⟩,
      hlt⟩
    let t : Fin count :=
      ⟨ρ.vars "descriptor.wireIndex", hlt⟩
    obtain ⟨υ, hr, hprefixυ, hcursorυ,
      hwireυ, hedgesυ, hgraphNυ,
      hgraphUυ, hdegreeυ, _, _⟩ :=
      s.writeWireTargetStep_run G hG v t
        B hB hNB hN hwireB ρ
        hedges hgraphN hgraphU hdegree
        rfl (by simpa [t] using hcursor)
        (by simpa [t] using hprefix)
    have hcountυ : υ.vars "descriptor.wireCount" =
        count := by
      rw [hr.frame_var "descriptor.wireCount"
        (by decide)]
      exact hcountρ
    refine ⟨υ, hr, ?_, by simpa [t] using hwireυ⟩
    refine ⟨?_, ?_, ?_, hcountυ, hedgesυ,
      hgraphNυ, hgraphUυ, hdegreeυ⟩
    · rw [hwireυ]
      simpa only [Nat.add_assoc] using hprefixυ
    · rw [hwireυ]
      simpa only [Nat.add_assoc] using hcursorυ
    · rw [hwireυ]
      exact t.isLt
  have hloop := Spec.forRangeZero
    "descriptor.wireIndex" "descriptor.wireCount"
    I count (wireTargetStepCost n)
    hwireB hle hcount hstep
  intro σ ⟨hprefix, hcursor, hcountσ,
    hedges, hgraphN, hgraphU, hdegree⟩
  have hpre : I (σ.setVar
      "descriptor.wireIndex" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using hprefix
    · simpa [Env.setVar] using hcursor
    · simp [Env.setVar]
    · simpa [Env.setVar] using hcountσ
    · simpa using hedges
    · simpa [Env.setVar] using hgraphN
    · simpa [Env.setVar] using hgraphU
    · simpa [Env.setVar] using hdegree
  obtain ⟨τ, hrLoop, hIτ, hiτ⟩ :=
    hloop σ hpre
  rcases hIτ with ⟨hprefixτ, hcursorτ,
    _, _, hedgesτ, hgraphNτ,
    hgraphUτ, hdegreeτ⟩
  refine ⟨τ, ?_, ?_, ?_, hedgesτ,
    hgraphNτ, hgraphUτ, hdegreeτ,
    ?_, ?_⟩
  · simpa [writeWireTargets, count] using hrLoop
  · simpa [hiτ, count] using hprefixτ
  · simpa [hiτ, count] using hcursorτ
  · exact hrLoop.frame_inp (by decide)
  · exact hrLoop.out_eq (by decide)

end ThresholdMarketScale
end FairDivision.FE.Hardness
