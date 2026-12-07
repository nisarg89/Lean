import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutRouteLoopRAM
import Lax808846Proofs.Lib.Fill
import Mathlib.Tactic

/-!
# Initial current-continuation table and the complete physical route phase

Before any raw input occurrence, each old wire's current address is
its own original address.  A counted identity fill initializes that
physical array; the following one-pass route producer writes every
PURIFY predecessor and leaves every final sink address in the same
current array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutCurrentInitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib
open PureCircuitFanoutRouteLoopRAM
open FanoutRoutePrefixState

def initializeCurrent : Com :=
  .seq (.assign "fanout.current.init.i" (.lit 0))
    (.while (.lt (.var "fanout.current.init.i") (.var "fanout.raw.wires"))
      (Fill.put "fanout.current" "fanout.current.init.i"
        (.var "fanout.current.init.i")))

/-- The identity fill uses only the parsed old-wire count. -/
theorem initializeCurrent_spec (B n : ℕ) (hn : n < B) :
    Spec B
      (fun σ => σ.vars "fanout.raw.wires" = n ∧
        ∃ f, σ.arrs "fanout.current" = arrOf n f)
      initializeCurrent
      (fun σ τ => τ.arrs "fanout.current" = arrOf n id ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (11 * n + 6) := by
  intro σ ⟨hnσ, hArrayσ⟩
  obtain ⟨τ, rFill, ⟨f, hArrayτ, hValuesτ⟩, _⟩ :=
    (Fill.loop_spec B n "fanout.current" "fanout.current.init.i"
      "fanout.raw.wires" (.var "fanout.current.init.i") id
      (by decide) hn
      (by intro ρ _ _ hlt; exact evalB_var (hlt.trans hn)))
      σ ⟨hArrayσ, hnσ⟩
  have hIdentity : τ.arrs "fanout.current" = arrOf n id := by
    rw [hArrayτ]
    exact arrOf_congr (fun i hi => hValuesτ i hi)
  refine ⟨τ, ?_, hIdentity, ?_, ?_, ?_⟩
  · simpa [initializeCurrent] using rFill
  · rw [rFill.frame_var "fanout.raw.wires" (by decide)]
    exact hnσ
  · exact rFill.frame_inp (by decide)
  · exact rFill.out_eq (by decide)

def initializeAndRouteAllOccurrences : Com :=
  .seq initializeCurrent routeAllOccurrences

/-- All physical fanout routes and terminal sinks are produced by one
fixed command in linear time after the source-wire bank is populated. -/
theorem initializeAndRouteAllOccurrences_spec
    (B n t : ℕ) (source : ℕ → ℕ)
    (hWord : 2 * n + 2 * t + 2 < B)
    (hSources : ∀ i, i < t → source i < n) :
    Spec B
      (fun σ =>
        σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.slot.count" = t ∧
        σ.arrs "fanout.slotWire" = arrOf t source ∧
        (∃ f, σ.arrs "fanout.current" = arrOf n f) ∧
        (σ.arrs "fanout.predecessor").length = t)
      initializeAndRouteAllOccurrences
      (fun σ τ =>
        τ.arrs "fanout.predecessor" =
          predecessorWords t source (continuationAddress n) id ∧
        τ.arrs "fanout.current" =
          arrOf n (stateAt source (continuationAddress n) id t) ∧
        τ.vars "fanout.slot.i" = t ∧
        τ.arrs "fanout.slotWire" = arrOf t source ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.vars "fanout.slot.count" = t ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((11 * n + 6) + (28 * t + 6)) := by
  intro σ ⟨hnσ, htσ, hSourceσ, hCurrentσ, hPredσ⟩
  obtain ⟨υ, rInit, hCurrentυ, hnυ, hinυ, houtυ⟩ :=
    (initializeCurrent_spec B n (by omega)) σ ⟨hnσ, hCurrentσ⟩
  have htυ : υ.vars "fanout.slot.count" = t := by
    rw [rInit.frame_var "fanout.slot.count" (by decide)]
    exact htσ
  have hSourceυ : υ.arrs "fanout.slotWire" = arrOf t source := by
    rw [rInit.frame_arr "fanout.slotWire" (by decide)]
    exact hSourceσ
  have hPredυ : (υ.arrs "fanout.predecessor").length = t := by
    rw [rInit.frame_arr "fanout.predecessor" (by decide)]
    exact hPredσ
  obtain ⟨τ, rRoute, hPredτ, hCurrentτ, hiτ, hSourceτ,
    hnτ, htτ, hinτ, houtτ⟩ :=
    (routeAllOccurrences_spec B n t source id hWord hSources
      (by intro u hu; exact hu.trans (by omega)))
      υ ⟨hnυ, htυ, hSourceυ, hCurrentυ, hPredυ⟩
  refine ⟨τ, ?_, hPredτ, hCurrentτ, hiτ, hSourceτ, hnτ, htτ, ?_, ?_⟩
  · simpa [initializeAndRouteAllOccurrences] using rInit.seq rRoute
  · exact hinτ.trans hinυ
  · exact houtτ.trans houtυ

end PureCircuitFanoutCurrentInitRAM
end FairDivision.FE.Hardness
