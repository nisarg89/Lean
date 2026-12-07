import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutRouteStepRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Mathlib.Tactic

/-!
# Physical counted pass for every fanout predecessor and sink

The occurrence source-wire bank is read once in order.  A single
current-continuation array is updated in place, and the predecessor
array is filled in occurrence order.  The explicit prefix recurrence
is the semantic streaming invariant.  Every iteration has constant
RAM cost; this is the complete physical route pass.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutRouteLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib
open PureCircuitFanoutRouteStepRAM
open FanoutRoutePrefixState
open MarketTagArrayPrefix
open FairDivision.FE.RAMArrayLengthPreservation

def continuationAddress (n i : ℕ) : ℕ := n + 2 * i + 1

def predecessorWords (t : ℕ) (source continuation initial : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin t => predecessorAt source continuation initial i.val)

def routeOccurrenceAndAdvance : Com :=
  .seq routeOccurrence
    (.assign "fanout.slot.i" (.add (.var "fanout.slot.i") (.lit 1)))

def routeAllOccurrences : Com :=
  .seq (.assign "fanout.slot.i" (.lit 0))
    (.while (.lt (.var "fanout.slot.i") (.var "fanout.slot.count"))
      routeOccurrenceAndAdvance)

/-- The complete loop produces all physical predecessors and the
final current-continuation table, at `28t+6` RAM cost. -/
theorem routeAllOccurrences_spec
    (B n t : ℕ) (source initial : ℕ → ℕ)
    (hWord : 2 * n + 2 * t + 2 < B)
    (hSources : ∀ i, i < t → source i < n)
    (hInitial : ∀ u, u < n → initial u < B) :
    Spec B
      (fun σ =>
        σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.slot.count" = t ∧
        σ.arrs "fanout.slotWire" = arrOf t source ∧
        σ.arrs "fanout.current" = arrOf n initial ∧
        (σ.arrs "fanout.predecessor").length = t)
      routeAllOccurrences
      (fun σ τ =>
        τ.arrs "fanout.predecessor" =
          predecessorWords t source (continuationAddress n) initial ∧
        τ.arrs "fanout.current" =
          arrOf n (stateAt source (continuationAddress n) initial t) ∧
        τ.vars "fanout.slot.i" = t ∧
        τ.arrs "fanout.slotWire" = arrOf t source ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.vars "fanout.slot.count" = t ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (28 * t + 6) := by
  intro σ ⟨hnσ, htσ, hSourceσ, hCurrentσ, hLengthσ⟩
  let next := continuationAddress n
  let target := predecessorWords t source next initial
  let I : Env → Prop := fun ρ =>
    ρ.vars "fanout.slot.i" ≤ t ∧
    ρ.vars "fanout.slot.count" = t ∧
    ρ.vars "fanout.raw.wires" = n ∧
    ρ.arrs "fanout.slotWire" = arrOf t source ∧
    ρ.arrs "fanout.current" =
      arrOf n (stateAt source next initial (ρ.vars "fanout.slot.i")) ∧
    PrefixFilled target (ρ.arrs "fanout.predecessor") (ρ.vars "fanout.slot.i")
  have htB : t < B := by omega
  have hTargetLength : target.length = t := by simp [target, predecessorWords]
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "fanout.slot.i" < t)
      routeOccurrenceAndAdvance
      (fun ρ θ => I θ ∧ θ.vars "fanout.slot.i" = ρ.vars "fanout.slot.i" + 1)
      24 := by
    intro ρ ⟨hIρ, hlt⟩
    rcases hIρ with ⟨hle, hcount, hn, hsource, hcurrent, hprefix⟩
    let i := ρ.vars "fanout.slot.i"
    let current := stateAt source next initial i
    have hContinuationBound : ∀ j, j < i → next j < B := by
      intro j hj
      dsimp [next, continuationAddress]
      omega
    have hCurrentBound : current (source i) < B := by
      exact stateAt_bounded_on source next initial i n B
        hInitial hContinuationBound (source i) (hSources i hlt)
    have hPredLength : (ρ.arrs "fanout.predecessor").length = t := by
      rw [hprefix.1, hTargetLength]
    obtain ⟨υ, rRoute, hPredυ, hCurrentυ, hSourceυ,
      hiυ, hnυ, _, _⟩ :=
      routeOccurrence_run B n t i source current ρ hlt hWord
        (hSources i hlt) hCurrentBound rfl hn hsource hcurrent hPredLength
    have eNext : (Expr.add (.var "fanout.slot.i") (.lit 1)).evalB B υ =
        some (i + 1) := by
      simpa only [Expr.add_def, Bop.apply_add] using
        (evalB_bin (op := .add)
          (show (Expr.var "fanout.slot.i").evalB B υ = some i from
            by apply evalB_var_iff.mpr; exact ⟨hiυ.symm, by rw [hiυ]; omega⟩)
          (evalB_lit (by omega : 1 < B))
          (by simpa only [Bop.apply_add] using (show i + 1 < B by omega)))
    let θ := υ.setVar "fanout.slot.i" (i + 1)
    have rAdvance : Run B
        (.assign "fanout.slot.i" (.add (.var "fanout.slot.i") (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using Run.assign eNext
    have hTargetCell : target[i] = current (source i) := by
      simp [target, predecessorWords, predecessorAt, current, i]
    have hprefixυ : PrefixFilled target (υ.arrs "fanout.predecessor") (i + 1) := by
      rw [hPredυ, ← hTargetCell]
      exact PrefixFilled.step target (ρ.arrs "fanout.predecessor") i hprefix
        (by rw [hTargetLength]; exact hlt)
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rAdvance.frame_var "fanout.slot.count" (by decide),
          rRoute.frame_var "fanout.slot.count" (by decide)]
        exact hcount
      · simpa [θ] using hnυ
      · simpa [θ] using hSourceυ
      · simpa [θ, stateAt, current, next, continuationAddress] using hCurrentυ
      · simpa [θ] using hprefixυ
    exact ⟨θ, by simpa [routeOccurrenceAndAdvance] using rRoute.seq rAdvance,
      hIθ, by simp [θ, i]⟩
  have hloop := Spec.forRangeZero
    "fanout.slot.i" "fanout.slot.count" I t 24 htB
      (fun _ h => h.1) (fun _ h => h.2.1) hstep
  have hIzero : I (σ.setVar "fanout.slot.i" 0) := by
    refine ⟨by simp, by simpa using htσ, by simpa using hnσ,
      by simpa using hSourceσ, ?_, ?_⟩
    · simpa [stateAt] using hCurrentσ
    · apply PrefixFilled.zero
      simpa [hTargetLength] using hLengthσ
  obtain ⟨τ, rAll, hIτ, hiτ⟩ := hloop σ hIzero
  rcases hIτ with ⟨_, hcountτ, hnτ, hsourceτ, hcurrentτ, hprefixτ⟩
  refine ⟨τ, ?_, ?_, ?_, hiτ, hsourceτ, hnτ, hcountτ, ?_, ?_⟩
  · simpa [routeAllOccurrences] using rAll
  · apply PrefixFilled.finish
    change PrefixFilled target (τ.arrs "fanout.predecessor") target.length
    simpa only [hiτ, hTargetLength] using hprefixτ
  · simpa [hiτ] using hcurrentτ
  · exact rAll.frame_inp (by decide)
  · exact rAll.out_eq (by decide)

end PureCircuitFanoutRouteLoopRAM
end FairDivision.FE.Hardness
