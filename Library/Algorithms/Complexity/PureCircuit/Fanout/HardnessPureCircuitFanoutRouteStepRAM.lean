import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutRoutePrefixState
import Lax808846Proofs.Lib.Fill
import Mathlib.Tactic

/-!
# One physical fanout predecessor and continuation update

This fixed RAM command reads one occurrence's old source wire, reads
that wire's current continuation, writes the predecessor table cell,
and advances precisely that old wire's continuation.  Its next fresh
wire is `n + 2 i + 1`, the numeric tagged continuation address.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutRouteStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib

/-- Read the old source and current predecessor before either store. -/
def routeOccurrence : Com :=
  .seq (.assign "fanout.route.source"
      (.get "fanout.slotWire" (.var "fanout.slot.i")))
    (.seq (.assign "fanout.route.previous"
        (.get "fanout.current" (.var "fanout.route.source")))
      (.seq (.assign "fanout.route.continuation"
          (.add (.var "fanout.raw.wires")
            (.add (.mul (.lit 2) (.var "fanout.slot.i")) (.lit 1))))
        (.seq (.store "fanout.predecessor" (.var "fanout.slot.i")
            (.var "fanout.route.previous"))
          (.store "fanout.current" (.var "fanout.route.source")
            (.var "fanout.route.continuation")))))

/-- Exact physical array update and instruction cost.  The source
array comes from enumerating actual raw gate-input ports. -/
theorem routeOccurrence_run
    (B n t i : ℕ) (source current : ℕ → ℕ) (σ : Env)
    (hi : i < t)
    (hWord : 2 * n + 2 * t + 2 < B)
    (hSourceBound : source i < n)
    (hCurrentBound : current (source i) < B)
    (hiσ : σ.vars "fanout.slot.i" = i)
    (hnσ : σ.vars "fanout.raw.wires" = n)
    (hSourceσ : σ.arrs "fanout.slotWire" = arrOf t source)
    (hCurrentσ : σ.arrs "fanout.current" = arrOf n current)
    (hPredecessorLength : (σ.arrs "fanout.predecessor").length = t) :
    ∃ τ, Run B routeOccurrence σ τ 20 ∧
      τ.arrs "fanout.predecessor" =
        (σ.arrs "fanout.predecessor").set i (current (source i)) ∧
      τ.arrs "fanout.current" =
        arrOf n (upd current (source i) (n + 2 * i + 1)) ∧
      τ.arrs "fanout.slotWire" = arrOf t source ∧
      τ.vars "fanout.slot.i" = i ∧
      τ.vars "fanout.raw.wires" = n ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hiB : i < B := by omega
  have hnB : n < B := by omega
  have hSourceB : source i < B := by omega
  have hTwice : 2 * i < B := by omega
  have hTwiceOne : 2 * i + 1 < B := by omega
  have hContinuation : n + 2 * i + 1 < B := by omega
  have eIndex : (Expr.var "fanout.slot.i").evalB B σ = some i := by
    simpa [hiσ] using (evalB_var (B := B) (σ := σ)
      (x := "fanout.slot.i") (by simpa [hiσ] using hiB))
  have hSourceGet : (σ.arrs "fanout.slotWire")[i]? = some (source i) := by
    rw [List.getElem?_eq_getElem
      (by rw [hSourceσ, length_arrOf]; exact hi)]
    simp [hSourceσ]
  let α := σ.setVar "fanout.route.source" (source i)
  have rSource : Run B
      (.assign "fanout.route.source"
        (.get "fanout.slotWire" (.var "fanout.slot.i"))) σ α 3 := by
    simpa [α, Expr.size] using
      (Run.assign (evalB_get eIndex hSourceGet hSourceB))
  have eSource : (Expr.var "fanout.route.source").evalB B α =
      some (source i) := by
    apply evalB_var_iff.mpr
    exact ⟨by simp [α], hSourceB⟩
  have hCurrentGet : (α.arrs "fanout.current")[source i]? =
      some (current (source i)) := by
    rw [List.getElem?_eq_getElem
      (by simp [α, hCurrentσ, hSourceBound])]
    simp [α, hCurrentσ]
  let β := α.setVar "fanout.route.previous" (current (source i))
  have rPrevious : Run B
      (.assign "fanout.route.previous"
        (.get "fanout.current" (.var "fanout.route.source"))) α β 3 := by
    simpa [β, Expr.size] using
      (Run.assign (evalB_get eSource hCurrentGet hCurrentBound))
  have hiβ : β.vars "fanout.slot.i" = i := by
    simpa [β, α] using hiσ
  have hnβ : β.vars "fanout.raw.wires" = n := by
    simpa [β, α] using hnσ
  have eTwice :
      (Expr.mul (.lit 2) (.var "fanout.slot.i")).evalB B β = some (2 * i) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit (by omega : 2 < B))
        (show (Expr.var "fanout.slot.i").evalB B β = some i from
          by apply evalB_var_iff.mpr; exact ⟨hiβ.symm, by simpa [hiβ] using hiB⟩)
        (by simpa only [Bop.apply_mul] using hTwice))
  have eTwiceOne :
      (Expr.add (.mul (.lit 2) (.var "fanout.slot.i")) (.lit 1)).evalB B β =
        some (2 * i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eTwice (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hTwiceOne))
  have eContinuation :
      (Expr.add (.var "fanout.raw.wires")
        (.add (.mul (.lit 2) (.var "fanout.slot.i")) (.lit 1))).evalB B β =
          some (n + 2 * i + 1) := by
    simpa only [Bop.apply_add, Nat.add_assoc] using
      (evalB_bin (op := .add)
        (show (Expr.var "fanout.raw.wires").evalB B β = some n from
          by apply evalB_var_iff.mpr; exact ⟨hnβ.symm, by simpa [hnβ] using hnB⟩)
        eTwiceOne
        (by simpa only [Bop.apply_add, Nat.add_assoc] using hContinuation))
  let γ := β.setVar "fanout.route.continuation" (n + 2 * i + 1)
  have rContinuation : Run B
      (.assign "fanout.route.continuation"
        (.add (.var "fanout.raw.wires")
          (.add (.mul (.lit 2) (.var "fanout.slot.i")) (.lit 1)))) β γ 8 := by
    simpa [γ, Expr.size] using Run.assign eContinuation
  have eIndexγ : (Expr.var "fanout.slot.i").evalB B γ = some i := by
    apply evalB_var_iff.mpr
    exact ⟨by simp [γ, β, α, hiσ], by simpa [γ, β, α, hiσ] using hiB⟩
  have ePreviousγ : (Expr.var "fanout.route.previous").evalB B γ =
      some (current (source i)) := by
    apply evalB_var_iff.mpr
    exact ⟨by simp [γ, β], hCurrentBound⟩
  let δ := γ.setArr "fanout.predecessor" i (current (source i))
  have rPredecessor : Run B
      (.store "fanout.predecessor" (.var "fanout.slot.i")
        (.var "fanout.route.previous")) γ δ 3 := by
    apply Run.store eIndexγ ePreviousγ
    simpa [γ, β, α, hPredecessorLength] using hi
  have eSourceδ : (Expr.var "fanout.route.source").evalB B δ =
      some (source i) := by
    apply evalB_var_iff.mpr
    exact ⟨by simp [δ, γ, β, α], hSourceB⟩
  have eContinuationδ : (Expr.var "fanout.route.continuation").evalB B δ =
      some (n + 2 * i + 1) := by
    apply evalB_var_iff.mpr
    exact ⟨by simp [δ, γ], hContinuation⟩
  let τ := δ.setArr "fanout.current" (source i) (n + 2 * i + 1)
  have rCurrent : Run B
      (.store "fanout.current" (.var "fanout.route.source")
        (.var "fanout.route.continuation")) δ τ 3 := by
    apply Run.store eSourceδ eContinuationδ
    simpa [δ, γ, β, α, hCurrentσ] using hSourceBound
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [routeOccurrence] using
      rSource.seq (rPrevious.seq (rContinuation.seq
        (rPredecessor.seq rCurrent)))
  · simp [τ, δ, γ, β, α]
  · simp [τ, δ, γ, β, α, hCurrentσ, set_arrOf_eq_upd]
  · simpa [τ, δ, γ, β, α] using hSourceσ
  · simpa [τ, δ, γ, β, α] using hiσ
  · simpa [τ, δ, γ, β, α] using hnσ
  · simp [τ, δ, γ, β, α]
  · simp [τ, δ, γ, β, α]

end PureCircuitFanoutRouteStepRAM
end FairDivision.FE.Hardness
