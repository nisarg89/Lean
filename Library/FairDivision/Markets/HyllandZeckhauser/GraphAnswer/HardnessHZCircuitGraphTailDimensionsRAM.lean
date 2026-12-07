import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGraphDimensionsRAM
import Mathlib.Tactic

/-!
# Safe circuit graph dimensions with a following answer frame

The physical length word covers both the canonical circuit field and a
following HZ answer frame. The safe dimension reader consumes only the
two circuit headers, so the gate table and answer frame remain together.
This is the first exact tape-suffix bridge for the fixed graph producer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGraphTailDimensionsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitSafeDimensionsRAM
open CircuitSafeGraphDimensionsRAM

theorem readSafeGraphDimensions_canonical_withTail
    {n m B : ℕ} (C : PureCircuit n m)
    (tail : List ℕ)
    (hB : 4 < B)
    (hbinN : 2 ^ (Nat.size n + 1) < B)
    (hbinM : 2 ^ (Nat.size m + 1) < B)
    (hfullB :
      (bitWords (pureCircuitBits C) ++ tail).length < B)
    (hsizeB : n + m * 4 < B)
    (hsquareB :
      (n + m * 4) * (n + m * 4) < B) :
    Spec B
      (fun σ =>
        σ.inp =
          (bitWords (pureCircuitBits C) ++ tail).length ::
            (bitWords (pureCircuitBits C) ++ tail) ∧
        σ.InpBounded B)
      readSafeGraphDimensions
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.count" = m ∧
        τ.vars "graph.size" = n + m * 4 ∧
        τ.vars "graph.count" =
          (n + m * 4) * (n + m * 4) ∧
        τ.inp =
          bitWords (pureGateTableBits n m C.gate) ++ tail ∧
        τ.vars "input.remaining" =
          (bitWords (pureGateTableBits n m C.gate) ++
            tail).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (3 + safeNatCost n + 2 +
        safeNatCost m + 2 + 6 + 4) := by
  intro σ ⟨hin, hbounded⟩
  have hsplit :
      bitWords (pureCircuitBits C) ++ tail =
        bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords
          (FairDivision.FE.lengthPrefixedNatBits m) ++
        (bitWords (pureGateTableBits n m C.gate) ++
          tail) := by
    simp [pureCircuitBits, bitWords,
      List.map_append, List.append_assoc]
  have hinput :
      σ.inp =
        (bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++
          bitWords
            (FairDivision.FE.lengthPrefixedNatBits m) ++
          (bitWords (pureGateTableBits n m C.gate) ++
            tail)).length ::
        (bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++
          bitWords
            (FairDivision.FE.lengthPrefixedNatBits m) ++
          (bitWords (pureGateTableBits n m C.gate) ++
            tail)) := by
    simpa only [hsplit] using hin
  obtain ⟨υ, hrDims, hnυ, hmυ,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (readSafeCircuitDimensions_canonical
      B n m
      (bitWords (pureGateTableBits n m C.gate) ++ tail)
      (by omega) hbinN hbinM
      (by simpa only [hsplit] using hfullB))
      σ ⟨hinput, hbounded⟩
  have hevalN :
      (Expr.var "circuit.n").evalB B υ =
        some n := by
    rw [← hnυ]
    apply evalB_var
    rw [hnυ]
    omega
  have hevalM :
      (Expr.var "gate.count").evalB B υ =
        some m := by
    rw [← hmυ]
    apply evalB_var
    rw [hmυ]
    omega
  have hfour :
      (Expr.lit 4).evalB B υ =
        some 4 :=
    evalB_lit (by omega)
  have hfourM :
      (Expr.mul (.lit 4)
        (.var "gate.count")).evalB B υ =
          some (4 * m) := by
    exact evalB_bin (op := .mul) hfour hevalM (by
      change 4 * m < B
      omega)
  have hsizeEval :
      (Expr.add (.var "circuit.n")
        (.mul (.lit 4)
          (.var "gate.count"))).evalB B υ =
          some (n + 4 * m) := by
    exact evalB_bin (op := .add) hevalN hfourM (by
      change n + 4 * m < B
      omega)
  let θ := υ.setVar "graph.size"
    (n + m * 4)
  have hrSize : Run B
      (.assign "graph.size"
        (.add (.var "circuit.n")
          (.mul (.lit 4)
            (.var "gate.count"))))
      υ θ 6 := by
    simpa [θ, Expr.size, Nat.mul_comm]
      using Run.assign hsizeEval
  have hsizeθ :
      θ.vars "graph.size" =
        n + m * 4 := by
    simp [θ, Env.setVar]
  have hevalSize :
      (Expr.var "graph.size").evalB B θ =
        some (n + m * 4) :=
    evalB_var (by simpa [hsizeθ] using
      hsizeB)
  have hsquareEval :
      (Expr.mul (.var "graph.size")
        (.var "graph.size")).evalB B θ =
          some ((n + m * 4) *
            (n + m * 4)) := by
    exact evalB_bin (op := .mul) hevalSize hevalSize hsquareB
  let τ := θ.setVar "graph.count"
    ((n + m * 4) * (n + m * 4))
  have hrSquare : Run B
      (.assign "graph.count"
        (.mul (.var "graph.size")
          (.var "graph.size")))
      θ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign hsquareEval
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hrSquare.inpBounded
      (hrSize.inpBounded hboundedυ), ?_⟩
  · simpa [readSafeGraphDimensions,
      Nat.add_assoc] using
      hrDims.seq (hrSize.seq hrSquare)
  · simpa [τ, θ, Env.setVar] using hnυ
  · simpa [τ, θ, Env.setVar] using hmυ
  · simpa [τ, Env.setVar] using hsizeθ
  · simp [τ, Env.setVar]
  · simpa [τ, θ, Env.setVar] using hinυ
  · simpa [τ, θ, Env.setVar] using
      hremainingυ
  · simpa [τ, θ, Env.setVar] using hvalidυ
  · rw [hrSquare.out_eq (by decide),
      hrSize.out_eq (by decide), houtυ]

end CircuitSafeGraphTailDimensionsRAM
end FairDivision.FE.Hardness
