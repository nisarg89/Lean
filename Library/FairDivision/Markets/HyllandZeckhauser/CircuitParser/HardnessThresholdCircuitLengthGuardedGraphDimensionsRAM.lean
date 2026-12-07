import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedDimensionsCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGraphDimensionsRAM
import Mathlib.Tactic

/-!
# Guarded graph-dimension arithmetic after public source parsing

The fixed circuit reader rejects malformed dimension fields before
computing the gadget size and adjacency-array length. On canonical
promised input it stores the exact values used by the manuscript's
gadget. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitLengthGuardedGraphDimensionsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitLengthGuardedDimensionsRAM
open CircuitLengthGuardedDimensionsCanonicalRAM
open LiteralBitEmitterRAM

/-- Dimension arithmetic runs only after both public fields were
accepted. -/
def readLengthGuardedGraphDimensions : Com :=
  .seq readLengthGuardedCircuitDimensions
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.seq
        (.assign "graph.size"
          (.add (.var "circuit.n")
            (.mul (.lit 4)
              (.var "gate.count"))))
        (.assign "graph.count"
          (.mul (.var "graph.size")
            (.var "graph.size"))))
      .skip)

/-- Exact graph size, dense-entry count, and unread gate table on a
canonical public circuit word. -/
theorem readLengthGuardedGraphDimensions_canonical
    {n m B : ℕ} (C : PureCircuit n m)
    (hBoundN : n ≤ 2 *
      (bitWords (pureCircuitBits C)).length)
    (hBoundM : m ≤ 2 *
      (bitWords (pureCircuitBits C)).length)
    (hB :
      16 * ((bitWords
        (pureCircuitBits C)).length + 1) ^ 2 < B)
    (hsizeB : n + m * 4 < B)
    (hsquareB :
      (n + m * 4) * (n + m * 4) < B) :
    Spec B
      (fun σ =>
        σ.inp =
          (bitWords (pureCircuitBits C)).length ::
            bitWords (pureCircuitBits C) ∧
        σ.InpBounded B)
      readLengthGuardedGraphDimensions
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.count" = m ∧
        τ.vars "graph.size" = n + m * 4 ∧
        τ.vars "graph.count" =
          (n + m * 4) * (n + m * 4) ∧
        τ.inp =
          bitWords (pureGateTableBits n m C.gate) ∧
        τ.vars "input.remaining" =
          (bitWords
            (pureGateTableBits n m C.gate)).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (9 + guardedNatCost n + 2 +
        guardedNatCost m + 2 + 100 + 30) := by
  intro σ ⟨hin, hbounded⟩
  have hsplit :
      bitWords (pureCircuitBits C) =
        bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords
          (FairDivision.FE.lengthPrefixedNatBits m) ++
        bitWords
          (pureGateTableBits n m C.gate) := by
    simp [pureCircuitBits, bitWords,
      List.map_append, List.append_assoc]
  have hinput :
      σ.inp =
        (bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++
          bitWords
            (FairDivision.FE.lengthPrefixedNatBits m) ++
          bitWords
            (pureGateTableBits n m C.gate)).length ::
        (bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++
          bitWords
            (FairDivision.FE.lengthPrefixedNatBits m) ++
          bitWords
            (pureGateTableBits n m C.gate)) := by
    simpa only [hsplit] using hin
  obtain ⟨υ, hrDims, hnυ, hmυ,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (readLengthGuardedCircuitDimensions_canonical
      B n m
      (bitWords
        (pureGateTableBits n m C.gate))
      (by simpa only [hsplit] using hBoundN)
      (by simpa only [hsplit] using hBoundM)
      (by simpa only [hsplit] using hB))
      σ ⟨hinput, hbounded⟩
  have hPower : 0 < ((bitWords (pureCircuitBits C)).length + 1) ^ 2 :=
    Nat.pow_pos (Nat.succ_pos _)
  have hLarge : 4 < B := by omega
  have hcond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ =
          some true := by
    have hone : 1 < B := by omega
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalidυ]
            using hone))
        (evalB_lit hone))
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
        some (n + m * 4) := by
    rw [← hsizeθ]
    apply evalB_var
    rwa [hsizeθ]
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
  have hrArithmetic : Run B
      (.seq
        (.assign "graph.size"
          (.add (.var "circuit.n")
            (.mul (.lit 4)
              (.var "gate.count"))))
        (.assign "graph.count"
          (.mul (.var "graph.size")
            (.var "graph.size"))))
      υ τ 10 :=
    hrSize.seq hrSquare
  have hrBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.seq
          (.assign "graph.size"
            (.add (.var "circuit.n")
              (.mul (.lit 4)
                (.var "gate.count"))))
          (.assign "graph.count"
            (.mul (.var "graph.size")
              (.var "graph.size"))))
        .skip) υ τ 30 :=
    (Run.ite_true (d := (.skip : Com))
      hcond hrArithmetic).mono (by simp [Cond.size, Expr.size])
  have hr : Run B
      readLengthGuardedGraphDimensions
      σ τ
      (9 + guardedNatCost n + 2 +
        guardedNatCost m + 2 + 100 + 30) := by
    simpa [readLengthGuardedGraphDimensions]
      using hrDims.seq hrBranch
  refine ⟨τ, hr, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_,
    hr.inpBounded hbounded, ?_⟩
  · simpa [τ, θ, Env.setVar]
      using hnυ
  · simpa [τ, θ, Env.setVar]
      using hmυ
  · simpa [τ, Env.setVar]
      using hsizeθ
  · simp [τ, Env.setVar]
  · simpa [τ, θ, Env.setVar]
      using hinυ
  · simpa [τ, θ, Env.setVar]
      using hremainingυ
  · simpa [τ, θ, Env.setVar]
      using hvalidυ
  · rw [hrSquare.out_eq (by decide),
      hrSize.out_eq (by decide), houtυ]

end CircuitLengthGuardedGraphDimensionsRAM
end FairDivision.FE.Hardness
