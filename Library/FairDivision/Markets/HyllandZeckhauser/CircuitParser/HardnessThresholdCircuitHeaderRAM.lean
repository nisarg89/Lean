import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBitGraphHeaderRAM
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import Lax808846Proofs.Reasoning

/-!
# Fixed physical reader for the two Pure-Circuit dimensions

The public word starts with length-prefixed wire and gate counts. This
fixed program reuses the proved natural-header reader twice, saves the
counts, and computes the four-slot graph size and its dense edge count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphBitHeaderRAM LiteralBitEmitterRAM

/-- Numeric-bit length of one public natural header. -/
def naturalHeaderCost (k : ℕ) : ℕ :=
  (9 * (Nat.size k + 1) + 8) +
    (25 * Nat.size k + 22) + 2 + 4

/-- Parse both source dimensions and set the threshold graph dimensions. -/
def readCircuitHeader : Com :=
  .seq readBitGraphHeader
    (.seq (.assign "circuit.n" (.var "graph.n"))
      (.seq readBitGraphHeader
        (.seq (.assign "gate.count" (.var "graph.n"))
          (.seq (.assign "graph.size"
            (.add (.var "circuit.n")
              (.mul (.lit 4) (.var "gate.count"))))
            (.seq (.assign "graph.n" (.var "graph.size"))
              (.assign "graph.count"
                (.mul (.var "graph.size")
                  (.var "graph.size"))))))))

/-- Exact public-header parse and graph-size arithmetic. -/
theorem readCircuitHeader_spec
    (n m B : ℕ) (tail : List ℕ)
    (hB : 4 < B)
    (hbinaryN : 2 ^ (Nat.size n + 1) < B)
    (hbinaryM : 2 ^ (Nat.size m + 1) < B)
    (hgraphN : n * n + n + 1 < B)
    (hgraphM : m * m + m + 1 < B)
    (hsizeB : n + m * 4 < B)
    (hsquareB :
      (n + m * 4) * (n + m * 4) < B) :
    Spec B
      (fun σ =>
        σ.inp =
          bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
            bitWords (FairDivision.FE.lengthPrefixedNatBits m) ++
              tail)
      readCircuitHeader
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.count" = m ∧
        τ.vars "graph.size" = n + m * 4 ∧
        τ.vars "graph.n" = n + m * 4 ∧
        τ.vars "graph.count" =
          (n + m * 4) * (n + m * 4) ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (naturalHeaderCost n + 2 +
        naturalHeaderCost m + 2 + 6 + 2 + 4) := by
  intro σ hin
  obtain ⟨υ, hrN, hnυ, _, hinυ, houtυ⟩ :=
    (readBitGraphHeader_spec n B
      (bitWords (FairDivision.FE.lengthPrefixedNatBits m) ++ tail)
      hbinaryN hgraphN) σ (by simpa only [List.append_assoc] using hin)
  have hnEval :
      (Expr.var "graph.n").evalB B υ = some n := by
    simpa only [hnυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.n")
        (by simpa only [hnυ] using
          (show n < B by omega)))
  let θ := υ.setVar "circuit.n" n
  have hrSaveN : Run B
      (.assign "circuit.n" (.var "graph.n"))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      (Run.assign hnEval)
  have hinθ : θ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits m) ++
        tail := by
    simpa [θ, Env.setVar] using hinυ
  obtain ⟨κ, hrM, hmκ, _, hinκ, houtκ⟩ :=
    (readBitGraphHeader_spec m B tail
      hbinaryM hgraphM) θ hinθ
  have hnκ : κ.vars "circuit.n" = n := by
    rw [hrM.frame_var "circuit.n" (by decide)]
    simp [θ, Env.setVar]
  have hmEval :
      (Expr.var "graph.n").evalB B κ = some m := by
    simpa only [hmκ] using
      (evalB_var (B := B) (σ := κ)
        (x := "graph.n")
        (by simpa only [hmκ] using
          (show m < B by omega)))
  let afterGateCount := κ.setVar "gate.count" m
  have hrSaveM : Run B
      (.assign "gate.count" (.var "graph.n"))
      κ afterGateCount 2 := by
    simpa [afterGateCount, Expr.size] using
      (Run.assign hmEval)
  have wireCountSaved : afterGateCount.vars "circuit.n" = n := by
    simpa [afterGateCount, Env.setVar] using hnκ
  have gateCountSaved : afterGateCount.vars "gate.count" = m := by
    simp [afterGateCount, Env.setVar]
  have wireCountEval :
      (Expr.var "circuit.n").evalB B afterGateCount = some n := by
    simpa only [wireCountSaved] using
      (evalB_var (B := B) (σ := afterGateCount)
        (x := "circuit.n")
        (by simpa only [wireCountSaved] using
          (show n < B by omega)))
  have hfour : (Expr.lit 4).evalB B afterGateCount = some 4 :=
    evalB_lit (by omega)
  have gateCountEval :
      (Expr.var "gate.count").evalB B afterGateCount = some m := by
    simpa only [gateCountSaved] using
      (evalB_var (B := B) (σ := afterGateCount)
        (x := "gate.count")
        (by simpa only [gateCountSaved] using
          (show m < B by omega)))
  have hfourM :
      (Expr.mul (.lit 4) (.var "gate.count")).evalB B afterGateCount =
        some (4 * m) := by
    exact evalB_bin (op := .mul) hfour gateCountEval (by
      change 4 * m < B
      omega)
  have hsizeEval :
      (Expr.add (.var "circuit.n")
        (.mul (.lit 4) (.var "gate.count"))).evalB B afterGateCount =
          some (n + 4 * m) := by
    exact evalB_bin (op := .add) wireCountEval hfourM
      (by simpa [Bop.apply_add, Nat.mul_comm] using hsizeB)
  let μ := afterGateCount.setVar "graph.size" (n + m * 4)
  have hrSize : Run B
      (.assign "graph.size"
        (.add (.var "circuit.n")
          (.mul (.lit 4) (.var "gate.count"))))
      afterGateCount μ 6 := by
    simpa [μ, Expr.size, Nat.mul_comm] using
      (Run.assign hsizeEval)
  have hsizeμ : μ.vars "graph.size" =
      n + m * 4 := by
    simp [μ, Env.setVar]
  have hsizeEvalμ :
      (Expr.var "graph.size").evalB B μ =
        some (n + m * 4) := by
    simpa only [hsizeμ] using
      (evalB_var (B := B) (σ := μ)
        (x := "graph.size")
        (by simpa only [hsizeμ] using hsizeB))
  let ν := μ.setVar "graph.n" (n + m * 4)
  have hrGraphN : Run B
      (.assign "graph.n" (.var "graph.size"))
      μ ν 2 := by
    simpa [ν, Expr.size] using
      (Run.assign hsizeEvalμ)
  have hsizeν : ν.vars "graph.size" =
      n + m * 4 := by
    simpa [ν, Env.setVar] using hsizeμ
  have hsizeEvalν :
      (Expr.var "graph.size").evalB B ν =
        some (n + m * 4) := by
    simpa only [hsizeν] using
      (evalB_var (B := B) (σ := ν)
        (x := "graph.size")
        (by simpa only [hsizeν] using hsizeB))
  have hsquareEval :
      (Expr.mul (.var "graph.size")
        (.var "graph.size")).evalB B ν =
          some ((n + m * 4) * (n + m * 4)) := by
    exact evalB_bin (op := .mul) hsizeEvalν hsizeEvalν hsquareB
  let τ := ν.setVar "graph.count"
    ((n + m * 4) * (n + m * 4))
  have hrSquare : Run B
      (.assign "graph.count"
        (.mul (.var "graph.size")
          (.var "graph.size")))
      ν τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign hsquareEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hclock :
        naturalHeaderCost n + (2 + (naturalHeaderCost m + (2 + (6 + (2 + 4))))) =
          naturalHeaderCost n + 2 + naturalHeaderCost m + 2 + 6 + 2 + 4 := by omega
    rw [← hclock]
    exact hrN.seq (hrSaveN.seq
      (hrM.seq (hrSaveM.seq
        (hrSize.seq (hrGraphN.seq hrSquare)))))
  · simp [τ, ν, μ, afterGateCount, Env.setVar, hnκ]
  · simp [τ, ν, μ, afterGateCount, Env.setVar]
  · simp [τ, ν, μ, Env.setVar]
  · simp [τ, ν, Env.setVar]
  · simp [τ, Env.setVar]
  · simpa [τ, ν, μ, afterGateCount, Env.setVar] using hinκ
  · rw [hrSquare.out_eq (by decide),
      hrGraphN.out_eq (by decide),
      hrSize.out_eq (by decide),
      hrSaveM.out_eq (by decide)]
    exact houtκ.trans
      ((hrSaveN.out_eq (by decide)).trans houtυ)

end CircuitHeaderRAM
end FairDivision.FE.Hardness
