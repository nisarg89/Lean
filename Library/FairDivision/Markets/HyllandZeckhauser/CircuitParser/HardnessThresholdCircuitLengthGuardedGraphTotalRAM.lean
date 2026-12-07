import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedGraphDimensionsRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedDimensionsRAM
import Mathlib.Tactic

/-!
# Total graph-dimension arithmetic on arbitrary Boolean source words

The fixed graph-size assignments run only after both dimension fields
were accepted. The accepted values are bounded by the input-length
cap, so the square fits a fixed quadratic machine width. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitLengthGuardedGraphTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitLengthGuardedDimensionsRAM
open CircuitLengthGuardedGraphDimensionsRAM
open LiteralBitEmitterRAM

/-- Every Boolean source word either rejects during dimension
parsing or produces exact graph dimensions for its decoded counts. -/
theorem readLengthGuardedGraphDimensions_total
    (B : ℕ) (bits : List Bool)
    (hB : 10000 * (bits.length + 1) ^ 2 < B) :
    Spec B
      (fun σ =>
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      readLengthGuardedGraphDimensions
      (fun σ τ =>
        τ.vars "input.cap" =
          4 * (bits.length + 1) ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ n m table,
            FairDivision.FE.decodeRationalDimensionsPrefix
              bits = some ((n, m), table) ∧
            τ.vars "input.valid" = 1 ∧
            τ.vars "circuit.n" = n ∧
            τ.vars "gate.count" = m ∧
            τ.vars "graph.size" = n + m * 4 ∧
            τ.vars "graph.count" =
              (n + m * 4) * (n + m * 4) ∧
            n < 16 * (bits.length + 1) ∧
            m < 16 * (bits.length + 1) ∧
            τ.inp = bitWords table) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (1000 * (bits.length + 1) + 1100) := by
  intro σ ⟨hin, hbounded⟩
  have hdimWidth :
      16 * (bits.length + 1) ^ 2 < B := by
    nlinarith
  obtain ⟨υ, hrDims, hcapυ,
    hremainingυ, hresultυ,
    hboundedυ, houtυ⟩ :=
    (readLengthGuardedCircuitDimensions_total
      B bits hdimWidth)
      σ ⟨hin, hbounded⟩
  rcases hresultυ with hbad | hgood
  · have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some false := by
      simpa [hbad] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hbad]
              using (show 0 < B by
                nlinarith)))
          (evalB_lit
            (by nlinarith : 1 < B)))
    have hrStop : Run B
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
          .skip) υ υ 30 :=
      (Run.ite_false hcond
        (Run.skip (B := B) (σ := υ))).mono
          (by simp [Cond.size, Expr.size])
    refine ⟨υ, ?_, hcapυ, hremainingυ,
      Or.inl hbad, hboundedυ, houtυ⟩
    unfold readLengthGuardedGraphDimensions
    exact (hrDims.seq hrStop).mono (by omega)
  · rcases hgood with
      ⟨n, m, table, hparse,
        hvalidυ, hnυ, hmυ,
        hnCap, hmCap, hinυ⟩
    have hLpos :
        0 < bits.length + 1 := by omega
    have hsize :
        n + m * 4 ≤
          80 * (bits.length + 1) := by
      nlinarith
    have hsizeB : n + m * 4 < B := by
      nlinarith [hB]
    have hsquareB :
        (n + m * 4) * (n + m * 4) < B := by
      have hsq := Nat.mul_le_mul hsize hsize
      nlinarith [hB]
    have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some true := by
      simpa [hvalidυ] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hvalidυ]
              using (show 1 < B by
                nlinarith)))
          (evalB_lit
            (by nlinarith : 1 < B)))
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
      evalB_lit (by nlinarith : 4 < B)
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
    have hevalSize :
        (Expr.var "graph.size").evalB B θ =
          some (n + m * 4) :=
      evalB_var (by
        simpa [θ, Env.setVar] using hsizeB)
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
        hcond hrArithmetic).mono
          (by simp [Cond.size, Expr.size])
    have hr : Run B
        readLengthGuardedGraphDimensions
        σ τ
        (1000 * (bits.length + 1) + 1100) := by
      unfold readLengthGuardedGraphDimensions
      exact (hrDims.seq hrBranch).mono (by omega)
    refine ⟨τ, hr, ?_, ?_,
      Or.inr ⟨n, m, table,
        hparse, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩,
      hr.inpBounded hbounded, ?_⟩
    · simpa [τ, θ, Env.setVar]
        using hcapυ
    · simpa [τ, θ, Env.setVar]
        using hremainingυ
    · simpa [τ, θ, Env.setVar]
        using hvalidυ
    · simpa [τ, θ, Env.setVar]
        using hnυ
    · simpa [τ, θ, Env.setVar]
        using hmυ
    · simp [τ, θ, Env.setVar]
    · simp [τ, Env.setVar]
    · nlinarith [hnCap]
    · nlinarith [hmCap]
    · simpa [τ, θ, Env.setVar]
        using hinυ
    · rw [hrSquare.out_eq (by decide),
        hrSize.out_eq (by decide),
        houtυ]

end CircuitLengthGuardedGraphTotalRAM
end FairDivision.FE.Hardness
