import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedTotalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitInputCapRAM
import ArithmeticPrograms.Rational.RationalDimensionStream
import Mathlib.Tactic

/-!
# Total fixed parser for the two public circuit dimensions

The physical length word prepares a common cap. The two natural
fields are then read in order, with an early exit after either
invalid field. A successful run agrees with the public two-field
prefix decoder and leaves the gate-table suffix untouched. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitLengthGuardedDimensionsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open CircuitInputCapRAM
open CircuitLengthGuardedNatHeaderRAM
open CircuitLengthGuardedTotalRAM
open CircuitSafeHeaderSemantic
open LiteralBitEmitterRAM

/-- The first invalid field prevents the second parser from running;
the second invalid field prevents storage of the gate count. -/
def readLengthGuardedCircuitDimensions : Com :=
  .seq (.seq startInput prepareInputCap)
    (.seq readLengthGuardedNatHeader
      (.ite (.eq (.var "input.valid") (.lit 1))
        (.seq
          (.assign "circuit.n"
            (.var "graph.header.decoded"))
          (.seq readLengthGuardedNatHeader
            (.ite
              (.eq (.var "input.valid") (.lit 1))
              (.assign "gate.count"
                (.var "graph.header.decoded"))
              .skip)))
        .skip))

/-- A successful physical two-field read is exactly a successful
public pure dimension parse. Every Boolean word takes a bounded
physical branch. -/
theorem readLengthGuardedCircuitDimensions_total
    (B : ℕ) (bits : List Bool)
    (hB : 16 * (bits.length + 1) ^ 2 < B) :
    Spec B
      (fun σ =>
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      readLengthGuardedCircuitDimensions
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
            n < 4 * (4 * (bits.length + 1)) ∧
            m < 4 * (4 * (bits.length + 1)) ∧
            τ.inp = bitWords table) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (1000 * (bits.length + 1) + 1000) := by
  intro σ ⟨hin, hbounded⟩
  let cap := 4 * (bits.length + 1)
  have hcapPos : 0 < cap := by
    simp [cap]
  have hcapWidth : 4 * cap < B := by
    dsimp [cap]
    have hpos : 1 ≤ bits.length + 1 := by
      omega
    nlinarith
  have hcapB : cap < B := by omega
  have hinputB : bits.length + 1 < B := by
    have hpos : 1 ≤ bits.length + 1 := by
      omega
    nlinarith
  have hstartB :
      4 * ((bitWords bits).length + 1) < B := by
    simpa [bitWords, cap] using hcapB
  obtain ⟨υ, hrStart, hinυ,
    hremainingυ, hvalidυ,
    hcapυ, hboundedυ, houtυ⟩ :=
    (startAndCapInput_spec B
      (bitWords bits) hstartB)
      σ ⟨by simpa [bitWords] using hin,
        hbounded⟩
  have hcapStart : υ.vars "input.cap" = cap := by
    simpa [bitWords, cap] using hcapυ
  obtain ⟨θ, hrFirst, hcapθ,
    hremainingθ, hresultθ,
    hboundedθ, houtθ⟩ :=
    (readLengthGuardedNatHeader_total
      B cap bits (by omega)
      hcapPos hcapWidth hinputB)
      υ ⟨hinυ,
        by simpa [bitWords] using hremainingυ,
        hcapStart, hvalidυ, hboundedυ⟩
  rcases hresultθ with hfirstInvalid | hfirstGood
  · have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B θ =
            some false := by
      simpa [hfirstInvalid] using
        (evalB_condEq
          (evalB_var (B := B) (σ := θ)
            (x := "input.valid")
            (by simpa only [hfirstInvalid]
              using (show 0 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    have hrStop : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.seq
            (.assign "circuit.n"
              (.var "graph.header.decoded"))
            (.seq readLengthGuardedNatHeader
              (.ite
                (.eq (.var "input.valid")
                  (.lit 1))
                (.assign "gate.count"
                  (.var "graph.header.decoded"))
                .skip)))
          .skip) θ θ 40 :=
      (Run.ite_false hcond
        (Run.skip (B := B) (σ := θ))).mono
          (by simp [Cond.size, Expr.size])
    refine ⟨θ, ?_, hcapθ,
      hremainingθ,
      Or.inl hfirstInvalid,
      hboundedθ, ?_⟩
    · simpa [readLengthGuardedCircuitDimensions]
        using
          (hrStart.seq
            (hrFirst.seq hrStop)).mono
              (by omega)
    · rw [houtθ, houtυ]
  · rcases hfirstGood with
      ⟨n, rest, hfirstParse,
        hfirstValid, hdecodedN,
        hnB, hnCap, hinθ⟩
    have hfirstCond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B θ =
            some true := by
      simpa [hfirstValid] using
        (evalB_condEq
          (evalB_var (B := B) (σ := θ)
            (x := "input.valid")
            (by simpa only [hfirstValid]
              using (show 1 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    let κ := θ.setVar "circuit.n" n
    have hevalN :
        (Expr.var "graph.header.decoded").evalB B θ =
          some n := by
      simpa only [hdecodedN] using
        (evalB_var (B := B) (σ := θ) (x := "graph.header.decoded")
          (by simpa only [hdecodedN] using hnB))
    have hrSaveN : Run B
        (.assign "circuit.n"
          (.var "graph.header.decoded"))
        θ κ 2 := by
      simpa [κ, Expr.size] using
        Run.assign hevalN
    have hrestLength : rest.length + 1 ≤ bits.length := by
      obtain ⟨k, body, _, hshape, _⟩ :=
        decodeLengthPrefixedNatPrefix_success_shape
          bits n rest hfirstParse
      rw [hshape]
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    have hrestB : rest.length + 1 < B := by omega
    have hsecondPre :
        κ.inp = bitWords rest ∧
        κ.vars "input.remaining" =
          rest.length ∧
        κ.vars "input.cap" = cap ∧
        κ.vars "input.valid" = 1 ∧
        κ.InpBounded B := by
      refine ⟨by simpa [κ, Env.setVar]
          using hinθ,
        ?_, ?_, ?_,
        hrSaveN.inpBounded hboundedθ⟩
      · have hremain :
            θ.vars "input.remaining" =
              rest.length := by
          simpa [hinθ, bitWords] using
            hremainingθ
        simpa [κ, Env.setVar] using
          hremain
      · simpa [κ, Env.setVar]
          using hcapθ
      · simpa [κ, Env.setVar]
          using hfirstValid
    obtain ⟨afterSecond, hrSecond, hcapSecond,
      hremainingSecond, hresultSecond,
      hboundedSecond, houtSecond⟩ :=
      (readLengthGuardedNatHeader_total
        B cap rest (by omega)
        hcapPos hcapWidth hrestB)
        κ hsecondPre
    rcases hresultSecond with hsecondInvalid | hsecondGood
    · have hsecondCond :
          (Cond.eq (.var "input.valid")
            (.lit 1)).evalB B afterSecond =
              some false := by
        simpa [hsecondInvalid] using
          (evalB_condEq
            (evalB_var (B := B) (σ := afterSecond)
              (x := "input.valid")
              (by simpa only [hsecondInvalid]
                using (show 0 < B by omega)))
            (evalB_lit
              (by omega : 1 < B)))
      have hrStop : Run B
          (.ite
            (.eq (.var "input.valid")
              (.lit 1))
            (.assign "gate.count"
              (.var "graph.header.decoded"))
            .skip) afterSecond afterSecond 40 :=
        (Run.ite_false hsecondCond
          (Run.skip (B := B) (σ := afterSecond))).mono
            (by simp [Cond.size, Expr.size])
      have hrOuter : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.seq
              (.assign "circuit.n"
                (.var "graph.header.decoded"))
              (.seq readLengthGuardedNatHeader
                (.ite
                  (.eq (.var "input.valid")
                    (.lit 1))
                  (.assign "gate.count"
                    (.var "graph.header.decoded"))
                  .skip)))
            .skip) θ afterSecond
          (500 * (bits.length + 1) + 500) :=
        (Run.ite_true (d := (.skip : Com))
          hfirstCond
          (hrSaveN.seq
            (hrSecond.seq hrStop))).mono
              (by simp [Cond.size, Expr.size] <;> omega)
      refine ⟨afterSecond, ?_, hcapSecond,
        hremainingSecond,
        Or.inl hsecondInvalid,
        hboundedSecond, ?_⟩
      · simpa [readLengthGuardedCircuitDimensions]
          using
            (hrStart.seq
              (hrFirst.seq hrOuter)).mono
                (by omega)
      · rw [houtSecond,
          hrSaveN.out_eq (by decide),
          houtθ, houtυ]
    · rcases hsecondGood with
        ⟨m, table, hsecondParse,
          hsecondValid, hdecodedM,
          hmB, hmCap, hinSecond⟩
      have hsecondCond :
          (Cond.eq (.var "input.valid")
            (.lit 1)).evalB B afterSecond =
              some true := by
        simpa [hsecondValid] using
          (evalB_condEq
            (evalB_var (B := B) (σ := afterSecond)
              (x := "input.valid")
              (by simpa only [hsecondValid]
                using (show 1 < B by omega)))
            (evalB_lit
              (by omega : 1 < B)))
      let τ := afterSecond.setVar "gate.count" m
      have hevalM :
          (Expr.var "graph.header.decoded").evalB B afterSecond =
            some m := by
        simpa only [hdecodedM] using
          (evalB_var (B := B) (σ := afterSecond) (x := "graph.header.decoded")
            (by simpa only [hdecodedM] using hmB))
      have hrSaveM : Run B
          (.assign "gate.count"
            (.var "graph.header.decoded"))
          afterSecond τ 2 := by
        simpa [τ, Expr.size] using
          Run.assign hevalM
      have hrInner : Run B
          (.ite
            (.eq (.var "input.valid")
              (.lit 1))
            (.assign "gate.count"
              (.var "graph.header.decoded"))
            .skip) afterSecond τ 40 :=
        (Run.ite_true (d := (.skip : Com))
          hsecondCond hrSaveM).mono
            (by simp [Cond.size, Expr.size])
      have hrOuter : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.seq
              (.assign "circuit.n"
                (.var "graph.header.decoded"))
              (.seq readLengthGuardedNatHeader
                (.ite
                  (.eq (.var "input.valid")
                    (.lit 1))
                  (.assign "gate.count"
                    (.var "graph.header.decoded"))
                  .skip)))
            .skip) θ τ
          (500 * (bits.length + 1) + 500) :=
        (Run.ite_true (d := (.skip : Com))
          hfirstCond
          (hrSaveN.seq
            (hrSecond.seq hrInner))).mono
              (by simp [Cond.size, Expr.size] <;> omega)
      have hparseBoth :
          FairDivision.FE.decodeRationalDimensionsPrefix
            bits = some ((n, m), table) := by
        simp [FairDivision.FE.decodeRationalDimensionsPrefix,
          hfirstParse, hsecondParse]
      have hnSecond :
          afterSecond.vars "circuit.n" = n := by
        rw [hrSecond.frame_var "circuit.n"
          (by decide)]
        simp [κ, Env.setVar]
      have hcapτ :
          τ.vars "input.cap" = cap := by
        simpa [τ, Env.setVar]
          using hcapSecond
      have hremainingτ :
          τ.vars "input.remaining" =
            τ.inp.length := by
        simpa [τ, Env.setVar]
          using hremainingSecond
      have hinτ :
          τ.inp = bitWords table := by
        simpa [τ, Env.setVar]
          using hinSecond
      have hvalidτ :
          τ.vars "input.valid" = 1 := by
        simpa [τ, Env.setVar]
          using hsecondValid
      have hnτ : τ.vars "circuit.n" = n := by
        simpa [τ, Env.setVar]
          using hnSecond
      have hmτ : τ.vars "gate.count" = m := by
        simp [τ, Env.setVar]
      refine ⟨τ, ?_, hcapτ,
        hremainingτ,
        Or.inr ⟨n, m, table,
          hparseBoth, hvalidτ, hnτ,
          hmτ,
          by simpa [cap] using hnCap,
          by simpa [cap] using hmCap,
          hinτ⟩,
        hrSaveM.inpBounded hboundedSecond,
        ?_⟩
      · simpa [readLengthGuardedCircuitDimensions]
          using
            (hrStart.seq
              (hrFirst.seq hrOuter)).mono
                (by omega)
      · rw [hrSaveM.out_eq (by decide),
          houtSecond,
          hrSaveN.out_eq (by decide),
          houtθ, houtυ]

end CircuitLengthGuardedDimensionsRAM
end FairDivision.FE.Hardness
