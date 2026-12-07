import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedTotalRAM
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import Mathlib.Tactic

/-!
# Total bounded wire-index field in a gate record

A wire field uses the public self-delimiting natural codec. The fixed
reader first rejects malformed or oversized fields, then checks that
the decoded number is below the declared circuit wire count. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeWireIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitLengthGuardedNatHeaderRAM
open CircuitLengthGuardedTotalRAM
open LiteralBitEmitterRAM

/-- Fixed parser for one bounded wire-index field. -/
def readSafeWireIndex : Com :=
  .seq readLengthGuardedNatHeader
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.ite
        (.lt (.var "graph.header.decoded")
          (.var "circuit.n"))
        .skip
        (.assign "input.valid" (.lit 0)))
      .skip)

/-- Every bounded Boolean field either fails or returns the exact
public finite wire index and physical residual suffix. -/
theorem readSafeWireIndex_total
    (B n cap : ℕ) (bits : List Bool)
    (hB : 2 < B)
    (hnB : n < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hinputB : bits.length + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeWireIndex
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ u tail,
            decodePureWireIndexPrefix n bits =
              some (u, tail) ∧
            τ.vars "input.valid" = 1 ∧
            τ.vars "graph.header.decoded" =
              (u : Fin n).val ∧
            τ.inp = bitWords tail) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (400 * (bits.length + 1) + 480) := by
  intro σ ⟨hn, hin, hremaining,
    hcap, hvalid, hbounded⟩
  obtain ⟨υ, hrRead, hcapυ,
    hremainingυ, hresultυ,
    hboundedυ, houtυ⟩ :=
    (readLengthGuardedNatHeader_total
      B cap bits hB hcapPos
      hwidth hinputB)
      σ ⟨hin, hremaining,
        hcap, hvalid, hbounded⟩
  have hnυ :
      υ.vars "circuit.n" = n := by
    rw [hrRead.frame_var "circuit.n"
      (by decide)]
    exact hn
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
              using (show 0 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    have hrStop : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.ite
            (.lt (.var "graph.header.decoded")
              (.var "circuit.n"))
            .skip
            (.assign "input.valid"
              (.lit 0)))
          .skip) υ υ 40 :=
      (Run.ite_false hcond
        (Run.skip (B := B) (σ := υ))).mono
          (by norm_num [Cond.size, Expr.size])
    refine ⟨υ, ?_, hnυ, hcapυ,
      hremainingυ,
      Or.inl hbad, hboundedυ,
      houtυ⟩
    simpa [readSafeWireIndex] using
      (hrRead.seq hrStop).mono
        (by omega)
  · rcases hgood with
      ⟨k, tail, hdecode,
        hvalidυ, hdecodedυ,
        hkB, _, hinυ⟩
    have houter :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some true := by
      simpa [hvalidυ] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hvalidυ]
              using (show 1 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    by_cases hk : k < n
    · have hinner :
          (Cond.lt
            (.var "graph.header.decoded")
            (.var "circuit.n")).evalB B υ =
              some true := by
        simpa [hdecodedυ, hnυ, hk] using
          (evalB_condLt
            (evalB_var (B := B) (σ := υ)
              (x := "graph.header.decoded")
              (by simpa only [hdecodedυ]
                using hkB))
            (evalB_var (B := B) (σ := υ)
              (x := "circuit.n")
              (by simpa only [hnυ]
                using hnB)))
      have hrInner : Run B
          (.ite
            (.lt (.var "graph.header.decoded")
              (.var "circuit.n"))
            .skip
            (.assign "input.valid"
              (.lit 0))) υ υ 20 :=
        (Run.ite_true
          (d := (.assign "input.valid"
            (.lit 0))) hinner
          (Run.skip (B := B) (σ := υ))).mono
            (by norm_num [Cond.size, Expr.size])
      have hrOuter : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.ite
              (.lt (.var "graph.header.decoded")
                (.var "circuit.n"))
              .skip
              (.assign "input.valid"
                (.lit 0)))
            .skip) υ υ 40 :=
        (Run.ite_true (d := (.skip : Com))
          houter hrInner).mono
            (by norm_num [Cond.size, Expr.size])
      have hpure :
          decodePureWireIndexPrefix n bits =
            some (⟨k, hk⟩, tail) := by
        simp [decodePureWireIndexPrefix,
          hdecode, hk]
      refine ⟨υ, ?_, hnυ, hcapυ,
        hremainingυ,
        Or.inr ⟨⟨k, hk⟩, tail,
          hpure, hvalidυ, hdecodedυ,
          hinυ⟩,
        hboundedυ, houtυ⟩
      simpa [readSafeWireIndex] using
        (hrRead.seq hrOuter).mono
          (by omega)
    · have hinner :
          (Cond.lt
            (.var "graph.header.decoded")
            (.var "circuit.n")).evalB B υ =
              some false := by
        simpa [hdecodedυ, hnυ, hk] using
          (evalB_condLt
            (evalB_var (B := B) (σ := υ)
              (x := "graph.header.decoded")
              (by simpa only [hdecodedυ]
                using hkB))
            (evalB_var (B := B) (σ := υ)
              (x := "circuit.n")
              (by simpa only [hnυ]
                using hnB)))
      let τ := υ.setVar "input.valid" 0
      have hrInvalid : Run B
          (.assign "input.valid" (.lit 0))
          υ τ 2 := by
        simpa [τ, Expr.size] using
          Run.assign
            (evalB_lit
              (by omega : 0 < B))
      have hrInner : Run B
          (.ite
            (.lt (.var "graph.header.decoded")
              (.var "circuit.n"))
            .skip
            (.assign "input.valid"
              (.lit 0))) υ τ 20 :=
        (Run.ite_false
          (c := (.skip : Com))
          hinner hrInvalid).mono
            (by norm_num [Cond.size, Expr.size])
      have hrOuter : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.ite
              (.lt (.var "graph.header.decoded")
                (.var "circuit.n"))
              .skip
              (.assign "input.valid"
                (.lit 0)))
            .skip) υ τ 40 :=
        (Run.ite_true (d := (.skip : Com))
          houter hrInner).mono
            (by norm_num [Cond.size, Expr.size])
      refine ⟨τ, ?_, ?_, ?_, ?_,
        Or.inl ?_,
        hrOuter.inpBounded hboundedυ,
        ?_⟩
      · simpa [readSafeWireIndex] using
          (hrRead.seq hrOuter).mono
            (by omega)
      · simpa [τ, Env.setVar] using
          hnυ
      · simpa [τ, Env.setVar] using
          hcapυ
      · simpa [τ, Env.setVar] using
          hremainingυ
      · simp [τ, Env.setVar]
      · exact (hrInvalid.out_eq
          (by decide)).trans houtυ

end CircuitSafeWireIndexRAM
end FairDivision.FE.Hardness
