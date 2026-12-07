import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordProgram
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateParserSemanticBounds
import Mathlib.Tactic

/-!
# Total guarded two-wire record fields

A failed first field skips the second. On a successful first field,
the same total bounded reader consumes the second. Every successful
physical run agrees with the two public wire-index parses. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeTwoWireTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateRecordProgram
open CircuitSafeWireIndexRAM
open CircuitGateParserSemanticBounds
open LiteralBitEmitterRAM

/-- Semantic counterpart of the two fixed bounded wire reads. -/
def decodePureTwoWirePrefix
    (n : ℕ) (bits : List Bool) :
    Option ((Fin n × Fin n) × List Bool) := do
  let (u, rest) ← decodePureWireIndexPrefix n bits
  let (v, tail) ← decodePureWireIndexPrefix n rest
  pure ((u, v), tail)

/-- A successful pair of bounded fields leaves a strictly shorter
source suffix. -/
theorem decodePureTwoWirePrefix_suffix_lt
    (n : ℕ) (bits : List Bool)
    (u v : Fin n) (tail : List Bool)
    (h : decodePureTwoWirePrefix n bits =
      some ((u, v), tail)) :
    tail.length < bits.length := by
  unfold decodePureTwoWirePrefix at h
  cases hu : decodePureWireIndexPrefix n bits with
  | none =>
      simp [hu] at h
  | some ur =>
      rcases ur with ⟨u', rest⟩
      cases hv : decodePureWireIndexPrefix n rest with
      | none =>
          simp [hu, hv] at h
      | some vr =>
          rcases vr with ⟨v', tail'⟩
          have heq :
              ((u', v'), tail') =
                ((u, v), tail) := by
            exact Option.some.inj
              (by simpa [hu, hv] using h)
          cases heq
          have hfirst :=
            wireIndex_suffix_lt n bits u rest hu
          have hsecond :=
            wireIndex_suffix_lt n rest v tail hv
          omega

/-- On every Boolean source suffix, the two-wire command either
rejects or returns exactly the two finite indices and suffix of the
public decoder. -/
theorem readSafeTwoWireFields_total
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
      readSafeTwoWireFields
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ u v tail,
            decodePureTwoWirePrefix n bits =
              some ((u, v), tail) ∧
            τ.vars "input.valid" = 1 ∧
            τ.vars "gate.u" = u.val ∧
            τ.vars "gate.v" = v.val ∧
            τ.inp = bitWords tail) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (1000 * (bits.length + 1) + 1200) := by
  intro σ ⟨hn, hin, hremaining,
    hcap, hvalid, hbounded⟩
  obtain ⟨υ, hrFirst, hnυ,
    hcapυ, hremainingυ,
    hresultυ, hboundedυ, houtυ⟩ :=
    (readSafeWireIndex_total B n cap
      bits hB hnB hcapPos
      hwidth hinputB) σ
      ⟨hn, hin, hremaining,
       hcap, hvalid, hbounded⟩
  rcases hresultυ with hbadFirst | hgoodFirst
  · have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some false := by
      simpa [hbadFirst] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hbadFirst]
              using (show 0 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    have hrSkip : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.seq
            (.assign "gate.u"
              (.var "graph.header.decoded"))
            (.seq readSafeWireIndex
              (.ite (.eq (.var "input.valid")
                  (.lit 1))
                (.assign "gate.v"
                  (.var "graph.header.decoded"))
                .skip)))
          .skip) υ υ 40 :=
      (Run.ite_false hcond
        (Run.skip (B := B) (σ := υ))).mono
          (by norm_num [Cond.size, Expr.size])
    refine ⟨υ, ?_, hnυ, hcapυ,
      hremainingυ, Or.inl hbadFirst,
      hboundedυ, houtυ⟩
    simpa [readSafeTwoWireFields] using
      (hrFirst.seq hrSkip).mono
        (by omega)
  · rcases hgoodFirst with
      ⟨u, rest, hparseU,
        hvalidυ, hdecodedU, hinυ⟩
    have hrestLt :
        rest.length < bits.length :=
      wireIndex_suffix_lt n bits u rest
        hparseU
    have hrestB : rest.length + 1 < B := by
      omega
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
    let κ := υ.setVar "gate.u" u.val
    have hrSaveU : Run B
        (.assign "gate.u"
          (.var "graph.header.decoded"))
        υ κ 2 := by
      simpa [κ, Expr.size, hdecodedU] using
        (Run.assign (x := "gate.u")
          (evalB_var (B := B) (σ := υ)
            (x := "graph.header.decoded")
            (by simpa only [hdecodedU]
              using (show u.val < B by omega))))
    have hnκ : κ.vars "circuit.n" = n := by
      simpa [κ, Env.setVar] using hnυ
    have hcapκ : κ.vars "input.cap" = cap := by
      simpa [κ, Env.setVar] using hcapυ
    have hremainingκ :
        κ.vars "input.remaining" =
          rest.length := by
      simpa [κ, Env.setVar, hinυ,
        bitWords] using hremainingυ
    have hvalidκ :
        κ.vars "input.valid" = 1 := by
      simpa [κ, Env.setVar] using hvalidυ
    obtain ⟨θ, hrSecond, hnθ,
      hcapθ, hremainingθ,
      hresultθ, hboundedθ, houtθ⟩ :=
      (readSafeWireIndex_total B n cap
        rest hB hnB hcapPos
        hwidth hrestB) κ
        ⟨hnκ,
         by simpa [κ, Env.setVar]
           using hinυ,
         hremainingκ, hcapκ,
         hvalidκ,
         hrSaveU.inpBounded hboundedυ⟩
    rcases hresultθ with hbadSecond | hgoodSecond
    · have hinner :
          (Cond.eq (.var "input.valid")
            (.lit 1)).evalB B θ =
              some false := by
        simpa [hbadSecond] using
          (evalB_condEq
            (evalB_var (B := B) (σ := θ)
              (x := "input.valid")
              (by simpa only [hbadSecond]
                using (show 0 < B by omega)))
            (evalB_lit
              (by omega : 1 < B)))
      have hrInner : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.assign "gate.v"
              (.var "graph.header.decoded"))
            .skip) θ θ 40 :=
        (Run.ite_false hinner
          (Run.skip (B := B) (σ := θ))).mono
            (by norm_num [Cond.size, Expr.size])
      have hrOuter : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.seq
              (.assign "gate.u"
                (.var "graph.header.decoded"))
              (.seq readSafeWireIndex
                (.ite (.eq (.var "input.valid")
                    (.lit 1))
                  (.assign "gate.v"
                    (.var "graph.header.decoded"))
                  .skip)))
            .skip) υ θ
          (400 * (rest.length + 1) + 600) :=
        (Run.ite_true (d := (.skip : Com))
          houter
          (hrSaveU.seq
            (hrSecond.seq hrInner))).mono
              (by norm_num [Cond.size, Expr.size] <;> omega)
      refine ⟨θ, ?_, hnθ, hcapθ,
        hremainingθ,
        Or.inl hbadSecond,
        hboundedθ, ?_⟩
      · simpa [readSafeTwoWireFields]
          using
            (hrFirst.seq hrOuter).mono
              (by omega)
      · rw [houtθ,
          hrSaveU.out_eq (by decide),
          houtυ]
    · rcases hgoodSecond with
        ⟨v, tail, hparseV,
          hvalidθ, hdecodedV, hinθ⟩
      have hinner :
          (Cond.eq (.var "input.valid")
            (.lit 1)).evalB B θ =
              some true := by
        simpa [hvalidθ] using
          (evalB_condEq
            (evalB_var (B := B) (σ := θ)
              (x := "input.valid")
              (by simpa only [hvalidθ]
                using (show 1 < B by omega)))
            (evalB_lit
              (by omega : 1 < B)))
      let τ := θ.setVar "gate.v" v.val
      have hrSaveV : Run B
          (.assign "gate.v"
            (.var "graph.header.decoded"))
          θ τ 2 := by
        simpa [τ, Expr.size, hdecodedV] using
          (Run.assign (x := "gate.v")
            (evalB_var (B := B) (σ := θ)
              (x := "graph.header.decoded")
              (by simpa only [hdecodedV]
                using (show v.val < B by omega))))
      have hrInner : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.assign "gate.v"
              (.var "graph.header.decoded"))
            .skip) θ τ 40 :=
        (Run.ite_true (d := (.skip : Com))
          hinner hrSaveV).mono
            (by norm_num [Cond.size, Expr.size])
      have hrOuter : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.seq
              (.assign "gate.u"
                (.var "graph.header.decoded"))
              (.seq readSafeWireIndex
                (.ite (.eq (.var "input.valid")
                    (.lit 1))
                  (.assign "gate.v"
                    (.var "graph.header.decoded"))
                  .skip)))
            .skip) υ τ
          (400 * (rest.length + 1) + 600) :=
        (Run.ite_true (d := (.skip : Com))
          houter
          (hrSaveU.seq
            (hrSecond.seq hrInner))).mono
              (by norm_num [Cond.size, Expr.size] <;> omega)
      have huθ : θ.vars "gate.u" =
          u.val := by
        rw [hrSecond.frame_var "gate.u"
          (by decide)]
        simp [κ, Env.setVar]
      have hpure :
          decodePureTwoWirePrefix n bits =
            some ((u, v), tail) := by
        simp [decodePureTwoWirePrefix,
          hparseU, hparseV]
      refine ⟨τ, ?_, ?_, ?_,
        ?_, Or.inr ⟨u, v, tail,
          hpure, ?_, ?_, ?_, ?_⟩,
        hrSaveV.inpBounded hboundedθ,
        ?_⟩
      · simpa [readSafeTwoWireFields]
          using
            (hrFirst.seq hrOuter).mono
              (by omega)
      · simpa [τ, Env.setVar] using hnθ
      · simpa [τ, Env.setVar] using hcapθ
      · simpa [τ, Env.setVar] using
          hremainingθ
      · simpa [τ, Env.setVar] using
          hvalidθ
      · simpa [τ, Env.setVar] using huθ
      · simp [τ, Env.setVar]
      · simpa [τ, Env.setVar] using hinθ
      · rw [hrSaveV.out_eq (by decide),
          houtθ, hrSaveU.out_eq
            (by decide), houtυ]

end CircuitSafeTwoWireTotalRAM
end FairDivision.FE.Hardness
