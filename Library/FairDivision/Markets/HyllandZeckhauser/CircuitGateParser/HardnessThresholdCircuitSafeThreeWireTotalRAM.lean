import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeTwoWireTotalRAM
import Mathlib.Tactic

/-!
# Total guarded three-wire record fields

The third bounded field is read only after both earlier fields
succeeded. A failed field propagates `input.valid = 0`. On success,
the physical registers and suffix agree with the public three-wire
codec. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeThreeWireTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateRecordProgram
open CircuitSafeWireIndexRAM
open CircuitSafeTwoWireTotalRAM
open LiteralBitEmitterRAM

/-- Semantic counterpart of the three bounded wire fields. -/
def decodePureThreeWirePrefix
    (n : ℕ) (bits : List Bool) :
    Option ((Fin n × Fin n × Fin n) ×
      List Bool) := do
  let ((u, v), rest) ←
    decodePureTwoWirePrefix n bits
  let (w, tail) ←
    decodePureWireIndexPrefix n rest
  pure ((u, v, w), tail)

/-- The fixed command is total on every Boolean suffix and agrees
with the public three-wire decoder whenever it reports success. -/
theorem readSafeThreeWireFields_total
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
      readSafeThreeWireFields
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ u v w tail,
            decodePureThreeWirePrefix n bits =
              some ((u, v, w), tail) ∧
            τ.vars "input.valid" = 1 ∧
            τ.vars "gate.u" = u.val ∧
            τ.vars "gate.v" = v.val ∧
            τ.vars "gate.w" = w.val ∧
            τ.inp = bitWords tail) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (2000 * (bits.length + 1) + 2000) := by
  intro σ ⟨hn, hin, hremaining,
    hcap, hvalid, hbounded⟩
  obtain ⟨υ, hrTwo, hnυ,
    hcapυ, hremainingυ,
    hresultυ, hboundedυ, houtυ⟩ :=
    (readSafeTwoWireFields_total B n cap
      bits hB hnB hcapPos
      hwidth hinputB) σ
      ⟨hn, hin, hremaining,
       hcap, hvalid, hbounded⟩
  rcases hresultυ with hbadTwo | hgoodTwo
  · have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some false := by
      simpa [hbadTwo] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hbadTwo]
              using (show 0 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    have hrSkip : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.seq readSafeWireIndex
            (.ite (.eq (.var "input.valid")
                (.lit 1))
              (.assign "gate.w"
                (.var "graph.header.decoded"))
              .skip))
          .skip) υ υ 40 :=
      (Run.ite_false hcond
        (Run.skip (B := B) (σ := υ))).mono
          (by norm_num [Cond.size, Expr.size])
    refine ⟨υ, ?_, hnυ, hcapυ,
      hremainingυ, Or.inl hbadTwo,
      hboundedυ, houtυ⟩
    simpa [readSafeThreeWireFields]
      using
        (hrTwo.seq hrSkip).mono
          (by omega)
  · rcases hgoodTwo with
      ⟨u, v, rest, hparseUV,
        hvalidυ, huυ, hvυ, hinυ⟩
    have hrestLt :
        rest.length < bits.length :=
      decodePureTwoWirePrefix_suffix_lt
        n bits u v rest hparseUV
    have hrestB :
        rest.length + 1 < B := by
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
    have hremainingRest :
        υ.vars "input.remaining" =
          rest.length := by
      simpa [hinυ, bitWords] using
        hremainingυ
    obtain ⟨θ, hrThird, hnθ,
      hcapθ, hremainingθ,
      hresultθ, hboundedθ, houtθ⟩ :=
      (readSafeWireIndex_total B n cap
        rest hB hnB hcapPos
        hwidth hrestB) υ
        ⟨hnυ, hinυ,
         hremainingRest, hcapυ,
         hvalidυ, hboundedυ⟩
    rcases hresultθ with hbadThird | hgoodThird
    · have hinner :
          (Cond.eq (.var "input.valid")
            (.lit 1)).evalB B θ =
              some false := by
        simpa [hbadThird] using
          (evalB_condEq
            (evalB_var (B := B) (σ := θ)
              (x := "input.valid")
              (by simpa only [hbadThird]
                using (show 0 < B by omega)))
            (evalB_lit
              (by omega : 1 < B)))
      have hrInner : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.assign "gate.w"
              (.var "graph.header.decoded"))
            .skip) θ θ 40 :=
        (Run.ite_false hinner
          (Run.skip (B := B) (σ := θ))).mono
            (by norm_num [Cond.size, Expr.size])
      have hrOuter : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.seq readSafeWireIndex
              (.ite (.eq (.var "input.valid")
                  (.lit 1))
                (.assign "gate.w"
                  (.var "graph.header.decoded"))
                .skip))
            .skip) υ θ
          (400 * (rest.length + 1) + 600) :=
        (Run.ite_true (d := (.skip : Com))
          houter (hrThird.seq hrInner)).mono
            (by norm_num [Cond.size, Expr.size] <;> omega)
      refine ⟨θ, ?_, hnθ, hcapθ,
        hremainingθ, Or.inl hbadThird,
        hboundedθ, ?_⟩
      · simpa [readSafeThreeWireFields]
          using
            (hrTwo.seq hrOuter).mono
              (by omega)
      · rw [houtθ, houtυ]
    · rcases hgoodThird with
        ⟨w, tail, hparseW,
          hvalidθ, hdecodedW, hinθ⟩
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
      let τ := θ.setVar "gate.w" w.val
      have hrSaveW : Run B
          (.assign "gate.w"
            (.var "graph.header.decoded"))
          θ τ 2 := by
        simpa [τ, Expr.size, hdecodedW] using
          (Run.assign (x := "gate.w")
            (evalB_var (B := B) (σ := θ)
              (x := "graph.header.decoded")
              (by simpa only [hdecodedW]
                using (show w.val < B by omega))))
      have hrInner : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.assign "gate.w"
              (.var "graph.header.decoded"))
            .skip) θ τ 40 :=
        (Run.ite_true (d := (.skip : Com))
          hinner hrSaveW).mono
            (by norm_num [Cond.size, Expr.size])
      have hrOuter : Run B
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.seq readSafeWireIndex
              (.ite (.eq (.var "input.valid")
                  (.lit 1))
                (.assign "gate.w"
                  (.var "graph.header.decoded"))
                .skip))
            .skip) υ τ
          (400 * (rest.length + 1) + 600) :=
        (Run.ite_true (d := (.skip : Com))
          houter (hrThird.seq hrInner)).mono
            (by norm_num [Cond.size, Expr.size] <;> omega)
      have huθ : θ.vars "gate.u" = u.val := by
        rw [hrThird.frame_var "gate.u"
          (by decide)]
        exact huυ
      have hvθ : θ.vars "gate.v" = v.val := by
        rw [hrThird.frame_var "gate.v"
          (by decide)]
        exact hvυ
      have hpure :
          decodePureThreeWirePrefix n bits =
            some ((u, v, w), tail) := by
        simp [decodePureThreeWirePrefix,
          hparseUV, hparseW]
      refine ⟨τ, ?_, ?_, ?_,
        ?_, Or.inr ⟨u, v, w,
          tail, hpure, ?_, ?_,
          ?_, ?_, ?_⟩,
        hrSaveW.inpBounded hboundedθ,
        ?_⟩
      · simpa [readSafeThreeWireFields]
          using
            (hrTwo.seq hrOuter).mono
              (by omega)
      · simpa [τ, Env.setVar] using hnθ
      · simpa [τ, Env.setVar] using hcapθ
      · simpa [τ, Env.setVar] using
          hremainingθ
      · simpa [τ, Env.setVar] using
          hvalidθ
      · simpa [τ, Env.setVar] using huθ
      · simpa [τ, Env.setVar] using hvθ
      · simp [τ, Env.setVar]
      · simpa [τ, Env.setVar] using hinθ
      · rw [hrSaveW.out_eq (by decide),
          houtθ, houtυ]

end CircuitSafeThreeWireTotalRAM
end FairDivision.FE.Hardness
