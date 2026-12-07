import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeUnaryRAM
import ArithmeticPrograms.Rational.RationalDimensionStream
import Mathlib.Tactic

/-!
# Semantic split of a self-delimiting unary prefix

The public parser either finds a unique zero terminator or the entire
Boolean tape is a run of ones. This logical split is the bridge from
the safe physical unary reader to malformed-input rejection. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeUnarySemantic

/-- Every successful unary parse has the exact one-run/zero-terminator
shape consumed by the physical safe reader. -/
theorem parseUnarySize_success_shape
    (bits : List Bool) (k : ℕ)
    (tail : List Bool)
    (hparse :
      FairDivision.FE.parseUnarySize bits =
        some (k, tail)) :
    bits =
      List.replicate k true ++ false :: tail := by
  induction bits generalizing k tail with
  | nil =>
      simp [FairDivision.FE.parseUnarySize] at hparse
  | cons b rest ih =>
      cases b with
      | false =>
          simp [FairDivision.FE.parseUnarySize]
            at hparse
          obtain ⟨rfl, rfl⟩ := hparse
          rfl
      | true =>
          simp only [FairDivision.FE.parseUnarySize]
            at hparse
          cases hrest :
              FairDivision.FE.parseUnarySize rest with
          | none =>
              simp [hrest] at hparse
          | some kt =>
              rcases kt with ⟨j, suffix⟩
              simp [hrest] at hparse
              obtain ⟨rfl, rfl⟩ := hparse
              have hshape := ih j suffix hrest
              simp [hshape, List.replicate_succ]

/-- The zero terminator is unique: its count and suffix are determined
by the input word. -/
theorem unary_shape_injective
    (k l : ℕ) (tail rest : List Bool)
    (h :
      List.replicate k true ++ false :: tail =
        List.replicate l true ++ false :: rest) :
    k = l ∧ tail = rest := by
  have hp :=
    FairDivision.FE.parseUnarySize_replicate k tail
  have hq :=
    FairDivision.FE.parseUnarySize_replicate l rest
  rw [h] at hp
  rw [hq] at hp
  cases hp
  exact ⟨rfl, rfl⟩

/-- A failed unary parse has no terminator. -/
theorem parseUnarySize_failure_all_true
    (bits : List Bool)
    (hparse :
      FairDivision.FE.parseUnarySize bits = none) :
    bits = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
      cases b with
      | false =>
          simp [FairDivision.FE.parseUnarySize]
            at hparse
      | true =>
          have hrest :
              FairDivision.FE.parseUnarySize rest =
                none := by
            cases h : FairDivision.FE.parseUnarySize rest with
            | none => rfl
            | some pair =>
                rcases pair with ⟨k, tail⟩
                simp [FairDivision.FE.parseUnarySize, h] at hparse
          have htail := ih hrest
          simpa only [List.length_cons, List.replicate_succ] using
            congrArg (List.cons true) htail


open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeUnaryRAM LiteralBitEmitterRAM

/-- A unary tape with no zero terminator is exhausted by the safe
reader. The physical validity bit is then zero. -/
theorem safeUnaryLoop_all_true
    (B i k : ℕ) (σ : Env)
    (hB : 1 < B)
    (hcount : i + k + 1 < B)
    (hlength : k < B)
    (hi : σ.vars "graph.header.len" = i)
    (hmore : σ.vars "graph.header.more" = 1)
    (hin : σ.inp = List.replicate k 1)
    (hremaining :
      σ.vars "input.remaining" = k)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B
      (.while (.eq (.var "graph.header.more") (.lit 1))
        safeUnaryBody) σ τ
        (100 * (k + 1) + 10) ∧
      τ.vars "graph.header.len" = i + k ∧
      τ.vars "graph.header.more" = 0 ∧
      τ.inp = [] ∧
      τ.vars "input.remaining" = 0 ∧
      τ.vars "input.valid" = 0 ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  induction k generalizing i σ with
  | zero =>
      have hempty : σ.inp = [] := by
        simpa using hin
      obtain ⟨υ, hrBody, hlenυ, hmoreυ,
        hinυ, hremainingυ, hvalidυ,
        hboundedυ, houtυ⟩ :=
        safeUnaryBody_empty B i σ hB hi
          hempty hremaining hvalid hbounded
      have htrue :
          (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B σ =
            some true := by
        simpa [hmore] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.more")
              (by simpa only [hmore] using hB))
            (evalB_lit hB))
      have hfalse :
          (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B υ =
            some false := by
        simpa [hmoreυ] using
          (evalB_condEq
            (evalB_var (B := B) (σ := υ)
              (x := "graph.header.more")
              (by simpa only [hmoreυ] using
                (show 0 < B by omega)))
            (evalB_lit hB))
      have hrStop : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            safeUnaryBody) υ υ 4 := by
        simpa [Cond.size, Expr.size] using
          (Run.while_false (c := safeUnaryBody)
            hfalse)
      obtain ⟨kb, _, hbsBody⟩ := hrBody
      obtain ⟨ks, _, hbsStop⟩ := hrStop
      have hrWhole : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            safeUnaryBody) σ υ
          (100 * (0 + 1) + 10) :=
        ⟨4 + kb + ks, by omega,
          .while_true htrue hbsBody hbsStop⟩
      exact ⟨υ, hrWhole,
        by simpa using hlenυ, hmoreυ,
        hinυ, hremainingυ, hvalidυ,
        hboundedυ, houtυ⟩
  | succ k ih =>
      have hinput :
          σ.inp = 1 :: List.replicate k 1 := by
        simpa [List.replicate_succ] using hin
      have hphysical :
          (1 :: List.replicate k 1).length < B := by
        simp only [List.length_cons,
          List.length_replicate]
        omega
      have hrem :
          σ.vars "input.remaining" =
            (1 :: List.replicate k 1).length := by
        simpa using hremaining
      obtain ⟨υ, hrBody, hlenυ, hmoreυ,
        hinυ, hremainingυ, hvalidυ,
        hboundedυ, houtυ⟩ :=
        safeUnaryBody_one B i
          (List.replicate k 1) σ hB
          (by omega) hphysical hi hinput
          hrem hvalid hbounded
      have htrue :
          (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B σ =
            some true := by
        simpa [hmore] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.more")
              (by simpa only [hmore] using hB))
            (evalB_lit hB))
      obtain ⟨τ, hrRest, hlenτ, hmoreτ,
        hinτ, hremainingτ, hvalidτ,
        hboundedτ, houtτ⟩ :=
        ih (i + 1) υ
          (by omega) (by omega)
          hlenυ hmoreυ
          (by simpa using hinυ)
          (by simpa using hremainingυ)
          hvalidυ hboundedυ
      obtain ⟨kb, _, hbsBody⟩ := hrBody
      obtain ⟨kr, _, hbsRest⟩ := hrRest
      have hrWhole : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            safeUnaryBody) σ τ
          (100 * (k + 2) + 10) :=
        ⟨4 + kb + kr, by omega,
          .while_true htrue hbsBody hbsRest⟩
      refine ⟨τ, hrWhole, ?_, hmoreτ,
        hinτ, hremainingτ, hvalidτ,
        hboundedτ, ?_⟩
      · omega
      · exact houtτ.trans houtυ


/-- The full fixed unary command rejects an unterminated one-run by
exhausting the physical input and setting the validity register to zero. -/
theorem readSafeUnaryHeader_all_true
    (B k : ℕ)
    (hB : 1 < B)
    (hlength : k + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp = List.replicate k 1 ∧
        σ.vars "input.remaining" = k ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeUnaryHeader
      (fun σ τ =>
        τ.vars "graph.header.len" = k ∧
        τ.vars "graph.header.more" = 0 ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (k + 1) + 14) := by
  intro σ ⟨hin, hremaining, hvalid, hbounded⟩
  let υ := σ.setVar "graph.header.len" 0
  have hrZero : Run B
      (.assign "graph.header.len" (.lit 0))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit
        (by omega : 0 < B)))
  let θ := υ.setVar "graph.header.more" 1
  have hrOne : Run B
      (.assign "graph.header.more" (.lit 1))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      (Run.assign (evalB_lit hB))
  have hlenθ : θ.vars "graph.header.len" = 0 := by
    simp [θ, υ, Env.setVar]
  have hmoreθ : θ.vars "graph.header.more" = 1 := by
    simp [θ, Env.setVar]
  have hinθ : θ.inp = List.replicate k 1 := by
    simpa [θ, υ, Env.setVar] using hin
  have hremainingθ :
      θ.vars "input.remaining" = k := by
    simpa [θ, υ, Env.setVar] using hremaining
  have hvalidθ : θ.vars "input.valid" = 1 := by
    simpa [θ, υ, Env.setVar] using hvalid
  have hboundedθ : θ.InpBounded B :=
    (hrZero.seq hrOne).inpBounded hbounded
  obtain ⟨τ, hrLoop, hlenτ, hmoreτ,
    hinτ, hremainingτ, hvalidτ,
    hboundedτ, houtτ⟩ :=
    safeUnaryLoop_all_true B 0 k θ hB
      (by omega) (by omega) hlenθ hmoreθ
      hinθ hremainingθ hvalidθ hboundedθ
  refine ⟨τ, ?_, ?_, hmoreτ, hinτ,
    hremainingτ, hvalidτ, hboundedτ, ?_⟩
  · exact (hrZero.seq (hrOne.seq hrLoop)).mono (by omega)
  · simpa using hlenτ
  · rw [houtτ, hrOne.out_eq (by decide),
      hrZero.out_eq (by decide)]

/-- A failed Boolean unary parse is rejected by the actual physical
reader. This is the malformed first-header branch of the total source
transform. -/
theorem readSafeUnaryHeader_failed_parse
    (B : ℕ) (bits : List Bool)
    (hB : 1 < B)
    (hlength : bits.length + 1 < B)
    (hparse :
      FairDivision.FE.parseUnarySize bits = none) :
    Spec B
      (fun σ =>
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = bits.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeUnaryHeader
      (fun σ τ =>
        τ.vars "graph.header.len" = bits.length ∧
        τ.vars "graph.header.more" = 0 ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (bits.length + 1) + 14) := by
  have hshape :=
    parseUnarySize_failure_all_true bits hparse
  have hwords :
      bitWords bits = List.replicate bits.length 1 := by
    rw [hshape]
    simp [bitWords, bitWord]
  intro σ ⟨hin, hremaining, hvalid, hbounded⟩
  exact (readSafeUnaryHeader_all_true B bits.length
    hB hlength) σ
      ⟨by simpa [hwords] using hin,
       hremaining, hvalid, hbounded⟩

end CircuitSafeUnarySemantic
end FairDivision.FE.Hardness
