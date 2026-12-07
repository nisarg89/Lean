import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketUnaryGraphHeaderRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Safe fixed unary reader for public circuit dimensions

The ordinary physical input length is already loaded in
`input.remaining`. Each read is guarded, so an exhausted unary prefix
terminates the program instead of attempting an IMP+ read from an empty
tape. This file proves exact behavior on canonical unary fields; the
arbitrary-word validity theorem is staged separately.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeUnaryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput

/-- Consume one safe unary symbol. Only a one-bit increments the count;
a zero, an invalid numeric word, or exhaustion ends the loop. -/
def safeUnaryBody : Com :=
  .seq (safeRead "graph.header.more")
    (.ite (.eq (.var "graph.header.more") (.lit 1))
      (.assign "graph.header.len"
        (.add (.var "graph.header.len") (.lit 1)))
      .skip)

def readSafeUnaryHeader : Com :=
  .seq (.assign "graph.header.len" (.lit 0))
    (.seq (.assign "graph.header.more" (.lit 1))
      (.while (.eq (.var "graph.header.more") (.lit 1))
        safeUnaryBody))

theorem safeUnaryBody_one
    (B i : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 1 < B)
    (hcount : i + 1 < B)
    (hlength : (1 :: tail).length < B)
    (hi : σ.vars "graph.header.len" = i)
    (hin : σ.inp = 1 :: tail)
    (hremaining :
      σ.vars "input.remaining" = (1 :: tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B safeUnaryBody σ τ 20 ∧
      τ.vars "graph.header.len" = i + 1 ∧
      τ.vars "graph.header.more" = 1 ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  obtain ⟨υ, hrRead, hmoreυ, hinυ,
    hremainingυ, hvalidυ⟩ :=
    (safeRead_spec B "graph.header.more"
      (1 :: tail) 1 hB hlength (by decide)
      (by decide) (by decide))
      σ ⟨hin, hremaining, hvalid, hbounded⟩
  have hiυ : υ.vars "graph.header.len" = i := by
    rw [hrRead.frame_var "graph.header.len" (by decide)]
    exact hi
  have hcond :
      (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B υ =
        some true := by
    simpa [hmoreυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "graph.header.more")
          (by simpa [hmoreυ] using hB))
        (evalB_lit hB))
  have heval :
      (Expr.add (.var "graph.header.len") (.lit 1)).evalB B υ =
        some (i + 1) := by
    have hindexEval : (Expr.var "graph.header.len").evalB B υ = some i := by
      simpa only [hiυ] using
        (evalB_var (B := B) (σ := υ) (x := "graph.header.len")
          (by simpa only [hiυ] using (show i < B by omega)))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hindexEval (evalB_lit hB)
        (by simpa only [Bop.apply_add] using hcount))
  let τ := υ.setVar "graph.header.len" (i + 1)
  have hrAdd : Run B
      (.assign "graph.header.len"
        (.add (.var "graph.header.len") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using Run.assign heval
  have hr : Run B safeUnaryBody σ τ 20 := by
    simpa [safeUnaryBody] using
      (hrRead.seq
        (Run.ite_true (d := (.skip : Com)) hcond hrAdd)).mono
          (by simp only [Cond.size, Expr.size]; omega)
  refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hmoreυ
  · simpa [τ, Env.setVar] using hinυ
  · simpa [τ, Env.setVar] using hremainingυ
  · simpa [τ, Env.setVar] using hvalidυ
  · exact hr.inpBounded hbounded
  · rw [hrAdd.out_eq (by decide),
      hrRead.out_eq (by decide)]

theorem safeUnaryBody_zero
    (B i : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 1 < B)
    (hlength : (0 :: tail).length < B)
    (hi : σ.vars "graph.header.len" = i)
    (hin : σ.inp = 0 :: tail)
    (hremaining :
      σ.vars "input.remaining" = (0 :: tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B safeUnaryBody σ τ 20 ∧
      τ.vars "graph.header.len" = i ∧
      τ.vars "graph.header.more" = 0 ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  obtain ⟨τ, hrRead, hmoreτ, hinτ,
    hremainingτ, hvalidτ⟩ :=
    (safeRead_spec B "graph.header.more"
      (0 :: tail) 1 hB hlength (by decide)
      (by decide) (by decide))
      σ ⟨hin, hremaining, hvalid, hbounded⟩
  have hiτ : τ.vars "graph.header.len" = i := by
    rw [hrRead.frame_var "graph.header.len" (by decide)]
    exact hi
  have hcond :
      (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B τ =
        some false := by
    simpa [hmoreτ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := τ)
          (x := "graph.header.more")
          (by simpa [hmoreτ] using
            (show 0 < B by omega)))
        (evalB_lit hB))
  have hr : Run B safeUnaryBody σ τ 20 := by
    simpa [safeUnaryBody] using
      (hrRead.seq
        (Run.ite_false
          (c := (.assign "graph.header.len"
            (.add (.var "graph.header.len") (.lit 1))))
          hcond (Run.skip (B := B) (σ := τ)))).mono
            (by simp only [Cond.size, Expr.size]; omega)
  refine ⟨τ, hr, hiτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hmoreτ
  · simpa using hinτ
  · simpa using hremainingτ
  · simpa using hvalidτ
  · exact hr.inpBounded hbounded
  · exact hrRead.out_eq (by decide)

/-- Reading `k` one-bits and their zero terminator is bounded by
a fixed number of instructions per physical input word. -/
theorem safeUnaryLoop_canonical
    (B i k : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 1 < B)
    (hcount : i + k + 1 < B)
    (hlength :
      (List.replicate k 1 ++ 0 :: tail).length < B)
    (hi : σ.vars "graph.header.len" = i)
    (hmore : σ.vars "graph.header.more" = 1)
    (hin :
      σ.inp = List.replicate k 1 ++ 0 :: tail)
    (hremaining :
      σ.vars "input.remaining" =
        (List.replicate k 1 ++ 0 :: tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B
      (.while (.eq (.var "graph.header.more") (.lit 1))
        safeUnaryBody) σ τ (100 * (k + 1) + 10) ∧
      τ.vars "graph.header.len" = i + k ∧
      τ.vars "graph.header.more" = 0 ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  induction k generalizing i σ with
  | zero =>
      have hinput : σ.inp = 0 :: tail := by simpa using hin
      have hlen : (0 :: tail).length < B := by
        simpa using hlength
      have hrem :
          σ.vars "input.remaining" =
            (0 :: tail).length := by
        simpa using hremaining
      obtain ⟨υ, hrBody, hlenυ, hmoreυ,
        hinυ, hremυ, hvalidυ, hboundedυ,
        houtυ⟩ :=
        safeUnaryBody_zero B i tail σ hB hlen
          hi hinput hrem hvalid hbounded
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
              (by simpa [hmoreυ] using
                (show 0 < B by omega)))
            (evalB_lit hB))
      have hrStop : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            safeUnaryBody) υ υ 4 := by
        simpa [Cond.size, Expr.size] using
          (Run.while_false (c := safeUnaryBody) hfalse)
      obtain ⟨kb, hkb, hbsBody⟩ := hrBody
      obtain ⟨ks, hks, hbsStop⟩ := hrStop
      have hrWhole : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            safeUnaryBody) σ υ (100 * (0 + 1) + 10) :=
        ⟨4 + kb + ks, by omega,
          .while_true htrue hbsBody hbsStop⟩
      exact ⟨υ, hrWhole, by simpa using hlenυ,
        hmoreυ, hinυ, hremυ, hvalidυ,
        hboundedυ, houtυ⟩
  | succ k ih =>
      have hinput :
          σ.inp = 1 :: (List.replicate k 1 ++ 0 :: tail) := by
        simpa [List.replicate_succ] using hin
      have hlen :
          (1 :: (List.replicate k 1 ++ 0 :: tail)).length < B := by
        simpa [List.replicate_succ] using hlength
      have hrem :
          σ.vars "input.remaining" =
            (1 :: (List.replicate k 1 ++ 0 :: tail)).length := by
        simpa [List.replicate_succ] using hremaining
      obtain ⟨υ, hrBody, hlenυ, hmoreυ,
        hinυ, hremυ, hvalidυ, hboundedυ,
        houtυ⟩ :=
        safeUnaryBody_one B i
          (List.replicate k 1 ++ 0 :: tail)
          σ hB (by omega) hlen hi hinput
          hrem hvalid hbounded
      obtain ⟨τ, hrRest, hlenτ, hmoreτ,
        hinτ, hremτ, hvalidτ, hboundedτ,
        houtτ⟩ :=
        ih (i + 1) υ
          (by omega)
          (by
            simp [List.replicate_succ] at hlength ⊢
            omega)
          hlenυ hmoreυ hinυ hremυ hvalidυ
          hboundedυ
      have htrue :
          (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B σ =
            some true := by
        simpa [hmore] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.more")
              (by simpa only [hmore] using hB))
            (evalB_lit hB))
      obtain ⟨kb, hkb, hbsBody⟩ := hrBody
      obtain ⟨kr, hkr, hbsRest⟩ := hrRest
      have hrWhole : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            safeUnaryBody) σ τ (100 * (k + 2) + 10) :=
        ⟨4 + kb + kr, by omega,
          .while_true htrue hbsBody hbsRest⟩
      refine ⟨τ, hrWhole, ?_, hmoreτ,
        hinτ, hremτ, hvalidτ, hboundedτ, ?_⟩
      · omega
      · exact houtτ.trans houtυ


/-- The safe unary reader agrees with the public encoding on every
canonical field and leaves the physical remaining-count coherent. -/
theorem readSafeUnaryHeader_spec
    (B k : ℕ) (tail : List ℕ)
    (hB : 1 < B)
    (hcount : k + 1 < B)
    (hlength :
      (List.replicate k 1 ++ 0 :: tail).length < B) :
    Spec B
      (fun σ =>
        σ.inp = List.replicate k 1 ++ 0 :: tail ∧
        σ.vars "input.remaining" =
          (List.replicate k 1 ++ 0 :: tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeUnaryHeader
      (fun σ τ =>
        τ.vars "graph.header.len" = k ∧
        τ.vars "graph.header.more" = 0 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (k + 1) + 14) := by
  intro σ ⟨hin, hremaining, hvalid, hbounded⟩
  let υ := σ.setVar "graph.header.len" 0
  have hrZero : Run B
      (.assign "graph.header.len" (.lit 0))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  let θ := υ.setVar "graph.header.more" 1
  have hrOne : Run B
      (.assign "graph.header.more" (.lit 1))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      (Run.assign (evalB_lit hB))
  have hloopPre :
      θ.vars "graph.header.len" = 0 ∧
      θ.vars "graph.header.more" = 1 ∧
      θ.inp = List.replicate k 1 ++ 0 :: tail ∧
      θ.vars "input.remaining" =
        (List.replicate k 1 ++ 0 :: tail).length ∧
      θ.vars "input.valid" = 1 ∧
      θ.InpBounded B := by
    refine ⟨by simp [θ, υ, Env.setVar],
      by simp [θ, Env.setVar], ?_, ?_, ?_, ?_⟩
    · simpa [θ, υ, Env.setVar] using hin
    · simpa [θ, υ, Env.setVar] using hremaining
    · simpa [θ, υ, Env.setVar] using hvalid
    · exact (hrZero.seq hrOne).inpBounded hbounded
  obtain ⟨τ, hrLoop, hlenτ, hmoreτ,
    hinτ, hremainingτ, hvalidτ, hboundedτ,
    houtτ⟩ :=
    safeUnaryLoop_canonical B 0 k tail θ
      hB (by omega) hlength
      hloopPre.1 hloopPre.2.1
      hloopPre.2.2.1 hloopPre.2.2.2.1
      hloopPre.2.2.2.2.1
      hloopPre.2.2.2.2.2
  refine ⟨τ, ?_, ?_, hmoreτ, hinτ,
    hremainingτ, hvalidτ, hboundedτ, ?_⟩
  · exact (hrZero.seq (hrOne.seq hrLoop)).mono (by omega)
  · simpa using hlenτ
  · rw [houtτ, hrOne.out_eq (by decide),
      hrZero.out_eq (by decide)]


/-- A non-one numeric word stops the safe unary scan. A zero is the
canonical terminator; every other value is later rejected by checking
the final symbol. -/
theorem safeUnaryBody_nonone
    (B i w : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 1 < B)
    (hw : w ≠ 1)
    (hword : w < B)
    (hlength : (w :: tail).length < B)
    (hi : σ.vars "graph.header.len" = i)
    (hin : σ.inp = w :: tail)
    (hremaining :
      σ.vars "input.remaining" = (w :: tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B safeUnaryBody σ τ 20 ∧
      τ.vars "graph.header.len" = i ∧
      τ.vars "graph.header.more" = w ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  obtain ⟨τ, hrRead, hmoreτ, hinτ,
    hremainingτ, hvalidτ⟩ :=
    (safeRead_spec B "graph.header.more"
      (w :: tail) 1 hB hlength (by decide)
      (by decide) (by decide))
      σ ⟨hin, hremaining, hvalid, hbounded⟩
  have hiτ : τ.vars "graph.header.len" = i := by
    rw [hrRead.frame_var "graph.header.len" (by decide)]
    exact hi
  have hcond :
      (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B τ =
        some false := by
    simpa [hmoreτ, hw] using
      (evalB_condEq
        (evalB_var (B := B) (σ := τ)
          (x := "graph.header.more")
          (by simpa [hmoreτ] using hword))
        (evalB_lit hB))
  have hr : Run B safeUnaryBody σ τ 20 := by
    simpa [safeUnaryBody] using
      (hrRead.seq
        (Run.ite_false
          (c := (.assign "graph.header.len"
            (.add (.var "graph.header.len") (.lit 1))))
          hcond (Run.skip (B := B) (σ := τ)))).mono
            (by simp only [Cond.size, Expr.size]; omega)
  refine ⟨τ, hr, hiτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hmoreτ
  · simpa using hinτ
  · simpa using hremainingτ
  · simpa using hvalidτ
  · exact hr.inpBounded hbounded
  · exact hrRead.out_eq (by decide)

/-- Exhaustion also stops the unary scan and records a failed read. -/
theorem safeUnaryBody_empty
    (B i : ℕ) (σ : Env)
    (hB : 1 < B)
    (hi : σ.vars "graph.header.len" = i)
    (hin : σ.inp = [])
    (hremaining : σ.vars "input.remaining" = 0)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B safeUnaryBody σ τ 20 ∧
      τ.vars "graph.header.len" = i ∧
      τ.vars "graph.header.more" = 0 ∧
      τ.inp = [] ∧
      τ.vars "input.remaining" = 0 ∧
      τ.vars "input.valid" = 0 ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  obtain ⟨τ, hrRead, hmoreτ, hinτ,
    hremainingτ, hvalidτ⟩ :=
    (safeRead_spec B "graph.header.more"
      [] 1 hB (by simpa using (show 0 < B by omega)) (by decide)
      (by decide) (by decide))
      σ ⟨hin, by simpa using hremaining,
        hvalid, hbounded⟩
  have hiτ : τ.vars "graph.header.len" = i := by
    rw [hrRead.frame_var "graph.header.len" (by decide)]
    exact hi
  have hcond :
      (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B τ =
        some false := by
    simpa [hmoreτ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := τ)
          (x := "graph.header.more")
          (by simpa [hmoreτ] using
            (show 0 < B by omega)))
        (evalB_lit hB))
  have hr : Run B safeUnaryBody σ τ 20 := by
    simpa [safeUnaryBody] using
      (hrRead.seq
        (Run.ite_false
          (c := (.assign "graph.header.len"
            (.add (.var "graph.header.len") (.lit 1))))
          hcond (Run.skip (B := B) (σ := τ)))).mono
            (by simp only [Cond.size, Expr.size]; omega)
  refine ⟨τ, hr, hiτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hmoreτ
  · simpa using hinτ
  · simpa using hremainingτ
  · simpa using hvalidτ
  · exact hr.inpBounded hbounded
  · exact hrRead.out_eq (by decide)


/-- The safe unary loop terminates within a linear allowance on every
bounded physical word list. It consumes at most one extra attempted
read after the final one-bit. -/
theorem safeUnaryLoop_total
    (B : ℕ) (xs : List ℕ) (i : ℕ) (σ : Env)
    (hB : 1 < B)
    (hsize : i + xs.length + 1 < B)
    (hinput : xs.length < B)
    (hi : σ.vars "graph.header.len" = i)
    (hmore : σ.vars "graph.header.more" = 1)
    (hin : σ.inp = xs)
    (hremaining :
      σ.vars "input.remaining" = xs.length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B
      (.while (.eq (.var "graph.header.more") (.lit 1))
        safeUnaryBody) σ τ
        (100 * (xs.length + 1) + 10) ∧
      τ.vars "graph.header.len" ≤ i + xs.length ∧
      τ.vars "graph.header.more" ≠ 1 ∧
      τ.inp.length ≤ xs.length ∧
      τ.vars "input.remaining" = τ.inp.length ∧
      τ.vars "input.valid" ≤ 1 ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  induction xs generalizing i σ with
  | nil =>
      obtain ⟨υ, hrBody, hlenυ, hmoreυ,
        hinυ, hremainingυ, hvalidυ,
        hboundedυ, houtυ⟩ :=
        safeUnaryBody_empty B i σ hB hi hin
          (by simpa using hremaining)
          hvalid hbounded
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
              (by simpa [hmoreυ] using
                (show 0 < B by omega)))
            (evalB_lit hB))
      have hrStop : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            safeUnaryBody) υ υ 4 := by
        simpa [Cond.size, Expr.size] using
          (Run.while_false (c := safeUnaryBody) hfalse)
      obtain ⟨kb, hkb, hbsBody⟩ := hrBody
      obtain ⟨ks, hks, hbsStop⟩ := hrStop
      have hrWhole : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            safeUnaryBody) σ υ
          (100 * (([] : List ℕ).length + 1) + 10) :=
        ⟨4 + kb + ks, by omega,
          .while_true htrue hbsBody hbsStop⟩
      refine ⟨υ, hrWhole, ?_, ?_, ?_, ?_,
        ?_, hboundedυ, houtυ⟩
      · simpa [hlenυ]
      · simpa [hmoreυ]
      · simpa [hinυ]
      · simpa [hinυ] using hremainingυ
      · omega
  | cons w tail ih =>
      have htrue :
          (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B σ =
            some true := by
        simpa [hmore] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.more")
              (by simpa only [hmore] using hB))
            (evalB_lit hB))
      by_cases hw : w = 1
      · subst w
        obtain ⟨υ, hrBody, hlenυ, hmoreυ,
          hinυ, hremainingυ, hvalidυ,
          hboundedυ, houtυ⟩ :=
          safeUnaryBody_one B i tail σ hB
            (by omega) (by simpa using hinput)
            hi hin (by simpa using hremaining)
            hvalid hbounded
        obtain ⟨τ, hrRest, hlenτ, hmoreτ,
          hinτ, hremainingτ, hvalidτ,
          hboundedτ, houtτ⟩ :=
          ih (i + 1) υ
            (by simp only [List.length_cons] at hsize ⊢
                omega)
            (by simp only [List.length_cons] at hinput ⊢
                omega)
            hlenυ hmoreυ hinυ hremainingυ
            hvalidυ hboundedυ
        obtain ⟨kb, hkb, hbsBody⟩ := hrBody
        obtain ⟨kr, hkr, hbsRest⟩ := hrRest
        have hrWhole : Run B
            (.while (.eq (.var "graph.header.more") (.lit 1))
              safeUnaryBody) σ τ
            (100 * ((1 :: tail).length + 1) + 10) :=
          ⟨4 + kb + kr, by
              simp only [List.length_cons] at *
              omega,
            .while_true htrue hbsBody hbsRest⟩
        refine ⟨τ, hrWhole, ?_, hmoreτ,
          ?_, hremainingτ, hvalidτ,
          hboundedτ, ?_⟩
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons]
          omega
        · exact houtτ.trans houtυ
      · have hword : w < B := by
          apply hbounded w
          rw [hin]
          simp
        obtain ⟨υ, hrBody, hlenυ, hmoreυ,
          hinυ, hremainingυ, hvalidυ,
          hboundedυ, houtυ⟩ :=
          safeUnaryBody_nonone B i w tail σ
            hB hw hword hinput hi hin
            hremaining hvalid hbounded
        have hfalse :
            (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B υ =
              some false := by
          simpa [hmoreυ, hw] using
            (evalB_condEq
              (evalB_var (B := B) (σ := υ)
                (x := "graph.header.more")
                (by simpa [hmoreυ] using hword))
              (evalB_lit hB))
        have hrStop : Run B
            (.while (.eq (.var "graph.header.more") (.lit 1))
              safeUnaryBody) υ υ 4 := by
          simpa [Cond.size, Expr.size] using
            (Run.while_false (c := safeUnaryBody) hfalse)
        obtain ⟨kb, hkb, hbsBody⟩ := hrBody
        obtain ⟨ks, hks, hbsStop⟩ := hrStop
        have hrWhole : Run B
            (.while (.eq (.var "graph.header.more") (.lit 1))
              safeUnaryBody) σ υ
            (100 * ((w :: tail).length + 1) + 10) :=
          ⟨4 + kb + ks, by
              simp only [List.length_cons]
              omega,
            .while_true htrue hbsBody hbsStop⟩
        refine ⟨υ, hrWhole, ?_, ?_, ?_, ?_,
          ?_, hboundedυ, houtυ⟩
        · simpa only [List.length_cons, hlenυ]
            using (show i ≤ i + (tail.length + 1) by omega)
        · simpa [hmoreυ, hw]
        · simpa [hinυ]
        · simpa [hinυ] using hremainingυ
        · omega


/-- The complete safe unary command terminates on every bounded
physical suffix. The command itself is independent of the suffix. -/
theorem readSafeUnaryHeader_total
    (B : ℕ) (xs : List ℕ)
    (hB : 1 < B)
    (hlength : xs.length + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp = xs ∧
        σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeUnaryHeader
      (fun σ τ =>
        τ.vars "graph.header.len" ≤ xs.length ∧
        τ.vars "graph.header.more" ≠ 1 ∧
        τ.inp.length ≤ xs.length ∧
        τ.vars "input.remaining" = τ.inp.length ∧
        τ.vars "input.valid" ≤ 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (xs.length + 1) + 14) := by
  intro σ ⟨hin, hremaining, hvalid, hbounded⟩
  let υ := σ.setVar "graph.header.len" 0
  have hrZero : Run B
      (.assign "graph.header.len" (.lit 0))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  let θ := υ.setVar "graph.header.more" 1
  have hrOne : Run B
      (.assign "graph.header.more" (.lit 1))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      (Run.assign (evalB_lit hB))
  have hpre :
      θ.vars "graph.header.len" = 0 ∧
      θ.vars "graph.header.more" = 1 ∧
      θ.inp = xs ∧
      θ.vars "input.remaining" = xs.length ∧
      θ.vars "input.valid" = 1 ∧
      θ.InpBounded B := by
    refine ⟨by simp [θ, υ, Env.setVar],
      by simp [θ, Env.setVar], ?_, ?_, ?_, ?_⟩
    · simpa [θ, υ, Env.setVar] using hin
    · simpa [θ, υ, Env.setVar] using hremaining
    · simpa [θ, υ, Env.setVar] using hvalid
    · exact (hrZero.seq hrOne).inpBounded hbounded
  obtain ⟨τ, hrLoop, hlenτ, hmoreτ,
    hinτ, hremainingτ, hvalidτ,
    hboundedτ, houtτ⟩ :=
    safeUnaryLoop_total B xs 0 θ
      hB (by simpa using hlength) (by omega)
      hpre.1 hpre.2.1
      hpre.2.2.1 hpre.2.2.2.1
      hpre.2.2.2.2.1
      hpre.2.2.2.2.2
  refine ⟨τ, ?_, ?_, hmoreτ, hinτ,
    hremainingτ, hvalidτ, hboundedτ, ?_⟩
  · exact (hrZero.seq (hrOne.seq hrLoop)).mono (by omega)
  · simpa using hlenτ
  · rw [houtτ, hrOne.out_eq (by decide),
      hrZero.out_eq (by decide)]

end CircuitSafeUnaryRAM
end FairDivision.FE.Hardness
