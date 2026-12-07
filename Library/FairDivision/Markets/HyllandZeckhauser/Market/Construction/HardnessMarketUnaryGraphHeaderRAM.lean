import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import Lax808846Proofs.Reasoning
import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Costed unary size prefix of the graph input

A fixed IMP+ loop counts the leading one bits and consumes the zero
terminator. The binary dimension field then remains on the tape.
The direct induction pays nine instructions per prefix bit and once
for the terminator.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphUnaryHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

def unaryHeaderBody : Com :=
  .seq (.read "graph.header.more")
    (.assign "graph.header.len"
      (.add (.var "graph.header.len")
        (.var "graph.header.more")))

def readUnaryHeader : Com :=
  .seq (.assign "graph.header.len" (.lit 0))
    (.seq (.assign "graph.header.more" (.lit 1))
      (.while (.eq (.var "graph.header.more") (.lit 1))
        unaryHeaderBody))

theorem unaryHeaderBody_run
    (B i w : ℕ) (tail : List ℕ) (σ : Env)
    (hiB : i + w < B)
    (hmoreB : w < B)
    (hi : σ.vars "graph.header.len" = i)
    (hin : σ.inp = w :: tail) :
    ∃ τ, Run B unaryHeaderBody σ τ 5 ∧
      τ.vars "graph.header.len" = i + w ∧
      τ.vars "graph.header.more" = w ∧
      τ.inp = tail ∧ τ.out = σ.out := by
  let υ : Env :=
    { σ.setVar "graph.header.more" w with inp := tail }
  have hrRead : Run B (.read "graph.header.more") σ υ 1 := by
    simpa [υ] using (Run.read hin)
  have hiυ : υ.vars "graph.header.len" = i := by
    simpa [υ, Env.setVar] using hi
  have hwυ : υ.vars "graph.header.more" = w := by
    simp [υ, Env.setVar]
  have hvalue : (Expr.add (.var "graph.header.len")
      (.var "graph.header.more")).evalB B υ =
        some (i + w) := by
    have hiEval : (Expr.var "graph.header.len").evalB B υ = some i := by
      simpa only [hiυ] using
        (evalB_var (B := B) (σ := υ) (x := "graph.header.len")
          (by simpa only [hiυ] using (show i < B by omega)))
    have hwEval : (Expr.var "graph.header.more").evalB B υ = some w := by
      simpa only [hwυ] using
        (evalB_var (B := B) (σ := υ) (x := "graph.header.more")
          (by simpa only [hwυ] using hmoreB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEval hwEval
        (by simpa only [Bop.apply_add] using hiB))
  let τ := υ.setVar "graph.header.len" (i + w)
  have hrAdd : Run B
      (.assign "graph.header.len"
        (.add (.var "graph.header.len")
          (.var "graph.header.more")))
      υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hvalue)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [unaryHeaderBody] using hrRead.seq hrAdd
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hwυ
  · rfl
  · rfl

/-- Starting with `i` counted bits, count `m` more one bits and
consume the zero terminator. -/
theorem unaryHeaderLoop_run
    (B i m : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 1 < B)
    (hcountB : i + m + 1 < B)
    (hlen : σ.vars "graph.header.len" = i)
    (hmore : σ.vars "graph.header.more" = 1)
    (hin : σ.inp = List.replicate m 1 ++ 0 :: tail) :
    ∃ τ,
      Run B
        (.while (.eq (.var "graph.header.more") (.lit 1))
          unaryHeaderBody) σ τ
        (9 * (m + 1) + 4) ∧
      τ.vars "graph.header.len" = i + m ∧
      τ.vars "graph.header.more" = 0 ∧
      τ.inp = tail ∧ τ.out = σ.out := by
  induction m generalizing i σ with
  | zero =>
      have hcond :
          (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B σ =
            some true := by
        simpa [hmore] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ) (x := "graph.header.more")
              (by simpa only [hmore] using hB))
            (evalB_lit hB))
      have hinput : σ.inp = 0 :: tail := by
        simpa using hin
      obtain ⟨υ, hrBody, hlenυ, hmoreυ,
        hinυ, houtυ⟩ :=
        unaryHeaderBody_run B i 0 tail σ
          (by omega) (by omega) hlen hinput
      have hfalse :
          (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B υ =
            some false := by
        simpa [hmoreυ] using
          (evalB_condEq
            (evalB_var (B := B) (σ := υ) (x := "graph.header.more")
              (by simpa only [hmoreυ] using (show 0 < B by omega)))
            (evalB_lit hB))
      have hrStop : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            unaryHeaderBody) υ υ 4 := by
        simpa [Cond.size, Expr.size] using
          (Run.while_false (c := unaryHeaderBody) hfalse)
      obtain ⟨kb, hkb, hbsBody⟩ := hrBody
      obtain ⟨ks, hks, hbsStop⟩ := hrStop
      have hrWhole : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            unaryHeaderBody) σ υ 13 :=
        ⟨4 + kb + ks, by omega,
          .while_true hcond hbsBody hbsStop⟩
      exact ⟨υ, by simpa using hrWhole,
        by simpa using hlenυ,
        hmoreυ, hinυ, houtυ⟩
  | succ m ih =>
      have hcond :
          (Cond.eq (.var "graph.header.more") (.lit 1)).evalB B σ =
            some true := by
        simpa [hmore] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ) (x := "graph.header.more")
              (by simpa only [hmore] using hB))
            (evalB_lit hB))
      have hinput :
          σ.inp = 1 :: (List.replicate m 1 ++ 0 :: tail) := by
        simpa [List.replicate_succ] using hin
      obtain ⟨υ, hrBody, hlenυ, hmoreυ,
        hinυ, houtυ⟩ :=
        unaryHeaderBody_run B i 1
          (List.replicate m 1 ++ 0 :: tail) σ
          (by omega) (by omega) hlen hinput
      obtain ⟨τ, hrRest, hlenτ, hmoreτ,
        hinτ, houtτ⟩ :=
        ih (i + 1) υ
          (by omega) hlenυ hmoreυ hinυ
      obtain ⟨kb, hkb, hbsBody⟩ := hrBody
      obtain ⟨kr, hkr, hbsRest⟩ := hrRest
      have hrWhole : Run B
          (.while (.eq (.var "graph.header.more") (.lit 1))
            unaryHeaderBody) σ τ
          (9 * (m + 2) + 4) :=
        ⟨4 + kb + kr, by omega,
          .while_true hcond hbsBody hbsRest⟩
      refine ⟨τ, hrWhole, ?_, hmoreτ, hinτ, ?_⟩
      · omega
      · exact houtτ.trans houtυ

theorem readUnaryHeader_spec
    (B m : ℕ) (tail : List ℕ)
    (hB : 1 < B) (hmB : m + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp = List.replicate m 1 ++ 0 :: tail)
      readUnaryHeader
      (fun σ τ =>
        τ.vars "graph.header.len" = m ∧
        τ.vars "graph.header.more" = 0 ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (9 * (m + 1) + 8) := by
  intro σ hin
  let υ := σ.setVar "graph.header.len" 0
  have hrZero : Run B
      (.assign "graph.header.len" (.lit 0))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit (by omega : 0 < B)))
  let θ := υ.setVar "graph.header.more" 1
  have hrOne : Run B
      (.assign "graph.header.more" (.lit 1))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      (Run.assign (evalB_lit hB))
  obtain ⟨τ, hrLoop, hlenτ, hmoreτ,
    hinτ, houtτ⟩ :=
    unaryHeaderLoop_run B 0 m tail θ hB
      (by omega)
      (by simp [θ, υ, Env.setVar])
      (by simp [θ, Env.setVar])
      (by simpa [θ, υ, Env.setVar] using hin)
  refine ⟨τ, ?_, ?_, hmoreτ, hinτ, ?_⟩
  · simpa only [readUnaryHeader] using
      (hrZero.seq (hrOne.seq hrLoop)).mono
        (K' := 9 * (m + 1) + 8) (by omega)
  · simpa using hlenτ
  · rw [houtτ]
    exact (hrOne.out_eq (by decide)).trans
      (hrZero.out_eq (by decide))

end GraphUnaryHeaderRAM
end FairDivision.FE.Hardness
