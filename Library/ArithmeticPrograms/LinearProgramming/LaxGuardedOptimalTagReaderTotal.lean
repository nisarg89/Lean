import ArithmeticPrograms.LinearProgramming.LaxGuardedOptimalTagReader
import Lax109476Proofs.RamReadArray
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Total bounded optimal-tag parser on arbitrary certificate words

The canonical optimal branch is already costed in the imported reader. This
companion accounts for a missing or wrong tag, truncated rational payloads,
and previous invalidity without asserting that any such branch is optimal.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxGuardedOptimalTagReaderTotal

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open FairDivision.Optimization.LaxGuardedOptimalTagReader

/-- Every tag/payload word list has a bounded guarded-reader run. -/
theorem guardedOptimalTagAndVector_total_spec
    (B M N v : ℕ) (a : String) (xs : List ℕ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hNB : N < B) (hxsB : xs.length < B)
    (hv : v ≤ 1) (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ => Represents a (List.replicate N 0) σ ∧
        σ.inp = xs ∧
        σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧
        σ.InpBounded B ∧ σ.vars "vec.n" = N)
      (guardedOptimalTagAndVector a)
      (fun _ τ =>
        τ.vars "input.valid" ≤ 1 ∧
        τ.vars "input.remaining" = τ.inp.length ∧
        τ.inp.length < B ∧
        τ.InpBounded B ∧
        τ.vars "vec.n" = N)
      ((36 * M.size + 82) * N + 40) := by
  intro σ ⟨hrep, hinp, hrem, hvalid, hbounded, hvec⟩
  obtain ⟨υ, hrTag, htag, hinpυ, hremυ, hvalidυ⟩ :=
    (Lax109476Proofs.RamInput.safeRead_spec
      B "certificate.tag" xs v (by omega) hxsB hv
      (by decide) (by decide))
      σ ⟨hinp, hrem, hvalid, hbounded⟩
  have hrepυ : Represents a (List.replicate N 0) υ := by
    have harr : υ.arrs = σ.arrs := by
      funext b
      exact hrTag.frame_arr b (by
        simp [Lax109476Proofs.RamInput.safeRead,Com.warrs])
    simpa [Represents, harr] using hrep
  have hvecυ : υ.vars "vec.n" = N :=
    (hrTag.frame_var _ (by decide)).trans hvec
  have htailB : xs.tail.length < B := by
    simp only [List.length_tail]
    omega
  have htailWords : ∀ z ∈ xs.tail, z ≤ M :=
    fun z hz => hwords z (List.mem_of_mem_tail hz)
  let vTag := if xs = [] then 0 else v
  have hvTag : vTag ≤ 1 := by
    dsimp [vTag]
    split_ifs <;> omega
  have htagB : xs.headD 0 < B := by
    cases xs with
    | nil => simp; omega
    | cons z rest =>
        exact (hwords z (by simp)).trans_lt hMB
  have htagEval : (Expr.var "certificate.tag").evalB B υ =
      some (xs.headD 0) := by
    simpa only [htag] using
      (evalB_var (B := B) (σ := υ)
        (x := "certificate.tag") (htag ▸ htagB))
  have hcond :
      (Cond.eq (.var "certificate.tag") (.lit 0)).evalB B υ =
        some (xs.headD 0 == 0) :=
    evalB_condEq htagEval
      (evalB_lit (B := B) (σ := υ) (by omega : 0 < B))
  by_cases hz : xs.headD 0 = 0
  · have hc :
        (Cond.eq (.var "certificate.tag") (.lit 0)).evalB B υ =
          some true := by
      rw [hz,beq_self_eq_true] at hcond
      exact hcond
    obtain ⟨τ, hrBody, harrayτ, hinpτ, hremτ,
        hvalidτ, hboundedτ, hvecτ⟩ :=
      (Lax109476Proofs.RamReadArray.readLoop_spec
        B M N vTag a xs.tail hB hMB hM hNB
        htailB hvTag htailWords)
        υ ⟨hrepυ, hinpυ,
          by simpa using hremυ,
          by simpa only [vTag] using hvalidυ,
          hrTag.inpBounded hbounded, hvecυ⟩
    have hrun := hrTag.seq
      (Run.ite_true (d := .assign "input.valid" (.lit 0)) hc hrBody)
    refine ⟨τ, ?_, ?_, ?_, ?_, hboundedτ,
      hvecτ⟩
    · simpa [guardedOptimalTagAndVector] using
        hrun.mono (by simp only [Cond.size,Expr.size]; omega)
    · rw [hvalidτ]
      exact Lax109476Proofs.RamReadArray.flag_le_one
        xs.tail vTag N hvTag
    · simpa only [hinpτ] using hremτ
    · rw [hinpτ]
      simp only [List.length_drop]
      omega
  · have hc :
        (Cond.eq (.var "certificate.tag") (.lit 0)).evalB B υ =
          some false := by
      rw [beq_eq_false_iff_ne.mpr hz] at hcond
      exact hcond
    let τ := υ.setVar "input.valid" 0
    have hrReject : Run B
        (.assign "input.valid" (.lit 0)) υ τ 2 := by
      simpa [τ, Expr.size] using
        (Run.assign (evalB_lit (B := B) (σ := υ)
          (by omega : 0 < B)))
    have hrun := hrTag.seq
      (Run.ite_false (c := Lax109476Proofs.RamReadArray.readLoop a) hc hrReject)
    refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [guardedOptimalTagAndVector] using
        hrun.mono (by simp only [Cond.size,Expr.size]; omega)
    · simp [τ]
    · simpa [τ, hinpυ] using hremυ
    · simpa [τ, hinpυ] using htailB
    · exact hrun.inpBounded hbounded
    · simpa [τ] using hvecυ

end FairDivision.Optimization.LaxGuardedOptimalTagReaderTotal
