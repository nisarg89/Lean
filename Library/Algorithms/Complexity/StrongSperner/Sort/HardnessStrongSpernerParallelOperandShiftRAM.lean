import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed physical operand remapping for one parallel Boolean gate

Input references receive the input-copy offset. Backward gate
references receive the gate-copy offset. Constants and unused second
operands remain zero. The command works on the numeric kind and
operand registers produced by the immutable corrected-gate loader.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelOperandShiftRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerParallelNumericGateArrays

def addRegisterOffset (target offset : String) : Com :=
  .assign target
    (.add (.var target) (.var offset))

theorem addRegisterOffset_spec
    (B : ℕ) (target offset : String)
    (v w : ℕ) (σ : Env)
    (hvB : v < B) (hwB : w < B)
    (hsumB : v + w < B)
    (hv : σ.vars target = v)
    (hw : σ.vars offset = w) :
    ∃ τ,
      Run B (addRegisterOffset target offset)
        σ τ 4 ∧
      τ.vars target = v + w ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have ev : (Expr.var target).evalB B σ =
      some v := by
    simpa [hv] using
      (evalB_var (B := B) (σ := σ)
        (x := target)
        (by simpa [hv] using hvB))
  have ew : (Expr.var offset).evalB B σ =
      some w := by
    simpa [hw] using
      (evalB_var (B := B) (σ := σ)
        (x := offset)
        (by simpa [hw] using hwB))
  have eadd :
      (Expr.add (.var target) (.var offset)).evalB B σ = some (v + w) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ev ew
        (by simpa only [hv, hw,
            Bop.apply_add] using hsumB))
  let τ := σ.setVar target (v + w)
  have hr : Run B (addRegisterOffset target offset)
      σ τ 4 := by
    simpa [addRegisterOffset, τ, Expr.size]
      using Run.assign eadd
  exact ⟨τ, hr, by simp [τ],
    by simp [τ], by simp [τ], by simp [τ]⟩

private theorem kindEq_eval
    (B kind target : ℕ) (σ : Env)
    (hkindB : kind < B) (htargetB : target < B)
    (hkind : σ.vars "source.kind" = kind) :
    (Cond.eq (.var "source.kind") (.lit target)).evalB B σ =
      some (decide (kind = target)) := by
  have eKind : (Expr.var "source.kind").evalB B σ = some kind := by
    simpa only [hkind] using
      (evalB_var (B := B) (σ := σ) (x := "source.kind")
        (by simpa only [hkind] using hkindB))
  simpa only [Bool.beq_eq_decide_eq] using
    (evalB_condEq eKind
      (evalB_lit (B := B) (σ := σ) htargetB))

private theorem kindLt_eval
    (B kind target : ℕ) (σ : Env)
    (hkindB : kind < B) (htargetB : target < B)
    (hkind : σ.vars "source.kind" = kind) :
    (Cond.lt (.var "source.kind") (.lit target)).evalB B σ =
      some (decide (kind < target)) := by
  have eKind : (Expr.var "source.kind").evalB B σ = some kind := by
    simpa only [hkind] using
      (evalB_var (B := B) (σ := σ) (x := "source.kind")
        (by simpa only [hkind] using hkindB))
  exact evalB_condLt eKind
    (evalB_lit (B := B) (σ := σ) htargetB)

def shiftParallelFirstOperand : Com :=
  .ite (.eq (.var "source.kind") (.lit 0))
    (addRegisterOffset "source.arg0"
      "parallel.inputOffset")
    (.ite (.lt (.var "source.kind") (.lit 3))
      .skip
      (addRegisterOffset "source.arg0"
        "parallel.gateOffset"))

def shiftParallelSecondOperand : Com :=
  .ite (.lt (.var "source.kind") (.lit 4))
    .skip
    (addRegisterOffset "source.arg1"
      "parallel.gateOffset")

def shiftParallelOperands : Com :=
  .seq shiftParallelFirstOperand
    shiftParallelSecondOperand

/-- The first branch computes the exact numeric first operand of a
copied gate and preserves the gate tag and second operand. Unused first
operands are canonically zero in the loaded gate representation. -/
theorem shiftParallelFirstOperand_spec
    (B inputs gates copy kind arg0 arg1 : ℕ)
    (hB : 7 < B)
    (hkind : kind < 7)
    (hcanonical : kind ≠ 0 → kind < 3 → arg0 = 0)
    (harg0B : arg0 < B)
    (hinputOffsetB : inputs * copy < B)
    (hgateOffsetB : gates * copy < B)
    (hinputSumB : arg0 + inputs * copy < B)
    (hgateSumB : arg0 + gates * copy < B) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = kind ∧
        σ.vars "source.arg0" = arg0 ∧
        σ.vars "source.arg1" = arg1 ∧
        σ.vars "parallel.inputOffset" =
          inputs * copy ∧
        σ.vars "parallel.gateOffset" =
          gates * copy)
      shiftParallelFirstOperand
      (fun σ τ =>
        τ.vars "source.kind" = kind ∧
        τ.vars "source.arg0" =
          parallelFirstOperand inputs gates copy kind arg0 ∧
        τ.vars "source.arg1" = arg1 ∧
        τ.vars "parallel.gateOffset" =
          gates * copy ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      12 := by
  intro σ ⟨hk, ha0, ha1, hinOffset, hgateOffset⟩
  have hkB : kind < B := hkind.trans (by omega)
  have heq := kindEq_eval B kind 0 σ hkB
    (by omega) hk
  by_cases hzero : kind = 0
  · have htrue :
        (Cond.eq (.var "source.kind") (.lit 0)).evalB B σ = some true := by
      rw [heq]
      simp [hzero]
    obtain ⟨τ, hrAdd, hargτ, harrτ,
      hinτ, houtτ⟩ :=
      addRegisterOffset_spec B "source.arg0"
        "parallel.inputOffset" arg0
        (inputs * copy) σ harg0B
        hinputOffsetB hinputSumB ha0 hinOffset
    have hr : Run B shiftParallelFirstOperand
        σ τ 12 := by
      exact (Run.ite_true
        htrue hrAdd).mono
          (by simp [shiftParallelFirstOperand,
            Cond.size, Expr.size] <;> omega)
    refine ⟨τ, hr, ?_, ?_, ?_, ?_,
      harrτ, hinτ, houtτ⟩
    · rw [hr.frame_var "source.kind" (by decide)]
      exact hk
    · simpa [parallelFirstOperand, hzero] using hargτ
    · rw [hr.frame_var "source.arg1" (by decide)]
      exact ha1
    · rw [hr.frame_var "parallel.gateOffset"
        (by decide)]
      exact hgateOffset
  · have hfalse :
        (Cond.eq (.var "source.kind") (.lit 0)).evalB B σ = some false := by
      rw [heq]
      simp [hzero]
    have hlt := kindLt_eval B kind 3 σ hkB
      (by omega) hk
    by_cases hsmall : kind < 3
    · have rskip : Run B Com.skip σ σ 1 := Run.skip
      have hr : Run B shiftParallelFirstOperand
          σ σ 12 := by
        exact (Run.ite_false hfalse
          (Run.ite_true
            (by simpa [hsmall] using hlt)
            rskip)).mono
            (by simp [shiftParallelFirstOperand,
              Cond.size, Expr.size] <;> omega)
      exact ⟨σ, hr, hk,
        by simpa only [parallelFirstOperand, if_neg hzero, if_pos hsmall]
          using ha0.trans (hcanonical hzero hsmall),
        ha1, hgateOffset, rfl, rfl, rfl⟩
    · obtain ⟨τ, hrAdd, hargτ, harrτ,
        hinτ, houtτ⟩ :=
        addRegisterOffset_spec B "source.arg0"
          "parallel.gateOffset" arg0
          (gates * copy) σ harg0B
          hgateOffsetB hgateSumB ha0 hgateOffset
      have hr : Run B shiftParallelFirstOperand
          σ τ 12 := by
        exact (Run.ite_false hfalse
          (Run.ite_false
            (by simpa [hsmall] using hlt)
            hrAdd)).mono
            (by simp [shiftParallelFirstOperand,
              Cond.size, Expr.size] <;> omega)
      refine ⟨τ, hr, ?_, ?_, ?_, ?_,
        harrτ, hinτ, houtτ⟩
      · rw [hr.frame_var "source.kind" (by decide)]
        exact hk
      · simpa [parallelFirstOperand,
          hzero, hsmall] using hargτ
      · rw [hr.frame_var "source.arg1" (by decide)]
        exact ha1
      · rw [hr.frame_var "parallel.gateOffset"
          (by decide)]
        exact hgateOffset

/-- The second branch shifts only genuine binary gate references. The loaded
representation already makes all unused second operands zero. -/
theorem shiftParallelSecondOperand_spec
    (B gates copy kind arg1 : ℕ)
    (hB : 7 < B) (hkind : kind < 7)
    (hcanonical : kind < 4 → arg1 = 0)
    (harg1B : arg1 < B)
    (hgateOffsetB : gates * copy < B)
    (hsumB : arg1 + gates * copy < B) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = kind ∧
        σ.vars "source.arg1" = arg1 ∧
        σ.vars "parallel.gateOffset" =
          gates * copy)
      shiftParallelSecondOperand
      (fun σ τ =>
        τ.vars "source.kind" = kind ∧
        τ.vars "source.arg1" =
          parallelSecondOperand gates copy kind arg1 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      8 := by
  intro σ ⟨hk, ha1, hoffset⟩
  have hlt := kindLt_eval B kind 4 σ
    (hkind.trans (by omega)) (by omega) hk
  by_cases hsmall : kind < 4
  · have rskip : Run B Com.skip σ σ 1 := Run.skip
    have hr : Run B shiftParallelSecondOperand
        σ σ 8 := by
      exact (Run.ite_true
        (by simpa [hsmall] using hlt)
        rskip).mono
          (by simp [shiftParallelSecondOperand,
            Cond.size, Expr.size] <;> omega)
    exact ⟨σ, hr, hk,
      by simpa only [parallelSecondOperand, if_pos hsmall]
        using ha1.trans (hcanonical hsmall),
      rfl, rfl, rfl⟩
  · obtain ⟨τ, hrAdd, hargτ, harrτ,
      hinτ, houtτ⟩ :=
      addRegisterOffset_spec B "source.arg1"
        "parallel.gateOffset" arg1
        (gates * copy) σ harg1B
        hgateOffsetB hsumB ha1 hoffset
    have hr : Run B shiftParallelSecondOperand
        σ τ 8 := by
      exact (Run.ite_false
        (by simpa [hsmall] using hlt)
        hrAdd).mono
          (by simp [shiftParallelSecondOperand,
            Cond.size, Expr.size] <;> omega)
    refine ⟨τ, hr, ?_, ?_,
      harrτ, hinτ, houtτ⟩
    · rw [hr.frame_var "source.kind" (by decide)]
      exact hk
    · simpa [parallelSecondOperand,
        hsmall] using hargτ

/-- The fixed two-branch command constructs both numeric operands of
the parallel copy of one represented Boolean gate. -/
theorem shiftParallelOperands_spec
    (B inputs gates copy kind arg0 arg1 : ℕ)
    (hB : 7 < B) (hkind : kind < 7)
    (hcanonical0 : kind ≠ 0 → kind < 3 → arg0 = 0)
    (hcanonical1 : kind < 4 → arg1 = 0)
    (harg0B : arg0 < B) (harg1B : arg1 < B)
    (hinputOffsetB : inputs * copy < B)
    (hgateOffsetB : gates * copy < B)
    (hinputSumB : arg0 + inputs * copy < B)
    (hgateSum0B : arg0 + gates * copy < B)
    (hgateSum1B : arg1 + gates * copy < B) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = kind ∧
        σ.vars "source.arg0" = arg0 ∧
        σ.vars "source.arg1" = arg1 ∧
        σ.vars "parallel.inputOffset" =
          inputs * copy ∧
        σ.vars "parallel.gateOffset" =
          gates * copy)
      shiftParallelOperands
      (fun σ τ =>
        τ.vars "source.kind" = kind ∧
        τ.vars "source.arg0" =
          parallelFirstOperand inputs gates copy kind arg0 ∧
        τ.vars "source.arg1" =
          parallelSecondOperand gates copy kind arg1 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      20 := by
  intro σ hσ
  obtain ⟨υ, hrFirst, hkυ,
    harg0υ, harg1υ, hoffsetυ,
    harrυ, hinυ, houtυ⟩ :=
    (shiftParallelFirstOperand_spec B inputs gates
      copy kind arg0 arg1 hB hkind hcanonical0 harg0B
      hinputOffsetB hgateOffsetB
      hinputSumB hgateSum0B) σ hσ
  obtain ⟨τ, hrSecond, hkτ,
    harg1τ, harrτ, hinτ, houtτ⟩ :=
    (shiftParallelSecondOperand_spec B gates copy
      kind arg1 hB hkind hcanonical1 harg1B hgateOffsetB
      hgateSum1B) υ ⟨hkυ, harg1υ, hoffsetυ⟩
  have harg0τ : τ.vars "source.arg0" =
      parallelFirstOperand inputs gates copy kind
        arg0 := by
    rw [hrSecond.frame_var "source.arg0"
      (by decide)]
    exact harg0υ
  exact ⟨τ,
    by simpa [shiftParallelOperands] using
      hrFirst.seq hrSecond,
    hkτ, harg0τ, harg1τ,
    harrτ.trans harrυ,
    hinτ.trans hinυ,
    houtτ.trans houtυ⟩

end StrongSpernerParallelOperandShiftRAM
end FairDivision.FE.Hardness
