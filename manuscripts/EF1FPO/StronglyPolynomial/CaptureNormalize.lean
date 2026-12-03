import EF1FPO.StronglyPolynomial.RecordedRivals

/-! Remove the unused captured word when no ordinal comparison has been found,
so the retained scalar state is a function of the comparison history. -/
set_option autoImplicit false
namespace EF1FPO.CaptureNormalize

open OAI.Optimization.LinearProgramming RAM RAM.Callable
abbrev Mem := Memory ℚ

def block : Block := .seq (.op (.addrConst 730 0)) (.branch (.addrLT 730 688) .skip
  (.straight [.const 14 0,.store 690 14]))
def fragment : Fragment := .ofBlock block

theorem run (P : ℚ → Prop) (m : Mem) (safe : m.AllData P) (zero : P 0) (high : 64 ≤ m.index 690)
    (slot : Option ℕ) (old : List ℚ) (external : RecordedRivals.External m slot old) :
    ∃ t, fragment.Run P m 4 t ∧ RecordedRivals.External t slot old ∧
      t.data (m.index 690) = (V5StrictRecorder.rootAt old slot).getD 0 ∧
      (∀ j, j ≠ 14 → j ≠ m.index 690 → t.data j = m.data j) ∧
      ∀ j, j ≠ 730 → t.index j = m.index j := by
  let a := m.putIndex 730 0
  have init : Block.Eval (Memory.AllData P) (.op (.addrConst 730 0)) m 1 a :=
    .op_addrConst _ _ _ safe safe
  obtain ⟨cnt,oldVal⟩ := external
  cases found : V5StrictRecorder.rootAt old slot with
  | none =>
    have oldZero : m.index 688 = 0 := by simpa [found] using oldVal
    have test : (Cond.addrLT 730 688).test a = false := by simp [Cond.test,a,oldZero]
    let b := a.putData 14 0
    let t := b.putData (m.index 690) 0
    have sb : b.AllData P := safe.putData _ zero
    have st : t.AllData P := sb.putData _ zero
    have one : Block.Eval (Memory.AllData P) (.op (.const 14 0)) a 1 b := .op_const _ _ _ safe sb
    have two : Block.Eval (Memory.AllData P) (.op (.store 690 14)) b 1 t := by
      have i : b.index 690 = m.index 690 := by simp [b,a]
      have d : b.data 14 = 0 := by simp [b]
      simpa only [i,d] using Block.Eval.op_store b 690 14 sb (sb.putData _ (sb _))
    have exec : Block.Eval (Memory.AllData P) block m 4 t :=
      init.seq (.branchFalse test (one.seq (two.seq (.skip st))))
    refine ⟨t,Fragment.Run.ofBlock exec,⟨?_,?_⟩,?_,?_,?_⟩
    · simpa [t,b,a] using cnt
    · simpa [found,t,b,a,oldZero]
    · simp [t,found]
    · intro j h₁ h₂; simp [t,b,a,h₁,h₂]
    · intro j h; simp [t,b,a,h]
  | some r =>
    have prior : m.index 688 = 1 ∧ m.data (m.index 690) = r := by simpa [found] using oldVal
    have test : (Cond.addrLT 730 688).test a = true := by simp [Cond.test,a,prior.1]
    have exec : Block.Eval (Memory.AllData P) block m 3 a :=
      init.seq (.branchTrue test (.skip safe))
    refine ⟨a,(Fragment.Run.ofBlock exec).mono (by decide),⟨?_,?_⟩,?_,?_,?_⟩
    · simpa [a] using cnt
    · simpa [found,a] using prior
    · simpa [a,found] using prior.2
    · intros; rfl
    · intro j h; simp [a,h]

end EF1FPO.CaptureNormalize
