import OAI.Optimization.LinearProgramming.RAM.Loops

/-! A fixed-register frame for structured RAM blocks which use direct scalar writes. -/

set_option autoImplicit false

namespace OAI.Optimization.LinearProgramming.RAM

/-- A scalar register is untouched by ordinary direct writes to other registers
and by all operations on the address bank. An indirect scalar store is checked
through its addressed cell rather than by this static criterion. -/
def Instr.avoidsScalar (a : ℕ) : Instr → Bool
  | .const d _ | .copy d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .div d _ _ | .load d _ =>
    decide (a ≠ d)
  | .store .. => false
  | _ => true

def Block.avoidsScalar (a : ℕ) : Block → Bool
  | .skip => true
  | .op i => i.avoidsScalar a
  | .seq b c | .branch _ b c => b.avoidsScalar a && c.avoidsScalar a
  | .loop _ b => b.avoidsScalar a

private theorem Instr.avoidsScalar_data {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i : Instr) {s t : State K} {a : ℕ} (ha : i.avoidsScalar a = true)
    (h : execInstr i s = some t) : t.data a = s.data a := by
  have h := congrArg (Option.map (fun t : State K => t.data a)) h
  cases i with
  | div d left right =>
    by_cases hz : s.data right = 0
    · simp [execInstr,hz] at h
    · simp only [Instr.avoidsScalar,decide_eq_true_eq] at ha
      simpa [execInstr,hz,State.putData,Function.update_of_ne ha] using h.symm
  | store addr src => simp [Instr.avoidsScalar] at ha
  | _ =>
    simp only [Instr.avoidsScalar,decide_eq_true_eq] at ha
    first
    | simpa [execInstr, State.putData, State.putIndex, Function.update_of_ne ha] using h.symm
    | simpa [execInstr, State.putIndex] using h.symm

theorem Block.Eval.avoidsScalar_data {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {safe : Memory K → Prop} {b : Block} {s t : Memory K} {k a : ℕ}
    (h : Eval safe b s k t) (ha : b.avoidsScalar a = true) :
    t.data a = s.data a := by
  induction h with
  | skip => rfl
  | op hs ht effect =>
    exact Instr.avoidsScalar_data _ ha (effect 0)
  | seq he hf ihe ihf =>
    simp only [Block.avoidsScalar,Bool.and_eq_true] at ha
    exact (ihf ha.2).trans (ihe ha.1)
  | branchTrue hb he ihe =>
    simp only [Block.avoidsScalar,Bool.and_eq_true] at ha
    exact ihe ha.1
  | branchFalse hb he ihe =>
    simp only [Block.avoidsScalar,Bool.and_eq_true] at ha
    exact ihe ha.2
  | loopFalse => rfl
  | loopTrue hb he hf ihe ihf =>
    exact (ihf ha).trans (ihe ha)

end OAI.Optimization.LinearProgramming.RAM
