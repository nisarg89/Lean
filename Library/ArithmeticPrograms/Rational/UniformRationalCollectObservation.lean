import ArithmeticPrograms.Rational.UniformRationalProgramObservation

/-!
# Exact finite-family postorder concatenation

The actual range collector agrees with the shared `Fragment.collect` array,
including every shifted argument of every restricted P/S call. The proof
follows the finite family, splitting its last actual code interval.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalProgramTable

open RationalCircuitProgram UniformRationalPostorder
open FairDivision.FE
open Complexity

variable {N gs gp inputs : ℕ}

theorem InstructionMatches.arguments_length (C : EOLCircuitPair N gs gp) {a : ℕ}
    {r : Record} {op : Op inputs a} (h : InstructionMatches C r op) (hp : r.opcode = pointerTag) :
    r.arguments.length = N := by
  cases h <;> simp [Record.literal, Record.coordinate, Record.unary, Record.binary,
    Record.select, Record.pointerCall, literalTag, coordinateTag, addTag, subTag, mulTag,
    divTag, negateTag, maximumTag, minimumTag, leqTag, lessTag, equalTag, selectTag,
    pointerTag] at hp ⊢

private theorem collect_earlier_code (f : List Bool → List Bool) (n A count : List Bool → ℕ)
    (z : List Bool) (k : ℕ) (hCount : count z = k + 1) (row fld : ℕ)
    (hRow : row < prefixCells f z k) (hFld : fld < 11 + A z) :
    recordField (UniformRationalPostorder.collect f n A count z) row fld =
      recordField (UniformRationalPostorder.collect f n A (fun _ => k) z) row fld := by
  have hj := childAt_interval f z k row hRow
  have hSame : childAt f (k + 1) z row = childAt f k z row :=
    childAt_eq f z (k + 1) row (childAt f k z row) (by omega) hj.2.1 hj.2.2
  have below : row < prefixCells f z (count z) := by
    rw [hCount]
    exact hRow.trans_le (prefixCells_mono f z (by omega))
  rw [collect_recordField f n A count z row fld below hFld,
    collect_recordField f n A (fun _ => k) z row fld hRow hFld]
  simp only [hCount, hSame]

private theorem collect_last_code (f : List Bool → List Bool) (n A count : List Bool → ℕ)
    (z : List Bool) (k : ℕ) (hCount : count z = k + 1) (row fld : ℕ)
    (hRow : row < cells (child f z k)) (hFld : fld < 11 + A z) :
    recordField (UniformRationalPostorder.collect f n A count z) (prefixCells f z k + row) fld =
      relocateField (prefixCells f z k) (recordField (child f z k) row 0) fld
        (recordField (child f z k) row fld) := by
  have hInterval : childAt f (k + 1) z (prefixCells f z k + row) = k := by
    apply childAt_eq _ _ _ _ _ (by omega) (by omega)
    rw [prefixCells_succ]
    omega
  rw [collect_recordField f n A count z _ fld (by rw [hCount, prefixCells_succ]; omega) hFld]
  simp [hCount, hInterval]

namespace Describes

variable (C : EOLCircuitPair N gs gp)

/-- Exact agreement for the dynamically collected actual programs. The
premises only identify the canonical children; their FP algorithms were
already constructed independently of this theorem. -/
def collect (k : ℕ) (family : Fin k → Fragment inputs 1)
    (f : List Bool → List Bool) (n A count : List Bool → ℕ) (z : List Bool)
    (hn : n z = inputs) (hA : A z = N) (hCount : count z = k)
    (hChildren : ∀ j : Fin k, Describes C (family j) (child f z j.val)) :
    Describes C (Fragment.collect k family) (UniformRationalPostorder.collect f n A count z) := by
  induction k generalizing count with
  | zero =>
      refine {
        recording := Recording.empty C
        inputs_eq := by simpa using (collect_inputs f n A count z).trans hn
        arity_eq := by simpa using (collect_maxArity f n A count z).trans hA
        cells_eq := by simp [hCount]
        outputs_eq := by simpa [hCount] using collect_outputs f n A count z
        output_eq := fun j => Fin.elim0 j
        code_eq := fun i => Fin.elim0 i }
  | succ k ih =>
      let tail := Fragment.collect k (fun j => family j.castSucc)
      let old := UniformRationalPostorder.collect f n A (fun _ => k) z
      have hTail : Describes C tail old :=
        ih (fun j => family j.castSucc) (fun _ => k) rfl (fun j => hChildren j.castSucc)
      have hLast := hChildren (Fin.last k)
      let joined := hTail.recording.parallel C hLast.recording
      let recording : Recording C (Fragment.collect (k+1) family) := joined.outputs C (Fin.cast (by omega))
      have hTailCells : tail.cells = prefixCells f z k := by
        simpa [old] using hTail.cells_eq.symm
      have hLastCells : (family (Fin.last k)).cells = cells (child f z k) := hLast.cells_eq.symm
      refine {
        recording := recording
        inputs_eq := by simpa using (collect_inputs f n A count z).trans hn
        arity_eq := by simpa using (collect_maxArity f n A count z).trans hA
        cells_eq := ?_
        outputs_eq := by simpa [hCount] using collect_outputs f n A count z
        output_eq := ?_
        code_eq := ?_ }
      · simp only [collect_cells, hCount, prefixCells_succ]
        change _ = tail.cells + (family (Fin.last k)).cells
        omega
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.val_last]
          rw [collect_outputRef f n A count z k (by rw [hCount]; omega)]
          have hOut := hLast.output_eq 0
          have hLastIdx : Fin.last k = Fin.natAdd k (0 : Fin 1) := Fin.ext rfl
          change _ = (Fin.addCases (motive:=fun _ => Fin (tail.cells+(family (Fin.last k)).cells)) (fun j => Fin.castAdd _ (tail.program.output j))
            (fun j => Fin.natAdd tail.cells ((family (Fin.last k)).program.output j)) (Fin.last k)).val
          rw [hLastIdx,Fin.addCases_right,Fin.val_natAdd,hTailCells]
          change outputRef (child f z k) 0 = _ at hOut
          rw [← hLastIdx,hOut,Nat.add_comm]
        · simp only [Fin.val_castSucc]
          rw [collect_outputRef f n A count z i.val (by rw [hCount]; omega)]
          have hOld := collect_outputRef f n A (fun _ => k) z i.val i.isLt
          rw [← hOld, hTail.output_eq i]
          have hIdx : i.castSucc = Fin.castAdd 1 i := Fin.ext rfl
          change _ = (Fin.addCases (motive:=fun _ => Fin (tail.cells+(family (Fin.last k)).cells)) (fun j => Fin.castAdd _ (tail.program.output j))
            (fun j => Fin.natAdd tail.cells ((family (Fin.last k)).program.output j)) i.castSucc).val
          rw [hIdx,Fin.addCases_left]
          rfl
      · intro i fld hFld
        refine Fin.addCases (motive := fun i =>
          recordField (UniformRationalPostorder.collect f n A count z) i.val fld =
            (recording.code i).field N fld) (fun j => ?_) (fun j => ?_) i
        · have hRow : j.val < prefixCells f z k := by change j.val < prefixCells f z k; rw [← hTailCells]; exact j.isLt
          simp only [Fin.val_castAdd,recording,Recording.outputs,joined,Recording.parallel,Fin.addCases_left,Record.relocate_zero]
          rw [collect_earlier_code f n A count z k hCount j.val fld hRow (by simpa [hA] using hFld)]
          simpa [old] using hTail.code_eq j fld hFld
        · have hRow : j.val < cells (child f z k) := by simpa [hLastCells] using j.isLt
          have hShift := collect_last_code f n A count z k hCount j.val fld hRow (by simpa [hA] using hFld)
          rw [← hTailCells] at hShift
          simp only [Fin.val_natAdd] at *
          simp only [recording,Recording.outputs,joined,Recording.parallel,Fin.addCases_right]
          rw [hShift]
          have fieldZero := hLast.code_eq j 0 (by omega)
          have fieldValue := hLast.code_eq j fld hFld
          simp only [Fin.val_last] at fieldZero fieldValue
          rw [fieldZero,fieldValue]
          have hOpcode : (hLast.recording.code j).field N 0 = (hLast.recording.code j).opcode := by
            simp [Record.field, Record.scalar]
          rw [hOpcode]
          have fetch : recording.code (Fin.natAdd tail.cells j) =
              (hLast.recording.code j).relocate tail.cells := by
            exact Fin.addCases_right (m:=tail.cells) (n:=(family (Fin.last k)).cells)
              (motive:=fun _ => Record) (left:=fun a => (hTail.recording.code a).relocate 0)
              (right:=fun a => (hLast.recording.code a).relocate tail.cells) j
          change _ = (recording.code (Fin.natAdd tail.cells j)).field N fld
          rw [fetch]
          exact (Record.field_relocate N tail.cells (hLast.recording.code j) fld hFld
            (fun hp => (InstructionMatches.arguments_length C (hLast.recording.matches j) hp).symm)).symm

end Describes

end FairDivision.Optimization.UniformRationalProgramTable
