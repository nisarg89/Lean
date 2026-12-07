import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgramBuilder
import Mathlib.Tactic

/-! # Syntactic raw-width bounds preserved by actual program builders -/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalCircuitProgram

open scoped BigOperators

theorem Op.widthBudget_congr {inputs cells : ℕ} (op : Op inputs cells) (W0 : ℕ)
    (a b : Fin cells → ℕ) (h : ∀ j ∈ op.references, a j = b j) :
    op.widthBudget W0 a = op.widthBudget W0 b := by
  cases op with
  | literal q => rfl
  | coordinate j => rfl
  | leq j k => rfl
  | less j k => rfl
  | equal j k => rfl
  | circuit arity gates C hScoped args => rfl
  | add j k | sub j k | mul j k | div j k | maximum j k | minimum j k =>
      simp only [Op.widthBudget, h j (by simp [Op.references]), h k (by simp [Op.references])]
  | negate j => simp only [Op.widthBudget, h j (by simp [Op.references])]
  | select c j k => simp only [Op.widthBudget,
      h j (by simp [Op.references]), h k (by simp [Op.references])]

theorem Op.widthBudget_mono {inputs cells : ℕ} (op : Op inputs cells) (W0 : ℕ)
    (a b : Fin cells → ℕ) (h : ∀ j ∈ op.references, a j ≤ b j) :
    op.widthBudget W0 a ≤ op.widthBudget W0 b := by
  cases op with
  | literal q => exact le_rfl
  | coordinate j => exact le_rfl
  | leq j k => exact le_rfl
  | less j k => exact le_rfl
  | equal j k => exact le_rfl
  | circuit arity gates C hScoped args => exact le_rfl
  | add j k | sub j k | mul j k | div j k =>
      have hj := h j (by simp [Op.references])
      have hk := h k (by simp [Op.references])
      simp only [Op.widthBudget]
      omega
  | maximum j k | minimum j k =>
      exact max_le_max (h j (by simp [Op.references])) (h k (by simp [Op.references]))
  | negate j => exact h j (by simp [Op.references])
  | select c j k =>
      exact max_le_max (h j (by simp [Op.references])) (h k (by simp [Op.references]))

namespace Fragment

def RawBound {inputs outputs : ℕ} (p : Fragment inputs outputs) (W0 B : ℕ) : Prop :=
  1 ≤ B ∧ ∀ i, p.program.widthAt W0 i ≤ B

theorem outputs_widthAt {inputs a b : ℕ} (p : Fragment inputs a) (out : Fin b → Fin a)
    (W0 : ℕ) (i : Fin p.cells) :
    (p.outputs out).program.widthAt W0 i = p.program.widthAt W0 i := by
  induction i using WellFounded.induction (measure (fun j : Fin p.cells => j.val)).wf with
  | h i ih =>
      conv_lhs => erw [Program.widthAt]
      conv_rhs => erw [Program.widthAt]
      apply Op.widthBudget_congr
      intro j hj
      have hji := p.scoped i j hj
      simp only [dif_pos hji]
      exact ih j hji

theorem parallel_widthAt_left {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b)
    (W0 : ℕ) (i : Fin p.cells) :
    (p.parallel q).program.widthAt W0 (Fin.castAdd q.cells i) = p.program.widthAt W0 i := by
  induction i using WellFounded.induction (measure (fun j : Fin p.cells => j.val)).wf with
  | h i ih =>
      conv_lhs => erw [Program.widthAt]
      conv_rhs => erw [Program.widthAt]
      simp only [parallel, Fin.addCases_left, Op.widthBudget_mapRefs]
      apply Op.widthBudget_congr
      intro j hj
      have hji := p.scoped i j hj
      simp only [Function.comp_apply, Fin.val_castAdd, dif_pos hji]
      exact ih j hji

theorem parallel_widthAt_right {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b)
    (W0 : ℕ) (i : Fin q.cells) :
    (p.parallel q).program.widthAt W0 (Fin.natAdd p.cells i) = q.program.widthAt W0 i := by
  induction i using WellFounded.induction (measure (fun j : Fin q.cells => j.val)).wf with
  | h i ih =>
      conv_lhs => erw [Program.widthAt]
      conv_rhs => erw [Program.widthAt]
      simp only [parallel, Fin.addCases_right, Op.widthBudget_mapRefs]
      apply Op.widthBudget_congr
      intro j hj
      have hji := q.scoped i j hj
      have hShift : p.cells + j.val < p.cells + i.val := by omega
      simp only [Function.comp_apply, Fin.val_natAdd, dif_pos hji, dif_pos hShift]
      exact ih j hji

theorem append_widthAt_old {inputs outputs : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) (W0 : ℕ) (i : Fin p.cells) :
    (p.append op).program.widthAt W0 i.castSucc = p.program.widthAt W0 i := by
  induction i using WellFounded.induction (measure (fun j : Fin p.cells => j.val)).wf with
  | h i ih =>
      conv_lhs => erw [Program.widthAt]
      conv_rhs => erw [Program.widthAt]
      simp only [append, Fin.lastCases_castSucc, Op.widthBudget_mapRefs]
      apply Op.widthBudget_congr
      intro j hj
      have hji := p.scoped i j hj
      simp only [Function.comp_apply, Fin.val_castSucc, dif_pos hji]
      exact ih j hji

theorem append_widthAt_new {inputs outputs : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) (W0 : ℕ) :
    (p.append op).program.widthAt W0 (Fin.last p.cells) =
      op.widthBudget W0 (p.program.widthAt W0) := by
  conv_lhs => erw [Program.widthAt]
  simp only [append, Fin.lastCases_last, Op.widthBudget_mapRefs]
  apply Op.widthBudget_congr
  intro j hj
  simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last, dif_pos j.isLt]
  exact append_widthAt_old p op W0 j

theorem outputs_rawBound {inputs a b W0 B : ℕ} (p : Fragment inputs a) (out : Fin b → Fin a)
    (hp : p.RawBound W0 B) : (p.outputs out).RawBound W0 B := by
  refine ⟨hp.1, ?_⟩
  intro i
  calc
    (p.outputs out).program.widthAt W0 i = p.program.widthAt W0 i :=
      outputs_widthAt p out W0 i
    _ ≤ B := hp.2 i

theorem empty_rawBound (inputs W0 B : ℕ) (hB : 1 ≤ B) : (empty inputs).RawBound W0 B :=
  ⟨hB, fun i => Fin.elim0 i⟩

theorem parallel_rawBound {inputs a b W0 A B : ℕ}
    (p : Fragment inputs a) (q : Fragment inputs b)
    (hp : p.RawBound W0 A) (hq : q.RawBound W0 B) :
    (p.parallel q).RawBound W0 (max A B) := by
  refine ⟨hp.1.trans (le_max_left _ _), ?_⟩
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [parallel_widthAt_left]
    exact (hp.2 j).trans (le_max_left _ _)
  · rw [parallel_widthAt_right]
    exact (hq.2 j).trans (le_max_right _ _)

theorem append_rawBound {inputs outputs W0 A B : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) (hp : p.RawBound W0 A)
    (hNew : op.widthBudget W0 (p.program.widthAt W0) ≤ B) :
    (p.append op).RawBound W0 (max A B) := by
  refine ⟨hp.1.trans (le_max_left _ _), ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [append_widthAt_new]
    exact hNew.trans (le_max_right _ _)
  · rw [append_widthAt_old]
    exact (hp.2 j).trans (le_max_left _ _)

theorem emit_rawBound {inputs outputs W0 A B : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) (hp : p.RawBound W0 A)
    (hNew : op.widthBudget W0 (p.program.widthAt W0) ≤ B) :
    (p.emit op).RawBound W0 (max A B) :=
  outputs_rawBound _ _ (append_rawBound p op hp hNew)

/-- Binary operations charge both actual child arrays before appending the
one arithmetic instruction, so internal comparison inputs are also covered. -/
theorem RawBound.mono {inputs outputs W0 A B : ℕ} {p : Fragment inputs outputs}
    (hp : p.RawBound W0 A) (hAB : A ≤ B) : p.RawBound W0 B :=
  ⟨hp.1.trans hAB, fun i => (hp.2 i).trans hAB⟩

/-- A uniform family bound survives collecting all physical child arrays. -/
theorem collect_rawBound {inputs n W0 B : ℕ} (f : Fin n → Fragment inputs 1)
    (hB : 1 ≤ B) (hf : ∀ j, (f j).RawBound W0 B) :
    (collect n f).RawBound W0 B := by
  induction n with
  | zero => exact empty_rawBound inputs W0 B hB
  | succ n ih =>
      have hTail := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
      have hLast := hf (Fin.last n)
      simpa [collect, max_self] using
        outputs_rawBound _ _ (parallel_rawBound _ _ hTail hLast)

theorem rawWidth_le_of_rawBound {inputs outputs W0 B : ℕ} (p : Fragment inputs outputs)
    (hp : p.RawBound W0 B) : p.program.rawWidth W0 ≤ B := by
  unfold Program.rawWidth
  have hFold : ∀ xs : List ℕ, (∀ z ∈ xs, z ≤ B) → xs.foldr max 1 ≤ B := by
    intro xs
    induction xs with
    | nil => simpa using hp.1
    | cons z zs ih =>
        intro h
        exact max_le (h z (by simp)) (ih (fun u hu => h u (by simp [hu])))
  apply hFold
  intro z hz
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
  exact hp.2 j

end Fragment

end FairDivision.Optimization.RationalCircuitProgram
