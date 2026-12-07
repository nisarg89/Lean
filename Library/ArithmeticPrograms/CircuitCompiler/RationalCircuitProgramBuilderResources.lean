import ArithmeticPrograms.CircuitCompiler.RationalCircuitExpressionResources

/-!
# Exact cell and weighted-cost accounting for the postorder builder

This transfers expression-tree bounds to the actual scoped instruction
array. Embedded Boolean circuits retain their literal gate costs.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalCircuitProgram

open scoped BigOperators

namespace Fragment

@[simp] theorem outputs_operationCost {inputs a b : ℕ} (p : Fragment inputs a) (out : Fin b → Fin a) :
    (p.outputs out).program.operationCost = p.program.operationCost := rfl

@[simp] theorem empty_operationCost (inputs : ℕ) : (empty inputs).program.operationCost = 0 := by
  simp [empty, Program.operationCost]

@[simp] theorem parallel_operationCost {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b) :
    (p.parallel q).program.operationCost = p.program.operationCost + q.program.operationCost := by
  change (∑ i : Fin (p.cells + q.cells),
      ((p.parallel q).program.code i).operationCost) =
    (∑ i : Fin p.cells, (p.program.code i).operationCost) +
      ∑ i : Fin q.cells, (q.program.code i).operationCost
  rw [Fin.sum_univ_add (a := p.cells) (b := q.cells)]
  simp only [parallel, Fin.addCases_left, Fin.addCases_right,
    Op.operationCost_mapRefs]

@[simp] theorem append_operationCost {inputs outputs : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) :
    (p.append op).program.operationCost = p.program.operationCost + op.operationCost := by
  change (∑ i : Fin (p.cells + 1),
      ((p.append op).program.code i).operationCost) =
    (∑ i : Fin p.cells, (p.program.code i).operationCost) + op.operationCost
  rw [Fin.sum_univ_castSucc]
  simp only [append, Fin.lastCases_castSucc, Fin.lastCases_last,
    Op.operationCost_mapRefs]

@[simp] theorem emit_operationCost {inputs outputs : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) :
    (p.emit op).program.operationCost = p.program.operationCost + op.operationCost := by
  change (p.append op).program.operationCost = p.program.operationCost + op.operationCost
  exact append_operationCost p op

@[simp] theorem collect_operationCost {inputs n : ℕ} (f : Fin n → Fragment inputs 1) :
    (collect n f).program.operationCost = ∑ j : Fin n, (f j).program.operationCost := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
      change ((collect n (fun j => f j.castSucc)).parallel
        (f (Fin.last n))).program.operationCost = _
      rw [parallel_operationCost, ih, Fin.sum_univ_castSucc]

end Fragment

namespace Expression

variable {inputs outputs : ℕ}

/-- The actual array retains precisely the expression's circuit-weighted cost. -/
theorem compile_operationCost (e : Expression inputs) :
    e.compile.program.operationCost = e.operationCost := by
  induction e with
  | literal q =>
      change ((Fragment.empty inputs).emit (.literal q)).program.operationCost = 1
      rw [Fragment.emit_operationCost, Fragment.empty_operationCost] <;> rfl
  | coordinate j =>
      change ((Fragment.empty inputs).emit (.coordinate j)).program.operationCost = 1
      rw [Fragment.emit_operationCost, Fragment.empty_operationCost] <;> rfl
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb | maximum a b ha hb | minimum a b ha hb | leq a b ha hb | less a b ha hb | equal a b ha hb =>
      simp only [compile, binaryFragment, operationCost]
      rw [Fragment.emit_operationCost, Fragment.parallel_operationCost, ha, hb] <;> rfl
  | negate a ha =>
      simp only [compile, operationCost]
      rw [Fragment.emit_operationCost, ha] <;> rfl
  | select c a b hc ha hb =>
      simp only [compile, selectFragment, operationCost]
      rw [Fragment.emit_operationCost, Fragment.collect_operationCost]
      simp [Op.operationCost, Fin.sum_univ_succ, hc, ha, hb, Nat.add_assoc]
  | circuit arity gates C hScoped args ih =>
      simp only [compile, operationCost]
      rw [Fragment.emit_operationCost, Fragment.collect_operationCost]
      simp [Op.operationCost, ih, Nat.add_assoc]

@[simp] theorem vectorCompile_cells (f : Fin outputs → Expression inputs) :
    (vectorCompile f).cells = ∑ j : Fin outputs, (f j).nodeCount := by
  simp [vectorCompile, compile_cells]

@[simp] theorem vectorCompile_operationCost (f : Fin outputs → Expression inputs) :
    (vectorCompile f).program.operationCost = ∑ j : Fin outputs, (f j).operationCost := by
  simp [vectorCompile, compile_operationCost]

theorem vectorCompile_rawBound (f : Fin outputs → Expression inputs) (W0 B : ℕ)
    (hB : 1 ≤ B) (hf : ∀ j, (f j).rawWidthBudget W0 ≤ B) :
    (vectorCompile f).RawBound W0 B := by
  exact Fragment.collect_rawBound (fun j => (f j).compile) hB
    (fun j => (compile_rawBound W0 (f j)).mono (hf j))

end Expression

end FairDivision.Optimization.RationalCircuitProgram
