import ArithmeticPrograms.CircuitCompiler.RationalAIGInstructionCorrectness

/-!
# The actual address-ordered rational-program circuit constructor

Each program cell is compiled once. The register table stores literal AIG
fanins, so arithmetic does not expand previously compiled expressions. The
initial unused cells contain literal zero. All Boolean pointer circuits are
compiled by their actual gate arrays inside their corresponding instruction.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGProgram

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros FairDivision.FE

variable {α : Type} [Hashable α] [DecidableEq α] {w inputs outputs cells : ℕ}

def initial : Builder α (Fin cells → FractionRegister w) := do
  let z ← (FractionExpr.literal (encode Fraction.zero)).compile
  pure (fun _ => z)

def «prefix» (p : Program inputs outputs cells) (input : Fin inputs → FractionRegister w) :
    ℕ → Builder α (Fin cells → FractionRegister w)
  | 0 => initial
  | k + 1 => do
      let table ← «prefix» p input k
      if hk : k < cells then
        let value ← RationalAIGInstruction.compile (p.code ⟨k, hk⟩) input table
        pure (Function.update table ⟨k, hk⟩ value)
      else pure table

def compile (p : Program inputs outputs cells) (input : Fin inputs → FractionRegister w) :
    Builder α (Fin outputs → FractionRegister w) := do
  let table ← «prefix» p input cells
  pure (fun j => table (p.output j))

def snapshot (p : Program inputs outputs cells) (input : Fin inputs → Fraction)
    (k : ℕ) (i : Fin cells) : Fraction :=
  if i.val < k then p.evalCell input i else Fraction.zero

theorem prefix_zero_eq (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister w) (aig : AIG α) :
    «prefix» p input 0 aig =
      let zero := (FractionExpr.literal (encode (w := w) Fraction.zero)).compile aig
      (fun _ => zero.1, zero.2) := by
  simp [«prefix», initial, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
  cases (FractionExpr.literal (encode (w := w) Fraction.zero)).compile aig
  rfl

theorem prefix_succ_eq (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister w) (k : ℕ) (hk : k < cells) (aig : AIG α) :
    «prefix» p input (k + 1) aig =
      let previous := «prefix» p input k aig
      let result := RationalAIGInstruction.compile (p.code ⟨k, hk⟩) input previous.1 previous.2
      (Function.update previous.1 ⟨k, hk⟩ result.1, result.2) := by
  simp [«prefix», hk, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
  rcases («prefix» p input k aig) with ⟨table, old⟩
  change
    (match RationalAIGInstruction.compile (p.code ⟨k, hk⟩) input table old with
    | (value, next) => (Function.update table ⟨k, hk⟩ value, next)) =
      let result := RationalAIGInstruction.compile (p.code ⟨k, hk⟩) input table old
      (Function.update table ⟨k, hk⟩ result.1, result.2)
  cases RationalAIGInstruction.compile (p.code ⟨k, hk⟩) input table old
  rfl

theorem prefix_succ_outside_eq (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister w) (k : ℕ) (hk : ¬k < cells) (aig : AIG α) :
    «prefix» p input (k + 1) aig = «prefix» p input k aig := by
  simp [«prefix», hk, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
  cases («prefix» p input k aig)
  rfl

theorem compile_eq (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister w) (aig : AIG α) :
    compile p input aig =
      let result := «prefix» p input cells aig
      (fun j => result.1 (p.output j), result.2) := by
  simp [compile, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
  cases («prefix» p input cells aig)
  rfl

theorem prefix_prefix (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister w) (k : ℕ) (aig : AIG α) :
    AIG.IsPrefix aig.decls («prefix» p input k aig).2.decls := by
  induction k with
  | zero =>
      rw [prefix_zero_eq]
      exact (FractionExpr.literal (encode (w := w) Fraction.zero)).compile_prefix aig
  | succ k ih =>
      let old := «prefix» p input k aig
      by_cases hk : k < cells
      · rw [prefix_succ_eq p input k hk aig]
        exact prefix_trans ih (RationalAIGInstruction.compile_prefix _ _ _ old.2)
      · rwa [prefix_succ_outside_eq p input k hk aig]

theorem instructionCost_le (p : Program inputs outputs cells) (i : Fin cells) :
    (p.code i).operationCost ≤ p.operationCost := by
  unfold Program.operationCost
  exact Finset.single_le_sum (f := fun j => (p.code j).operationCost)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem cells_le_operationCost (p : Program inputs outputs cells) : cells ≤ p.operationCost := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => RationalAIGInstruction.operationCost_pos (p.code i))
  simpa [Program.operationCost] using h

theorem prefix_size (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister w) (k : ℕ) (aig : AIG α) :
    («prefix» p input k aig).2.decls.size ≤ aig.decls.size +
      1024 * primitiveBudget w * (p.operationCost + 1) * (k + 1) := by
  induction k with
  | zero =>
      have h := (FractionExpr.literal (encode (w := w) Fraction.zero)).compile_size aig
      rw [prefix_zero_eq]
      simp only [FractionExpr.size, FractionExpr.literal, Expr.size] at h
      have hBudget : primitiveBudget w * 3 ≤ 1024 * primitiveBudget w * (p.operationCost + 1) * (0 + 1) := calc
        _ ≤ primitiveBudget w * (1024 * (p.operationCost + 1) * (0 + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
      exact h.trans (Nat.add_le_add_left hBudget _)
  | succ k ih =>
      let old := «prefix» p input k aig
      by_cases hk : k < cells
      · have hs := RationalAIGInstruction.compile_size (p.code ⟨k, hk⟩) input old.1 old.2
        have hc := instructionCost_le p ⟨k, hk⟩
        rw [prefix_succ_eq p input k hk aig]
        change old.2.decls.size ≤ _ at ih
        have hIncrement := Nat.mul_le_mul_left (1024 * primitiveBudget w) (Nat.le_succ_of_le hc)
        exact hs.trans (by
          rw [Nat.mul_succ]
          simpa only [Nat.add_assoc] using Nat.add_le_add ih hIncrement)
      · rw [prefix_succ_outside_eq p input k hk aig]
        exact ih.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.le_succ (k + 1))) _)

theorem compile_prefix (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister w) (aig : AIG α) :
    AIG.IsPrefix aig.decls (compile p input aig).2.decls := prefix_prefix p input cells aig

theorem compile_size (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister w) (aig : AIG α) :
    (compile p input aig).2.decls.size ≤ aig.decls.size +
      1024 * primitiveBudget w * (p.operationCost + 1) ^ 2 := by
  have hs := prefix_size p input cells aig
  have hc := cells_le_operationCost p
  change («prefix» p input cells aig).2.decls.size ≤ _
  rw [pow_two]
  simpa only [Nat.mul_assoc] using hs.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (1024 * primitiveBudget w * (p.operationCost + 1))
      (Nat.add_le_add_right hc 1)) _)

theorem snapshot_step (p : Program inputs outputs cells) (input : Fin inputs → Fraction)
    (k : ℕ) (hk : k < cells) :
    snapshot p input (k + 1) = Function.update (snapshot p input k) ⟨k, hk⟩ (p.evalCell input ⟨k, hk⟩) := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst j; simp [snapshot]
  · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
    simp only [Function.update_of_ne hj, snapshot]
    have hlt : j.val < k + 1 ↔ j.val < k := by omega
    simp only [hlt]

/-- This local instruction reads exactly the preceding program cells. -/
theorem instruction_snapshot (p : Program inputs outputs cells) (hp : p.WellScoped)
    (input : Fin inputs → Fraction) (i : Fin cells) :
    (p.code i).eval input (snapshot p input i.val) = p.evalCell input i := by
  rw [Program.evalCell_eq p hp]
  apply Op.eval_congr
  intro j hj
  simp [snapshot, hp i j hj]

end FairDivision.Optimization.RationalAIGProgram
