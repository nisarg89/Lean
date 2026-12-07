import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelCircuit

/-!
# Exact evaluation of every parallel Boolean-circuit copy

The address order in the product circuit is copy-major and preserves
all backward references. Strong induction within one copy identifies
its gate and output values with evaluation of the source circuit on
that copy's input word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Each gate in each copy computes the original gate on that copy's
own inputs. -/
theorem parallelBoolCircuit_evalGate
    {inputs outputs gates K : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hC : C.WellScoped)
    (x : Fin (K * inputs) → Bool)
    (copy : Fin K) :
    ∀ g : Fin gates,
      (parallelBoolCircuit K C).evalGate x
        (finProdFinEquiv (copy, g)) =
      C.evalGate (fun j => x (finProdFinEquiv (copy, j))) g := by
  let xcopy : Fin inputs → Bool :=
    fun j => x (finProdFinEquiv (copy, j))
  have hstrong : ∀ t : ℕ, ∀ g : Fin gates, g.val = t →
      (parallelBoolCircuit K C).evalGate x
        (finProdFinEquiv (copy, g)) =
      C.evalGate xcopy g := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro g hgt
        have hscope := hC g
        cases hgate : C.gate g with
        | input j =>
            conv_lhs => rw [FairDivision.FE.BoolCircuit.evalGate]
            conv_rhs => rw [FairDivision.FE.BoolCircuit.evalGate, hgate]
            simp only [parallelBoolCircuit, Equiv.symm_apply_apply,
              hgate, parallelBoolGate, xcopy]
        | constant b =>
            conv_lhs => rw [FairDivision.FE.BoolCircuit.evalGate]
            conv_rhs => rw [FairDivision.FE.BoolCircuit.evalGate, hgate]
            simp only [parallelBoolCircuit, Equiv.symm_apply_apply,
              hgate, parallelBoolGate, xcopy]
        | negate j =>
            have hj : j.val < g.val := by
              simpa [FairDivision.FE.BoolGate.WellScoped,
                hgate] using hscope
            have hpj := parallelBoolGate_ref_lt copy j g hj
            have hrec := ih j.val (by omega) j rfl
            conv_lhs => rw [FairDivision.FE.BoolCircuit.evalGate]
            conv_rhs => rw [FairDivision.FE.BoolCircuit.evalGate, hgate]
            simp only [parallelBoolCircuit, Equiv.symm_apply_apply,
              hgate, parallelBoolGate, hj, hpj, ↓reduceDIte]
            exact congrArg (fun b : Bool => !b) hrec
        | conj j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [FairDivision.FE.BoolGate.WellScoped,
                hgate] using hscope
            have hpj := parallelBoolGate_ref_lt copy j g hjk.1
            have hpk := parallelBoolGate_ref_lt copy k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs => rw [FairDivision.FE.BoolCircuit.evalGate]
            conv_rhs => rw [FairDivision.FE.BoolCircuit.evalGate, hgate]
            simp only [parallelBoolCircuit, Equiv.symm_apply_apply,
              hgate, parallelBoolGate, hjk.1, hjk.2, hpj, hpk, ↓reduceDIte]
            exact congrArg₂ (· && ·) hj hk
        | disj j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [FairDivision.FE.BoolGate.WellScoped,
                hgate] using hscope
            have hpj := parallelBoolGate_ref_lt copy j g hjk.1
            have hpk := parallelBoolGate_ref_lt copy k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs => rw [FairDivision.FE.BoolCircuit.evalGate]
            conv_rhs => rw [FairDivision.FE.BoolCircuit.evalGate, hgate]
            simp only [parallelBoolCircuit, Equiv.symm_apply_apply,
              hgate, parallelBoolGate, hjk.1, hjk.2, hpj, hpk, ↓reduceDIte]
            exact congrArg₂ (· || ·) hj hk
        | exclusiveOr j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [FairDivision.FE.BoolGate.WellScoped,
                hgate] using hscope
            have hpj := parallelBoolGate_ref_lt copy j g hjk.1
            have hpk := parallelBoolGate_ref_lt copy k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs => rw [FairDivision.FE.BoolCircuit.evalGate]
            conv_rhs => rw [FairDivision.FE.BoolCircuit.evalGate, hgate]
            simp only [parallelBoolCircuit, Equiv.symm_apply_apply,
              hgate, parallelBoolGate, hjk.1, hjk.2, hpj, hpk, ↓reduceDIte]
            exact congrArg₂ Bool.xor hj hk
  intro g
  exact hstrong g.val g rfl

/-- The designated outputs of each parallel copy agree with the source
circuit's output word on that copy's inputs. -/
theorem parallelBoolCircuit_eval
    {inputs outputs gates K : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hC : C.WellScoped)
    (x : Fin (K * inputs) → Bool)
    (copy : Fin K) (o : Fin outputs) :
    (parallelBoolCircuit K C).eval x
      (finProdFinEquiv (copy, o)) =
      C.eval (fun j => x (finProdFinEquiv (copy, j))) o := by
  simp only [FairDivision.FE.BoolCircuit.eval,
    parallelBoolCircuit_output]
  exact parallelBoolCircuit_evalGate C hC x copy (C.output o)

end FairDivision.FE.Hardness
