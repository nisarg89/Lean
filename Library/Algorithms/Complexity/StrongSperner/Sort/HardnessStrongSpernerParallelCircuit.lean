import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# One straight-line Boolean label circuit for every purification copy

The manuscript evaluates the same label circuit on each of its `K`
purified copies. This module allocates the copies in a single finite
Boolean circuit, using the checked finite product encoding for input,
gate, and output addresses. Each copy references only gates in its own
block, and the total gate count is exactly `K * gates`.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Copy one source Boolean gate into the block indexed by `copy`. -/
def parallelBoolGate
    {K inputs gates : ℕ}
    (copy : Fin K) :
    FairDivision.FE.BoolGate inputs gates →
      FairDivision.FE.BoolGate (K * inputs) (K * gates)
  | .input j => .input (finProdFinEquiv (copy, j))
  | .constant b => .constant b
  | .negate j => .negate (finProdFinEquiv (copy, j))
  | .conj j k =>
      .conj (finProdFinEquiv (copy, j))
        (finProdFinEquiv (copy, k))
  | .disj j k =>
      .disj (finProdFinEquiv (copy, j))
        (finProdFinEquiv (copy, k))
  | .exclusiveOr j k =>
      .exclusiveOr (finProdFinEquiv (copy, j))
        (finProdFinEquiv (copy, k))

/-- The parallel circuit is an actual finite gate array. -/
def parallelBoolCircuit
    {inputs outputs gates : ℕ}
    (K : ℕ)
    (C : FairDivision.FE.BoolCircuit inputs outputs gates) :
    FairDivision.FE.BoolCircuit
      (K * inputs) (K * outputs) (K * gates) where
  gate h :=
    let address : Fin K × Fin gates := finProdFinEquiv.symm h
    parallelBoolGate address.1 (C.gate address.2)
  output o :=
    let address : Fin K × Fin outputs := finProdFinEquiv.symm o
    finProdFinEquiv (address.1, C.output address.2)

/-- Earlier gates of the same copy retain their address order. -/
theorem parallelBoolGate_ref_lt
    {K gates : ℕ}
    (copy : Fin K)
    (j g : Fin gates)
    (hj : j.val < g.val) :
    (finProdFinEquiv (copy, j)).val <
      (finProdFinEquiv (copy, g)).val := by
  change j.val + gates * copy.val <
    g.val + gates * copy.val
  omega

/-- The actual parallel gate array preserves the source circuit's
backward-reference promise. -/
theorem parallelBoolCircuit_wellScoped
    {inputs outputs gates K : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hC : C.WellScoped) :
    (parallelBoolCircuit K C).WellScoped := by
  intro h
  obtain ⟨⟨copy, g⟩, hh⟩ := finProdFinEquiv.surjective h
  subst h
  simp only [parallelBoolCircuit, Equiv.symm_apply_apply]
  change (parallelBoolGate copy (C.gate g)).WellScoped
    (finProdFinEquiv (copy, g))
  have hscope := hC g
  cases hgate : C.gate g with
  | input j =>
      simp [hgate, parallelBoolGate,
        FairDivision.FE.BoolGate.WellScoped]
  | constant b =>
      simp [hgate, parallelBoolGate,
        FairDivision.FE.BoolGate.WellScoped]
  | negate j =>
      simpa [hgate, parallelBoolGate,
        FairDivision.FE.BoolGate.WellScoped] using
        parallelBoolGate_ref_lt copy j g
          (by simpa [FairDivision.FE.BoolGate.WellScoped,
            hgate] using hscope)
  | conj j k =>
      have hjk : j.val < g.val ∧ k.val < g.val := by
        simpa [FairDivision.FE.BoolGate.WellScoped,
          hgate] using hscope
      simpa [hgate, parallelBoolGate,
        FairDivision.FE.BoolGate.WellScoped] using
        (show (finProdFinEquiv (copy, j)).val <
            (finProdFinEquiv (copy, g)).val ∧
          (finProdFinEquiv (copy, k)).val <
            (finProdFinEquiv (copy, g)).val from
          ⟨parallelBoolGate_ref_lt copy j g hjk.1,
           parallelBoolGate_ref_lt copy k g hjk.2⟩)
  | disj j k =>
      have hjk : j.val < g.val ∧ k.val < g.val := by
        simpa [FairDivision.FE.BoolGate.WellScoped,
          hgate] using hscope
      simpa [hgate, parallelBoolGate,
        FairDivision.FE.BoolGate.WellScoped] using
        (show (finProdFinEquiv (copy, j)).val <
            (finProdFinEquiv (copy, g)).val ∧
          (finProdFinEquiv (copy, k)).val <
            (finProdFinEquiv (copy, g)).val from
          ⟨parallelBoolGate_ref_lt copy j g hjk.1,
           parallelBoolGate_ref_lt copy k g hjk.2⟩)
  | exclusiveOr j k =>
      have hjk : j.val < g.val ∧ k.val < g.val := by
        simpa [FairDivision.FE.BoolGate.WellScoped,
          hgate] using hscope
      simpa [hgate, parallelBoolGate,
        FairDivision.FE.BoolGate.WellScoped] using
        (show (finProdFinEquiv (copy, j)).val <
            (finProdFinEquiv (copy, g)).val ∧
          (finProdFinEquiv (copy, k)).val <
            (finProdFinEquiv (copy, g)).val from
          ⟨parallelBoolGate_ref_lt copy j g hjk.1,
           parallelBoolGate_ref_lt copy k g hjk.2⟩)

/-- The output slot for copy `k` is precisely the designated source
output gate in that copy's block. -/
theorem parallelBoolCircuit_output
    {inputs outputs gates K : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (copy : Fin K) (o : Fin outputs) :
    (parallelBoolCircuit K C).output
      (finProdFinEquiv (copy, o)) =
      finProdFinEquiv (copy, C.output o) := by
  simp only [parallelBoolCircuit, Equiv.symm_apply_apply]

end FairDivision.FE.Hardness
