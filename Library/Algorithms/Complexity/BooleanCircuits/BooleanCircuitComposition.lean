import Algorithms.Complexity.BooleanCircuits.BooleanCircuitPrefixExtension
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Serial composition of finite Boolean circuits

The first circuit's gates are copied at the beginning of the new array.
The second circuit follows them. Each of its input gates is replaced by
an idempotent OR of the corresponding first-circuit output with itself;
all other backward references are shifted into the second region.
This gives an actual finite gate array with exactly the sum of the two
gate counts.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Address of a gate in the first circuit. -/
def BoolCircuit.composeLeftGate {ga gb : ℕ}
    (g : Fin ga) : Fin (ga + gb) :=
  finSumFinEquiv (.inl g)

/-- Address of a gate in the second circuit. -/
def BoolCircuit.composeRightGate {ga gb : ℕ}
    (g : Fin gb) : Fin (ga + gb) :=
  finSumFinEquiv (.inr g)

/-- Rename one second-circuit gate into the concatenated array. Its
input gates become Boolean identity gates on the first output. -/
def BoolCircuit.composeRightOperation
    {inputs middle outputs ga gb : ℕ}
    (A : BoolCircuit inputs middle ga)
    (B : BoolCircuit middle outputs gb) :
    BoolGate middle gb → BoolGate inputs (ga + gb)
  | .input j =>
      .disj (BoolCircuit.composeLeftGate (gb := gb) (A.output j))
        (BoolCircuit.composeLeftGate (gb := gb) (A.output j))
  | .constant b => .constant b
  | .negate j => .negate (BoolCircuit.composeRightGate (ga := ga) j)
  | .conj j k =>
      .conj (BoolCircuit.composeRightGate (ga := ga) j)
        (BoolCircuit.composeRightGate (ga := ga) k)
  | .disj j k =>
      .disj (BoolCircuit.composeRightGate (ga := ga) j)
        (BoolCircuit.composeRightGate (ga := ga) k)
  | .exclusiveOr j k =>
      .exclusiveOr (BoolCircuit.composeRightGate (ga := ga) j)
        (BoolCircuit.composeRightGate (ga := ga) k)

/-- Finite gate-array composition, with a wire for every gate of both
source circuits. -/
def BoolCircuit.compose
    {inputs middle outputs ga gb : ℕ}
    (A : BoolCircuit inputs middle ga)
    (B : BoolCircuit middle outputs gb) :
    BoolCircuit inputs outputs (ga + gb) where
  gate g :=
    match (finSumFinEquiv.symm g : Fin ga ⊕ Fin gb) with
    | .inl left =>
        (A.gate left).mapRefs
          (BoolCircuit.composeLeftGate (gb := gb))
    | .inr right =>
        BoolCircuit.composeRightOperation A B (B.gate right)
  output o := BoolCircuit.composeRightGate (ga := ga) (B.output o)

/-- The first region retains the original gate after reference
renaming. -/
theorem BoolCircuit.compose_left_gate
    {inputs middle outputs ga gb : ℕ}
    (A : BoolCircuit inputs middle ga)
    (B : BoolCircuit middle outputs gb)
    (g : Fin ga) :
    (A.compose B).gate (BoolCircuit.composeLeftGate (gb := gb) g) =
      (A.gate g).mapRefs
        (BoolCircuit.composeLeftGate (gb := gb)) := by
  simp [BoolCircuit.compose, BoolCircuit.composeLeftGate]

/-- The second region has exactly the source gate's renamed
operation. -/
theorem BoolCircuit.compose_right_gate
    {inputs middle outputs ga gb : ℕ}
    (A : BoolCircuit inputs middle ga)
    (B : BoolCircuit middle outputs gb)
    (g : Fin gb) :
    (A.compose B).gate (BoolCircuit.composeRightGate (ga := ga) g) =
      BoolCircuit.composeRightOperation A B (B.gate g) := by
  simp [BoolCircuit.compose, BoolCircuit.composeRightGate]

/-- Gate addresses of the first region retain their strict order. -/
theorem BoolCircuit.compose_left_order
    {ga gb : ℕ} (j g : Fin ga) (h : j.val < g.val) :
    (BoolCircuit.composeLeftGate (gb := gb) j).val <
      (BoolCircuit.composeLeftGate (gb := gb) g).val := by
  simpa [BoolCircuit.composeLeftGate,
    finSumFinEquiv] using h

/-- Every first-region gate precedes every second-region gate. -/
theorem BoolCircuit.compose_cross_order
    {ga gb : ℕ} (j : Fin ga) (g : Fin gb) :
    (BoolCircuit.composeLeftGate (gb := gb) j).val <
      (BoolCircuit.composeRightGate (ga := ga) g).val := by
  simp [BoolCircuit.composeLeftGate,
    BoolCircuit.composeRightGate,
    finSumFinEquiv]
  omega

/-- Gate addresses of the second region retain their strict order. -/
theorem BoolCircuit.compose_right_order
    {ga gb : ℕ} (j g : Fin gb) (h : j.val < g.val) :
    (BoolCircuit.composeRightGate (ga := ga) j).val <
      (BoolCircuit.composeRightGate (ga := ga) g).val := by
  simpa [BoolCircuit.composeRightGate,
    finSumFinEquiv] using h

/-- Serial composition preserves the acyclic gate-address promise. -/
theorem BoolCircuit.compose_wellScoped
    {inputs middle outputs ga gb : ℕ}
    (A : BoolCircuit inputs middle ga)
    (B : BoolCircuit middle outputs gb)
    (hA : A.WellScoped) (hB : B.WellScoped) :
    (A.compose B).WellScoped := by
  intro gate
  rcases hIndex : (finSumFinEquiv.symm gate : Fin ga ⊕ Fin gb) with g | g
  · have hgate : gate =
        BoolCircuit.composeLeftGate (gb := gb) g := by
      simpa only [hIndex, BoolCircuit.composeLeftGate] using
        (finSumFinEquiv.apply_symm_apply gate).symm
    subst gate
    rw [BoolCircuit.compose_left_gate]
    exact BoolGate.mapRefs_wellScoped
      (BoolCircuit.composeLeftGate (gb := gb))
      (fun j k h => BoolCircuit.compose_left_order j k h)
      g (A.gate g) (hA g)
  · have hgate : gate =
        BoolCircuit.composeRightGate (ga := ga) g := by
      simpa only [hIndex, BoolCircuit.composeRightGate] using
        (finSumFinEquiv.apply_symm_apply gate).symm
    subst gate
    rw [BoolCircuit.compose_right_gate]
    have hscope := hB g
    cases hcase : B.gate g with
    | input j =>
        exact ⟨BoolCircuit.compose_cross_order (A.output j) g,
          BoolCircuit.compose_cross_order (A.output j) g⟩
    | constant b => trivial
    | negate j =>
        exact BoolCircuit.compose_right_order j g
          (by simpa [BoolGate.WellScoped, hcase] using hscope)
    | conj j k =>
        have hjk : j.val < g.val ∧ k.val < g.val := by
          simpa [BoolGate.WellScoped, hcase] using hscope
        exact ⟨BoolCircuit.compose_right_order j g hjk.1,
          BoolCircuit.compose_right_order k g hjk.2⟩
    | disj j k =>
        have hjk : j.val < g.val ∧ k.val < g.val := by
          simpa [BoolGate.WellScoped, hcase] using hscope
        exact ⟨BoolCircuit.compose_right_order j g hjk.1,
          BoolCircuit.compose_right_order k g hjk.2⟩
    | exclusiveOr j k =>
        have hjk : j.val < g.val ∧ k.val < g.val := by
          simpa [BoolGate.WellScoped, hcase] using hscope
        exact ⟨BoolCircuit.compose_right_order j g hjk.1,
          BoolCircuit.compose_right_order k g hjk.2⟩

/-- The first circuit retains its exact evaluation inside the
concatenated gate table. -/
theorem BoolCircuit.compose_left_eval
    {inputs middle outputs ga gb : ℕ}
    (A : BoolCircuit inputs middle ga)
    (B : BoolCircuit middle outputs gb)
    (hA : A.WellScoped)
    (x : Fin inputs → Bool) (g : Fin ga) :
    (A.compose B).evalGate x
      (BoolCircuit.composeLeftGate (gb := gb) g) =
      A.evalGate x g := by
  exact BoolCircuit.evalGate_prefixExtension
    A (A.compose B)
    (BoolCircuit.composeLeftGate (gb := gb))
    (fun j k hj => BoolCircuit.compose_left_order j k hj)
    hA (A.compose_left_gate B) x g

end FairDivision.FE
