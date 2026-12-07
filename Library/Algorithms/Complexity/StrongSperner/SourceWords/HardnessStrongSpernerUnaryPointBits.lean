import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitSource
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnary
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolGateSemantics
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Boolean unary words and the manuscript's grid point

The circuit reduction gives each of the `N*M` unary digit wires to a
copy of the label circuit. A good copy makes every digit pure. Counting
its one bits, applying the paper's zero-count convention, and then
encoding the resulting point as binary fields must agree exactly with
the succinct StrongSperner circuit's input convention. This module is
the mathematical interface for the later finite Boolean counter circuit.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The unary coordinate represented by one Boolean digit block. -/
def unaryBooleanGridCoord {M : ℕ} (hM : 2 ≤ M)
    (bits : Fin M → Bool) : Fin M :=
  unaryGridCoord hM (fun j => pureBit (bits j))

/-- The `N` grid coordinates represented by a flattened Boolean unary
word. The input address order is the checked finite product order. -/
def unaryBooleanPoint {N M : ℕ} (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool) : Fin N → Fin M :=
  fun i => unaryBooleanGridCoord hM
    (fun j => bits (finProdFinEquiv (i, j)))

/-- The precise fixed-width Boolean input word expected by the
succinct StrongSperner label circuit after unary decoding. -/
def unaryBooleanPointInput {N M : ℕ} (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool) :
    Fin (N * Nat.size M) → Bool :=
  strongSpernerCircuitPointInput (unaryBooleanPoint hM bits)

/-- A pure three-valued copy with the given Boolean digits denotes
exactly the same grid point as the Boolean unary decoder. -/
theorem unaryPoint_eq_unaryBooleanPoint_of_pure
    {N M K : ℕ} (hM : 2 ≤ M)
    (copies : Fin K → Fin N → Fin M → PureValue)
    (copy : Fin K)
    (bits : Fin (N * M) → Bool)
    (hbits : ∀ i j,
      copies copy i j = pureBit (bits (finProdFinEquiv (i, j)))) :
    unaryPoint hM copies copy = unaryBooleanPoint hM bits := by
  funext i
  change unaryGridCoord hM (copies copy i) =
    unaryGridCoord hM (fun j => pureBit (bits (finProdFinEquiv (i, j))))
  apply congrArg (unaryGridCoord hM)
  funext j
  exact hbits i j

/-- Consequently every binary input bit of the label circuit is
identical, including the least-significant-bit order of each field. -/
theorem strongSpernerPointInput_eq_unaryBooleanPointInput
    {N M K : ℕ} (hM : 2 ≤ M)
    (copies : Fin K → Fin N → Fin M → PureValue)
    (copy : Fin K)
    (bits : Fin (N * M) → Bool)
    (hbits : ∀ i j,
      copies copy i j = pureBit (bits (finProdFinEquiv (i, j)))) :
    strongSpernerCircuitPointInput
      (unaryPoint hM copies copy) =
      unaryBooleanPointInput hM bits := by
  rw [unaryPoint_eq_unaryBooleanPoint_of_pure
    hM copies copy bits hbits]
  rfl

/-- The raw label circuit run on the decoded unary point returns the
same bits as its finite Boolean evaluation on the decoded binary word. -/
theorem StrongSpernerCircuit.rawLabel_unaryBooleanPoint
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool)
    (i : Fin N) :
    C.rawLabel (unaryBooleanPoint hM bits) i =
      C.circuit.eval (unaryBooleanPointInput hM bits) i :=
  rfl

/-- The boundary correction on a decoded unary point is the exact
promised label, including all-zero and all-one digit blocks. -/
theorem StrongSpernerCircuit.promisedLabel_unaryBooleanPoint
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool)
    (i : Fin N) :
    (C.promisedLabel hM).label
      (unaryBooleanPoint hM bits) i =
    if ((unaryBooleanPoint hM bits) i).val = 0 then true
    else if ((unaryBooleanPoint hM bits) i).val = M - 1 then false
    else C.circuit.eval (unaryBooleanPointInput hM bits) i := by
  rfl

end FairDivision.FE.Hardness
