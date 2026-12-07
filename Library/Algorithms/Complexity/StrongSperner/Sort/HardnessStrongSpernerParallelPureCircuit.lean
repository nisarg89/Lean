import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelCircuitEval
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockProducer
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockSemantics

/-!
# One concrete Pure-Circuit Boolean simulator for all copies

The parallel Boolean circuit is fed through the nine-gate Pure-Circuit
block constructor once. It allocates exactly nine source gates per
Boolean gate per copy. Any satisfying assignment with pure selected
copy inputs computes every original label output at that copy.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The raw Pure-Circuit array for all parallel Boolean copies. -/
def parallelBoolPureCircuit
    {inputs outputs gates baseWires baseGates : ℕ}
    (K : ℕ)
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (copyInput : Fin K → Fin inputs → Fin baseWires)
    (zero one : Fin baseWires) :
    PureCircuit (baseWires + (K * gates) * 9)
      (baseGates + (K * gates) * 9) :=
  boolBlockRawCircuit base (parallelBoolCircuit K C)
    (fun ix =>
      let pair : Fin K × Fin inputs := finProdFinEquiv.symm ix
      copyInput pair.1 pair.2)
    zero one

/-- The actual parallel Boolean simulator meets the source promise
whenever its base circuit does. -/
theorem parallelBoolPureCircuit_producerWellFormed
    {inputs outputs gates baseWires baseGates : ℕ}
    (K : ℕ)
    (base : PureCircuit baseWires baseGates)
    (hbase : base.ProducerWellFormed)
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hC : C.WellScoped)
    (copyInput : Fin K → Fin inputs → Fin baseWires)
    (zero one : Fin baseWires) :
    (parallelBoolPureCircuit K base C copyInput zero one).ProducerWellFormed :=
  boolBlockRawCircuit_producerWellFormed
    base hbase (parallelBoolCircuit K C)
    (parallelBoolCircuit_wellScoped C hC)
    (fun ix =>
      let pair : Fin K × Fin inputs := finProdFinEquiv.symm ix
      copyInput pair.1 pair.2)
    zero one

/-- For any copy whose selected inputs are pure, every designated
output agrees with the original Boolean circuit on those inputs. -/
theorem parallelBoolPureCircuit_copy_outputs
    {inputs outputs gates K baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hC : C.WellScoped)
    (copyInput : Fin K → Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (value : Fin (baseWires + (K * gates) * 9) → PureValue)
    (inputBits : Fin K → Fin inputs → Bool)
    (hvalue : (parallelBoolPureCircuit K base C copyInput
      zero one).IsSolution value)
    (hinput : ∀ copy j,
      value (boolBlockWireCode baseWires (K * gates)
        (.inl (copyInput copy j))) =
          pureBit (inputBits copy j))
    (hzero : value (boolBlockWireCode baseWires (K * gates)
      (.inl zero)) = .zero)
    (hone : value (boolBlockWireCode baseWires (K * gates)
      (.inl one)) = .one)
    (copy : Fin K) (o : Fin outputs) :
    value (boolBlockGateWire (parallelBoolCircuit K C)
      ((parallelBoolCircuit K C).output
        (finProdFinEquiv (copy, o)))) =
      pureBit (C.eval (inputBits copy) o) := by
  let allBits : Fin (K * inputs) → Bool :=
    fun ix =>
      let pair : Fin K × Fin inputs := finProdFinEquiv.symm ix
      inputBits pair.1 pair.2
  have hallInput : ∀ ix,
      value (boolBlockWireCode baseWires (K * gates)
        (.inl ((fun ix =>
          let pair : Fin K × Fin inputs := finProdFinEquiv.symm ix
          copyInput pair.1 pair.2) ix))) =
        pureBit (allBits ix) := by
    intro ix
    let pair : Fin K × Fin inputs := finProdFinEquiv.symm ix
    exact hinput pair.1 pair.2
  have hout := boolBlockRawCircuit_outputs
    base (parallelBoolCircuit K C)
    (parallelBoolCircuit_wellScoped C hC)
    (fun ix =>
      let pair : Fin K × Fin inputs := finProdFinEquiv.symm ix
      copyInput pair.1 pair.2)
    zero one value allBits hvalue hallInput hzero hone
    (finProdFinEquiv (copy, o))
  rw [parallelBoolCircuit_eval C hC allBits copy o] at hout
  have hCopyInput :
      (fun j => allBits (finProdFinEquiv (copy, j))) =
        inputBits copy := by
    funext j
    simp only [allBits, Equiv.symm_apply_apply]
  exact hout.trans (congrArg (fun x => pureBit (C.eval x o)) hCopyInput)

end FairDivision.FE.Hardness
