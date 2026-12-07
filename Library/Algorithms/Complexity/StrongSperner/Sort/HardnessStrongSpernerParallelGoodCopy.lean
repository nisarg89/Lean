import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockLocalStep
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelGateReads
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelPureCircuit

/-!
# Boolean evaluation on one purified copy

Only the named inputs of one copy need to be pure. The other copies may
contain garbage values. Strong induction on the source circuit's gate
addresses propagates the local nine-gate block calculation through that
copy. This is the selected-copy semantic fact used in the manuscript's
purification argument.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A satisfying assignment computes the source gate on any one copy
whose selected inputs are pure, independently of all other copies. -/
theorem parallelBoolPureCircuit_goodCopy_gate
    {inputs outputs gates K baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hC : C.WellScoped)
    (copyInput : Fin K → Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (value : Fin (baseWires + (K * gates) * 9) → PureValue)
    (hvalue : (parallelBoolPureCircuit K base C copyInput
      zero one).IsSolution value)
    (copy : Fin K) (bits : Fin inputs → Bool)
    (hinput : ∀ j,
      value (boolBlockWireCode baseWires (K * gates)
        (.inl (copyInput copy j))) = pureBit (bits j))
    (hzero : value (boolBlockWireCode baseWires (K * gates)
      (.inl zero)) = .zero)
    (hone : value (boolBlockWireCode baseWires (K * gates)
      (.inl one)) = .one) :
    ∀ g : Fin gates,
      value (boolBlockGateWire (parallelBoolCircuit K C)
        (finProdFinEquiv (copy, g))) =
      pureBit (C.evalGate bits g) := by
  let P := parallelBoolCircuit K C
  let input : Fin (K * inputs) → Fin baseWires := fun ix =>
    let pair : Fin K × Fin inputs := finProdFinEquiv.symm ix
    copyInput pair.1 pair.2
  let allBits : Fin (K * inputs) → Bool := fun ix =>
    bits (finProdFinEquiv.symm ix).2
  have hpair (j : Fin inputs) :
      allBits (finProdFinEquiv (copy, j)) = bits j := by
    simp only [allBits, Equiv.symm_apply_apply]
  have hbits :
      (fun j => allBits (finProdFinEquiv (copy, j))) = bits := by
    funext j
    exact hpair j
  have heval (g : Fin gates) :
      P.evalGate allBits (finProdFinEquiv (copy, g)) =
        C.evalGate bits g := by
    simpa only [P, hbits] using
      parallelBoolCircuit_evalGate C hC allBits copy g
  have hstrong : ∀ t : ℕ, ∀ g : Fin gates, g.val = t →
      value (boolBlockGateWire P
        (finProdFinEquiv (copy, g))) =
      pureBit (C.evalGate bits g) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro g hgt
        let address : Fin (K * gates) := finProdFinEquiv (copy, g)
        have hlocal :
            value (boolBlockGateWire P address) =
            pureBit (P.evalGate allBits address) := by
          apply boolBlockRawCircuit_gateStep_local
            base P (parallelBoolCircuit_wellScoped C hC)
            input zero one value allBits
            (by simpa [parallelBoolPureCircuit, P, input] using hvalue)
            hzero hone address
          · intro j hj
            have hj' : boolGateUsesInput
                (parallelBoolGate copy (C.gate g)) j := by
              simpa only [P, parallelBoolCircuit, address,
                Equiv.symm_apply_apply] using hj
            obtain ⟨source, _, rfl⟩ :=
              parallelBoolGate_usesInput copy (C.gate g) j hj'
            simpa only [input, Equiv.symm_apply_apply, hpair] using
              hinput source
          · intro j hj
            have hj' : boolGateReads
                (parallelBoolGate copy (C.gate g)) j := by
              simpa only [P, parallelBoolCircuit, address,
                Equiv.symm_apply_apply] using hj
            obtain ⟨source, hread, rfl⟩ :=
              parallelBoolGate_reads copy (C.gate g) j hj'
            have hlt : source.val < g.val :=
              boolGateReads_lt_of_wellScoped g (C.gate g)
                (hC g) source hread
            have hrec := ih source.val (by omega) source rfl
            rw [heval source]
            exact hrec
        change value (boolBlockGateWire P (finProdFinEquiv (copy, g))) =
          pureBit (P.evalGate allBits (finProdFinEquiv (copy, g))) at hlocal
        rw [heval g] at hlocal
        exact hlocal
  intro g
  exact hstrong g.val g rfl

/-- The designated output word of a good copy is the source circuit's
Boolean output word. -/
theorem parallelBoolPureCircuit_goodCopy_output
    {inputs outputs gates K baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hC : C.WellScoped)
    (copyInput : Fin K → Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (value : Fin (baseWires + (K * gates) * 9) → PureValue)
    (hvalue : (parallelBoolPureCircuit K base C copyInput
      zero one).IsSolution value)
    (copy : Fin K) (bits : Fin inputs → Bool)
    (hinput : ∀ j,
      value (boolBlockWireCode baseWires (K * gates)
        (.inl (copyInput copy j))) = pureBit (bits j))
    (hzero : value (boolBlockWireCode baseWires (K * gates)
      (.inl zero)) = .zero)
    (hone : value (boolBlockWireCode baseWires (K * gates)
      (.inl one)) = .one)
    (o : Fin outputs) :
    value (boolBlockGateWire (parallelBoolCircuit K C)
      ((parallelBoolCircuit K C).output
        (finProdFinEquiv (copy, o)))) =
      pureBit (C.eval bits o) := by
  rw [parallelBoolCircuit_output]
  exact parallelBoolPureCircuit_goodCopy_gate base C hC
    copyInput zero one value hvalue copy bits hinput hzero hone
    (C.output o)

end FairDivision.FE.Hardness
