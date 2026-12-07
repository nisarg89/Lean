import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerPurificationBoolAssembly
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedUnaryMeaning
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryPointBits

/-!
# Concrete manuscript label stage after purification

The free unary roots, actual PURIFY chains, parallel Boolean simulator,
and corrected unary-label circuit are now one finite raw Pure-Circuit.
For every good copy, the selected label wire equals the promised
StrongSperner label at that copy's unary-decoded grid point. This is
the exact semantic premise used by the selection and feedback stage.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Gate count of the corrected unary label circuit. -/
def StrongSpernerCircuit.correctedUnaryGates
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : ℕ :=
  C.unaryRawGates + N * 4

/-- The concrete raw Pure-Circuit through all corrected label copies. -/
def freePurifyStrongSpernerCircuit
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) :
    PureCircuit
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9)
      (((11 + (N * M) * 2) + (N * M) * q) +
        ((q + 1) * C.correctedUnaryGates) * 9) :=
  freePurifyParallelBoolCircuit N M q N
    C.correctedUnaryGates
    (C.unaryCorrectedLabelCircuit hM)

/-- The combined concrete source array retains one producer per wire. -/
theorem freePurifyStrongSpernerCircuit_producerWellFormed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) :
    (freePurifyStrongSpernerCircuit C hM q).ProducerWellFormed := by
  exact freePurifyParallelBoolCircuit_producerWellFormed
    N M q N C.correctedUnaryGates
    (C.unaryCorrectedLabelCircuit hM)
    (C.unaryCorrected_wellScoped hM)

/-- Restrict a full source value to its old free-root and PURIFY wires. -/
def freePurifyStrongSpernerBaseValue
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9) → PureValue) :
    Fin ((12 + (N * M) * 2) + (N * M) * (q * 2)) → PureValue :=
  freePurifyParallelBaseValues (outputs := N) value

/-- The original unary bits of a numbered copy, after decoding its
pure three-valued leaf values to Boolean bits. -/
def freePurifyStrongSpernerCopyBits
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9) → PureValue)
    (copy : Fin (q + 1)) : Fin (N * M) → Bool :=
  fun j => decide
    (freePurifyStrongSpernerBaseValue C value
      (freePurifyCopyWire (finProdFinEquiv.symm j) copy) = .one)

/-- The mathematical unary-decoded point of a numbered copy. -/
def freePurifyStrongSpernerCopyPoint
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9) → PureValue)
    (copy : Fin (q + 1)) : Fin N → Fin M :=
  unaryPoint hM
    (fun k i j =>
      purifyChainFamilyCopies
        (purifyChainStageWire freeUnaryRoot)
        purifyChainLeafWire
        (freePurifyStrongSpernerBaseValue C value)
        (i, j) k)
    copy

/-- A good copy's Boolean input bits and its three-valued leaves
represent the same unary grid point. -/
theorem freePurifyStrongSperner_goodCopy_point
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9) → PureValue)
    (copy : Fin (q + 1))
    (hgood : copy ∈ goodPurificationCopies (q + 1)
      (purifyChainFamilyCopies
        (purifyChainStageWire freeUnaryRoot)
        purifyChainLeafWire
        (freePurifyStrongSpernerBaseValue C value))) :
    freePurifyStrongSpernerCopyPoint C hM value copy =
      unaryBooleanPoint hM
        (freePurifyStrongSpernerCopyBits C value copy) := by
  apply unaryPoint_eq_unaryBooleanPoint_of_pure
  intro i j
  let baseValue := freePurifyStrongSpernerBaseValue C value
  have hpure :
      (purifyChainFamilyCopies
        (purifyChainStageWire freeUnaryRoot)
        purifyChainLeafWire baseValue (i, j) copy).IsPure :=
    (Finset.mem_filter.mp hgood).2 (i, j)
  have hleaf := freePurifyCopyWire_value baseValue (i, j) copy
  have hleafPure :
      (baseValue (freePurifyCopyWire (i, j) copy)).IsPure := by
    rw [hleaf]
    exact hpure
  have hbit := PureValue.eq_pureBit_of_isPure
    (baseValue (freePurifyCopyWire (i, j) copy)) hleafPure
  simpa [freePurifyStrongSpernerCopyBits, baseValue] using
    hleaf.symm.trans hbit

/-- The actual finite raw source array has at least `K-NM` good
copies, where `K=q+1`. -/
theorem freePurifyStrongSperner_goodCopies_card_ge
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9) → PureValue)
    (hvalue : (freePurifyStrongSpernerCircuit
      C hM q).IsSolution value) :
    (q + 1) - N * M ≤
      (goodPurificationCopies (q + 1)
        (purifyChainFamilyCopies
          (purifyChainStageWire freeUnaryRoot)
          purifyChainLeafWire
          (freePurifyStrongSpernerBaseValue C value))).card := by
  exact (freePurifyParallelBoolCircuit_goodCopies
    (C.unaryCorrectedLabelCircuit hM)
    value hvalue).2

/-- At every good copy, each designated source output wire is the
promised StrongSperner label at its decoded point. -/
theorem freePurifyStrongSperner_goodCopy_label
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9) → PureValue)
    (hvalue : (freePurifyStrongSpernerCircuit
      C hM q).IsSolution value)
    (copy : Fin (q + 1))
    (hgood : copy ∈ goodPurificationCopies (q + 1)
      (purifyChainFamilyCopies
        (purifyChainStageWire freeUnaryRoot)
        purifyChainLeafWire
        (freePurifyStrongSpernerBaseValue C value)))
    (i : Fin N) :
    value (boolBlockGateWire
      (parallelBoolCircuit (q + 1)
        (C.unaryCorrectedLabelCircuit hM))
      ((parallelBoolCircuit (q + 1)
        (C.unaryCorrectedLabelCircuit hM)).output
        (finProdFinEquiv (copy, i)))) =
      pureBit ((C.promisedLabel hM).label
        (freePurifyStrongSpernerCopyPoint C hM value copy) i) := by
  have hout := freePurifyParallelBoolCircuit_goodCopy_output
    (C.unaryCorrectedLabelCircuit hM)
    (C.unaryCorrected_wellScoped hM)
    value hvalue copy hgood i
  rw [C.unaryCorrectedLabelCircuit_eval hM] at hout
  rw [freePurifyStrongSperner_goodCopy_point
    C hM value copy hgood]
  exact hout

end FairDivision.FE.Hardness
