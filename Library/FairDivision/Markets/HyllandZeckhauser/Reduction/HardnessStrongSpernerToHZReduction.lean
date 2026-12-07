import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableAnswer
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessClaimThreePublicMarketMachine
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSourceSize
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitAnswerWord
import Mathlib.Tactic

/-!
# StrongSperner to the released three-value HZ search relation

This composes the manuscript's concrete label-copy/sorter/feedback
source with the fixed-scale Pure-Circuit-to-market machine. The source
word is produced by the executable finite-search circuit. The answer
map first decodes the Pure-Circuit assignment obtained from an HZ
answer, then extracts the manuscript's two-sign good-copy witness.
The semantic result is stated for every accepted HZ answer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The all-word market machine applied to the paper's executable
restricted Pure-Circuit source word. -/
noncomputable def strongSpernerToHZMarketWord
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) : List Bool :=
  CircuitMarketAllWordPublicTM2.marketBits
    claimThreeReleaseScale
    (strongSpernerRestrictedPaperSourceBits C hN hM)

/-- The restricted source has a positive size, including its explicit
fanout closure and sink gates. -/
theorem strongSpernerRestrictedPaperCircuit_positive
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    0 < (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount +
        (strongSpernerPaperCircuit C hN hM).fanoutClosedGateCount * 4 := by
  unfold PureCircuit.fanoutClosedWireCount
  omega

/-- On the concrete promised source, the released market machine
agrees with the semantic Pure-Circuit-to-HZ word transform. -/
theorem strongSpernerToHZMarketWord_eq_transform
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    strongSpernerToHZMarketWord C hN hM =
      pureCircuitWordToOffsetHZMarketWord
        claimThreeReleaseScale
        (strongSpernerRestrictedPaperSourceBits C hN hM) := by
  let D := strongSpernerRestrictedPaperCircuit C hN hM
  have hD : D.WellFormed :=
    strongSpernerRestrictedPaperCircuit_wellFormed C hN hM
  have hpos : 0 <
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount +
      (strongSpernerPaperCircuit C hN hM).fanoutClosedGateCount * 4 :=
    strongSpernerRestrictedPaperCircuit_positive C hN hM
  have hsource : strongSpernerRestrictedPaperSourceBits
      C hN hM = pureCircuitBits D :=
    strongSpernerRestrictedPaperSourceBits_eq_semantic
      C hN hM
  rw [hsource]
  calc
    strongSpernerToHZMarketWord C hN hM =
        FairDivision.FE.rationalInstanceBits
          (claimThreeReleaseScale.marketValueFinOffset
            (thresholdGraphOfPureCircuit D)
            (thresholdGraphOfPureCircuit_isAdmissible
              D hpos hD)) := by
      simpa only [strongSpernerToHZMarketWord, hsource] using
        ClaimThreePublicMarketMachine.promised_instance_word
          D hD hpos
    _ = pureCircuitWordToOffsetHZMarketWord
        claimThreeReleaseScale (pureCircuitBits D) :=
      (pureCircuitWordToOffsetHZMarketWord_on_canonical
        claimThreeReleaseScale D hD hpos).symm

/-- The complete market word has an explicit polynomial-size envelope
in the length of the finite restricted source word. -/
theorem strongSpernerToHZMarketWord_length_le_source
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    let L := (strongSpernerRestrictedPaperSourceBits
      C hN hM).length
    let B := claimThreeReleaseScale.perVertexBuyerBound
    let Q := 12 * L + 1 + (6 * L) * (6 * L)
    (strongSpernerToHZMarketWord C hN hM).length ≤
      4 * (Q * B) + 2 +
        ((Q * B) * (Q * B)) *
          threeValueEntryBitBudget := by
  dsimp only
  rw [strongSpernerToHZMarketWord_eq_transform]
  exact pureCircuitWordToOffsetHZMarketWord_length_le_polynomial_total
    claimThreeReleaseScale
    (strongSpernerRestrictedPaperSourceBits C hN hM)

/-- One explicit polynomial in the unary source parameters and
Boolean gate count bounding the final market word. -/
def strongSpernerToHZMarketBitBudget
    (N M gates : ℕ) : ℕ :=
  let L := 500 *
    (StrongSpernerPaperSourceSize.rawGateBudget N M gates + 1) ^ 2
  let B := claimThreeReleaseScale.perVertexBuyerBound
  let Q := 12 * L + 1 + (6 * L) * (6 * L)
  4 * (Q * B) + 2 +
    ((Q * B) * (Q * B)) * threeValueEntryBitBudget

/-- The complete released market word is bounded by that polynomial
in the source dimension, unary side length, and Boolean gate count. -/
theorem strongSpernerToHZMarketWord_length_le_budget
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerToHZMarketWord C hN hM).length ≤
      strongSpernerToHZMarketBitBudget N M gates := by
  let L := (strongSpernerRestrictedPaperSourceBits
    C hN hM).length
  let S := 500 *
    (StrongSpernerPaperSourceSize.rawGateBudget N M gates + 1) ^ 2
  let B := claimThreeReleaseScale.perVertexBuyerBound
  let Q := 12 * L + 1 + (6 * L) * (6 * L)
  let Qmax := 12 * S + 1 + (6 * S) * (6 * S)
  have hL : L ≤ S :=
    StrongSpernerPaperSourceSize.computableRestrictedPaperSourceBits_length_le_budget
        C hN hM
  have h6 : 6 * L ≤ 6 * S := Nat.mul_le_mul_left 6 hL
  have h6sq : (6 * L) * (6 * L) ≤
      (6 * S) * (6 * S) := Nat.mul_le_mul h6 h6
  have hQ : Q ≤ Qmax := by
    dsimp [Q, Qmax]
    omega
  have hQB : Q * B ≤ Qmax * B :=
    Nat.mul_le_mul_right B hQ
  have hQBsquare : (Q * B) * (Q * B) ≤
      (Qmax * B) * (Qmax * B) :=
    Nat.mul_le_mul hQB hQB
  have hcost : ((Q * B) * (Q * B)) *
      threeValueEntryBitBudget ≤
      ((Qmax * B) * (Qmax * B)) *
        threeValueEntryBitBudget :=
    Nat.mul_le_mul_right _ hQBsquare
  have hfront : 4 * (Q * B) ≤ 4 * (Qmax * B) :=
    Nat.mul_le_mul_left 4 hQB
  have hword := strongSpernerToHZMarketWord_length_le_source
    C hN hM
  dsimp only at hword
  dsimp [strongSpernerToHZMarketBitBudget, L, S,
    B, Q, Qmax] at *
  omega

/-- Every accepted market answer recovers a satisfying assignment
word for the paper's restricted Pure-Circuit source. -/
theorem strongSpernerToHZ_pureCircuitAnswer
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (answer : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (strongSpernerToHZMarketWord C hN hM) answer) :
    (strongSpernerRestrictedPaperCircuit C hN hM).IsSolutionWord
        (offsetHZToPureCircuitAnswerWord
          claimThreeReleaseScale
          (strongSpernerRestrictedPaperSourceBits
            C hN hM, answer)) := by
  let D := strongSpernerRestrictedPaperCircuit C hN hM
  have hD : D.WellFormed :=
    strongSpernerRestrictedPaperCircuit_wellFormed C hN hM
  have hpos : 0 <
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount +
      (strongSpernerPaperCircuit C hN hM).fanoutClosedGateCount * 4 :=
    strongSpernerRestrictedPaperCircuit_positive C hN hM
  have hword : strongSpernerRestrictedPaperSourceBits
      C hN hM = pureCircuitBits D :=
    strongSpernerRestrictedPaperSourceBits_eq_semantic
      C hN hM
  rw [hword]
  apply ClaimThreePublicMarketMachine.accepted_answer_sound
    D hD hpos answer
  simpa only [strongSpernerToHZMarketWord, hword] using
    haccepted

/-- The market word produced from a promised StrongSperner circuit
has the manuscript's restricted three-value rational instance form. -/
theorem strongSpernerToHZMarketWord_source_promise
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    let D := strongSpernerRestrictedPaperCircuit C hN hM
    let G := thresholdGraphOfPureCircuit D
    ∃ u : Fin (claimThreeReleaseScale.marketSize G) →
        Fin (claimThreeReleaseScale.marketSize G) → ℚ,
      strongSpernerToHZMarketWord C hN hM =
        FairDivision.FE.rationalInstanceBits u ∧
      RestrictedHZThreeValuePromise u := by
  dsimp only
  let D := strongSpernerRestrictedPaperCircuit C hN hM
  have hD : D.WellFormed :=
    strongSpernerRestrictedPaperCircuit_wellFormed C hN hM
  have hpos : 0 <
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount +
      (strongSpernerPaperCircuit C hN hM).fanoutClosedGateCount * 4 :=
    strongSpernerRestrictedPaperCircuit_positive C hN hM
  obtain ⟨u, hu, hp⟩ :=
    ClaimThreePublicMarketMachine.promised_source_promise
      D hD hpos
  refine ⟨u, ?_, hp⟩
  simpa only [strongSpernerToHZMarketWord,
    strongSpernerRestrictedPaperSourceBits_eq_semantic]
    using hu

/-- The paper's answer transform on an arbitrary market-answer word.
The malformed branch is explicit; soundness only requires accepted
market answers. -/
def strongSpernerToHZAnswerWord
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (answer : List Bool) : List Bool :=
  let raw := offsetHZToPureCircuitAnswerWord
    claimThreeReleaseScale
    (strongSpernerRestrictedPaperSourceBits C hN hM, answer)
  match decodePureAssignmentWord
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount raw with
  | none => []
  | some value => C.restrictedPaperFirstSignWordFin hN hM value

/-- The composed market reduction is sound for every accepted HZ
answer, with no choice of a preferred equilibrium. -/
theorem strongSpernerToHZAnswerWord_sound
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (answer : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (strongSpernerToHZMarketWord C hN hM) answer) :
    (C.promisedLabel hM).IsTwoSignAnswerWord
      (strongSpernerToHZAnswerWord C hN hM answer) := by
  let raw := offsetHZToPureCircuitAnswerWord
    claimThreeReleaseScale
    (strongSpernerRestrictedPaperSourceBits C hN hM, answer)
  have hsource :
      (strongSpernerRestrictedPaperCircuit C hN hM).IsSolutionWord raw := by
    exact strongSpernerToHZ_pureCircuitAnswer
      C hN hM answer haccepted
  have hphysical :
      (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolutionWord raw :=
    (congrArg (fun circuit => circuit.closedCircuit.IsSolutionWord raw)
      (strongSpernerPaperCircuitFin_eq C hN hM)).mpr hsource
  obtain ⟨value, hraw, hvalue⟩ := hphysical
  have hdecode : decodePureAssignmentWord
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount raw = some value := by
    rw [hraw]
    exact decodePureAssignmentWord_roundtrip _ _
  simp only [strongSpernerToHZAnswerWord, raw, hdecode]
  exact C.restrictedPaperFirstSignWordFin_sound
    hN hM value hvalue

/-- The total answer transformer emits either the fixed-size
`2N` witness word or the empty invalid-answer marker. -/
theorem strongSpernerToHZAnswerWord_length_le
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (answer : List Bool) :
    (strongSpernerToHZAnswerWord C hN hM answer).length ≤
      (N + N) * (N * strongSpernerCoordBitBudget M) := by
  unfold strongSpernerToHZAnswerWord
  cases hdecode : decodePureAssignmentWord
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount
      (offsetHZToPureCircuitAnswerWord
        claimThreeReleaseScale
        (strongSpernerRestrictedPaperSourceBits
          C hN hM, answer)) with
  | none => simp [hdecode]
  | some value =>
      simpa only [hdecode] using
        C.restrictedPaperFirstSignWordFin_length_le
          hN hM value

end FairDivision.FE.Hardness
