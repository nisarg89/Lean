import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparator

/-!
# Pure-output invariant through a fixed comparator network

Every step is a fixed pair of wire positions. The ideal network uses min/max
on `zero < garbage < one`; an actual three-value run may choose any outputs
satisfying robust AND/OR. Pure ideal outputs stay equal to actual outputs.
This is the invariant used in the paper's Sorting Lemma. Correctness and
polynomial size of a concrete fixed sorting network are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A comparator's two fixed wire locations. -/
structure ComparatorStep (K : ℕ) where
  low : Fin K
  high : Fin K
  distinct : low ≠ high

/-- The deterministic state update in the ideal comparator network. -/
def ComparatorStep.idealStep {K : ℕ} (g : ComparatorStep K)
    (x : Fin K → PureValue) : Fin K → PureValue :=
  Function.update
    (Function.update x g.low (idealMin (x g.low) (x g.high)))
    g.high (idealMax (x g.low) (x g.high))

/-- The relation imposed by the real AND/OR comparator; other wires persist. -/
def ComparatorStep.ActualStep {K : ℕ} (g : ComparatorStep K)
    (x y : Fin K → PureValue) : Prop :=
  RobustAnd (x g.low) (x g.high) (y g.low) ∧
  RobustOr (x g.low) (x g.high) (y g.high) ∧
  ∀ i, i ≠ g.low → i ≠ g.high → y i = x i

/-- The comparator step preserves all pure ideal wire values. -/
theorem ComparatorStep.pureAgreement_step {K : ℕ} (g : ComparatorStep K)
    (ideal actual next : Fin K → PureValue)
    (hbefore : ∀ i, PureAgreement (ideal i) (actual i))
    (hstep : g.ActualStep actual next) :
    ∀ i, PureAgreement (g.idealStep ideal i) (next i) := by
  intro i
  obtain ⟨hand, hor, hother⟩ := hstep
  have hcmp := robustComparator_preserves_pure
    (ideal g.low) (ideal g.high) (actual g.low) (actual g.high)
    (next g.low) (next g.high) (hbefore g.low) (hbefore g.high)
    hand hor
  by_cases hlo : i = g.low
  · subst i
    simpa [ComparatorStep.idealStep, Function.update_of_ne, g.distinct] using hcmp.1
  by_cases hhi : i = g.high
  · subst i
    simpa [ComparatorStep.idealStep] using hcmp.2
  have heq := hother i hlo hhi
  simpa [ComparatorStep.idealStep, Function.update_of_ne, hlo, hhi, heq] using
    hbefore i

/-- A finite run of actual robust comparators through a fixed network. -/
inductive ComparatorRun {K : ℕ} :
    List (ComparatorStep K) → (Fin K → PureValue) →
      (Fin K → PureValue) → Prop where
  | nil (x : Fin K → PureValue) : ComparatorRun [] x x
  | cons {g : ComparatorStep K} {gs : List (ComparatorStep K)}
      {x y z : Fin K → PureValue} :
      g.ActualStep x y → ComparatorRun gs y z → ComparatorRun (g :: gs) x z

/-- Evaluation of the same network with ideal min/max comparators. -/
def idealNetwork {K : ℕ} : List (ComparatorStep K) →
    (Fin K → PureValue) → (Fin K → PureValue)
  | [], x => x
  | g :: gs, x => idealNetwork gs (g.idealStep x)

/-- The pointwise pure-output invariant survives every comparator in a run. -/
theorem ComparatorRun.pureAgreement {K : ℕ}
    {gs : List (ComparatorStep K)} {actual final : Fin K → PureValue}
    (run : ComparatorRun gs actual final) :
    ∀ ideal : Fin K → PureValue,
      (∀ i, PureAgreement (ideal i) (actual i)) →
      ∀ i, PureAgreement (idealNetwork gs ideal i) (final i) := by
  induction run with
  | nil x =>
      intro ideal hbefore i
      simpa [idealNetwork] using hbefore i
  | @cons g gs x y z hstep hrun ih =>
      intro ideal hbefore i
      have hnext := g.pureAgreement_step ideal x y hbefore hstep
      simpa [idealNetwork] using ih (g.idealStep ideal) hnext i

end FairDivision.FE.Hardness
