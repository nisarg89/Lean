import ComparatorChallenges.AdditamentCoreReference.Definitions

/-! Frozen theorem statements and interpreting declarations for Core with Additaments
for Additive Elections. The reviewed election, quota, blocking, entropy, and ordinal
definitions are declared independently of the proof modules. The revised computation
contract includes the rational input encoding and the semantics of the scalar/address RAM.

The final six declarations record reference signatures for comparison with the certificate
in a separate Lean environment. The certificate has its own transitive axiom audit.
-/

set_option autoImplicit false

namespace AdditamentPB.Spec

/-- Simultaneous Droop guarantees and the exact unit-cost committee size. -/
def theorem1 : Prop :=
  ∀ {n m : ℕ} (E : Election n m), ∃ W : Finset (Fin m),
    E.additamentCorePlus .droop 1 W ∧ E.lindahl1 6 W ∧
      E.coreUpToOne .droop W ∧ E.justifiedCore .droop 6 W ∧
      (E.approval → E.approvalCorePlus .droop W) ∧
      (∀ k : ℕ, E.unitCosts → E.budget = (k : ℝ) → k ≤ m → W.card = k)

/-- Personalized prices give factor four at the Droop quota. -/
def theorem2 : Prop :=
  ∀ {n m : ℕ} (E : Election n m), ∃ W : Finset (Fin m),
    E.lindahl1 4 W ∧ E.justifiedCore .droop 4 W

/-- Budget 34 witnesses failure at every admissible factor below two. -/
def theorem3 : Prop :=
  ∀ {α : ℝ}, 1 ≤ α → α < 2 →
    ∃ (n m : ℕ) (E : Election n m), E.unitCosts ∧ E.budget = 34 ∧
      ∀ W, E.feasible W → ∃ S T, Disjoint W T ∧
        E.affordableCommittee .hare S T ∧ E.affordableCommittee .droop S T ∧
        E.blocksCommittee W S T (fun i => E.favoriteIn i W T) α

/-- A uniform factor below four implies undominated k-sets. -/
def theorem4 : Prop :=
  ∀ {α : ℝ}, 1 ≤ α → α < 4 →
    (∀ (n m : ℕ) (E : Election n m), E.unitCosts → ∃ W, E.justifiedCore .hare α W) →
    ∀ {n m k : ℕ} (P : Ordinal.Profile n m), 0 < n → 0 < k → k ≤ m →
      ∃ H : Finset (Fin m), H.card = k ∧ Ordinal.Undominated P ((4 : ℝ) / (k : ℝ)) H

/-- Every ordinary harmonic-entropy winner meets both Hare guarantees, and the factor is tight. -/
def theorem5 : Prop :=
  entropyConstant = 3 / (Real.pi ^ 2 - 6) ∧ entropyConstant < (0.776 : ℝ) ∧
    (∀ {n m : ℕ} (E : Election n m), ∃ W, E.HarmonicWinner W) ∧
    (∀ {n m : ℕ} (E : Election n m) (W : Finset (Fin m)), E.HarmonicWinner W →
      E.coreUpToOne .hare W ∧ E.additamentCore .hare (1 + entropyConstant) W) ∧
    ∀ {α : ℝ}, 1 ≤ α → α < 1 + entropyConstant →
      ∃ (n m : ℕ) (E : Election n m) (W : Finset (Fin m)),
        2 ≤ n ∧
        (∀ i c, E.utility i c = 0 ∨ E.utility i c = 1 / (n : ℝ) ∨ E.utility i c = 1) ∧
        (∀ c, E.cost c = 1 ∨ E.cost c = (n : ℝ)) ∧
        E.HarmonicWinner W ∧ (∀ Z, E.HarmonicWinner Z → Z = W) ∧
        ¬ E.additamentCore .hare α W

/-- The algorithm returns one committee meeting both quotas, with both complexity bounds. -/
def theorem6 : Prop := ComputesSimultaneousQuotas

end AdditamentPB.Spec

namespace AdditamentPB

theorem theorem1 : Spec.theorem1 := by sorry

theorem theorem2 : Spec.theorem2 := by sorry

theorem theorem3 : Spec.theorem3 := by sorry

theorem theorem4 : Spec.theorem4 := by sorry

theorem theorem5 : Spec.theorem5 := by sorry

theorem theorem6 : Spec.theorem6 := by sorry

end AdditamentPB
