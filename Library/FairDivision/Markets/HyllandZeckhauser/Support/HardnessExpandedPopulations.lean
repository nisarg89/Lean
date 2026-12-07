import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCoding
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessUniversalMass
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessUniversalCountRatio

/-!
# Named populations in the explicitly indexed expanded market

The finite images identify the additional reference agents and the
universally desirable goods inside the square market. These are the
sets used in the first utility-gap estimate, so their membership and
size must follow from the actual market construction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The `kn` additional reference agents in the explicit square coding. -/
def expandedReferenceSet (n k T : ℕ) :
    Finset (Fin (expandedAgentCount n k T)) :=
  Finset.univ.image (fun a : Fin n × Fin k =>
    expandedAgentCode n k T (Sum.inl (Sum.inr a)))

/-- All universally desirable goods in the explicit square coding. -/
def expandedUniversalSet (n k T d : ℕ) :
    Finset (Fin (expandedAgentCount n k T)) :=
  Finset.univ.image (fun g : Fin (universalGoodCount n k d) =>
    expandedGoodCode n k T d (Sum.inl (Sum.inr g)))

/-- There are exactly `kn` additional reference agents. -/
theorem expandedReferenceSet_card (n k T : ℕ) :
    (expandedReferenceSet n k T).card = n * k := by
  classical
  unfold expandedReferenceSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have h' := (expandedAgentCode n k T).injective h
    simpa using h'

/-- The universal-good set has the stated cardinality. -/
theorem expandedUniversalSet_card (n k T d : ℕ) :
    (expandedUniversalSet n k T d).card =
      universalGoodCount n k d := by
  classical
  unfold expandedUniversalSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have h' := (expandedGoodCode n k T d).injective h
    simpa using h'

/-- Every added reference agent values precisely the universal goods
and no other goods. -/
theorem expandedReference_value_indicator {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (r : Fin n × Fin k)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inr r))) g =
        if g ∈ expandedUniversalSet n k T d then 1 else 0 := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((g' | g') | g')
  · rcases g' with ⟨h, c⟩
    simp [expandedSquareValueExplicit, expandedUniversalSet,
      expandedValue, code]
  · simp [expandedSquareValueExplicit, expandedUniversalSet,
      expandedValue, code]
  · simp [expandedSquareValueExplicit, expandedUniversalSet,
      expandedValue, code]

/-- The added reference agent's value of an allocation row is exactly
the row's mass of universally desirable goods. -/
theorem expandedReference_crossValue_eq_bundleMass {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (r : Fin n × Fin k) (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inr r))) j =
        bundleMass x (expandedUniversalSet n k T d) j := by
  classical
  unfold crossValue bundleMass
  calc
    (∑ g : Fin (expandedAgentCount n k T),
      x j g * expandedSquareValueExplicit (d := d) u
        (expandedAgentCode n k T (Sum.inl (Sum.inr r))) g) =
        ∑ g : Fin (expandedAgentCount n k T),
          if g ∈ expandedUniversalSet n k T d then x j g else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        rw [expandedReference_value_indicator]
        split_ifs <;> simp
    _ = ∑ g ∈ expandedUniversalSet n k T d, x j g := by
      simp [Finset.sum_ite]

/-- The manuscript's universal-good mass bound instantiated on the
actual expanded market, with its exact reference-agent and good sets. -/
theorem expandedUniversalMass_le_theta_add_envy {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (e θ : ℝ) (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hn : 0 < n) (hk : 0 < k)
    (hratio : (universalGoodCount n k d : ℝ) ≤ (n * k : ℝ) * θ)
    (j : Fin (expandedAgentCount n k T)) :
    bundleMass x (expandedUniversalSet n k T d) j ≤ θ + e := by
  have hS : (expandedReferenceSet n k T).Nonempty := by
    apply Finset.card_pos.mp
    rw [expandedReferenceSet_card]
    exact Nat.mul_pos hn hk
  refine bundleMass_le_theta_add_envy_of_references
    (expandedSquareValueExplicit (d := d) u) x e θ hx hEF
    (expandedReferenceSet n k T) (expandedUniversalSet n k T d)
    hS ?_ ?_ j
  · intro r hr j
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hr
    rw [← ha]
    exact expandedReference_crossValue_eq_bundleMass u x a j
  · rw [expandedReferenceSet_card, expandedUniversalSet_card]
    simpa only [Nat.cast_mul] using hratio

end FairDivision.FE.Hardness
