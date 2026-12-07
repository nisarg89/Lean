import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedPopulations

/-!
# Lifting source groups through the explicit copy coding

The robust hardness construction has `k` copies of each source agent and
good. These finite images identify the copied groups inside the square
expanded market, retain exact cardinalities, and retain the original
valuation table on every original agent-good pair.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- All original-agent copies of a source subset. -/
def expandedOriginalAgentSet (n k T : ℕ) (S : Finset (Fin n)) :
    Finset (Fin (expandedAgentCount n k T)) :=
  (S.product (Finset.univ : Finset (Fin k))).image
    (fun a : Fin n × Fin k =>
      expandedAgentCode n k T (Sum.inl (Sum.inl a)))

/-- All original-good copies of a source subset. -/
def expandedOriginalGoodSet (n k T d : ℕ) (G : Finset (Fin n)) :
    Finset (Fin (expandedAgentCount n k T)) :=
  (G.product (Finset.univ : Finset (Fin k))).image
    (fun g : Fin n × Fin k =>
      expandedGoodCode n k T d (Sum.inl (Sum.inl g)))

/-- A source group of `|S|` agents has exactly `k|S|` original copies. -/
theorem expandedOriginalAgentSet_card (n k T : ℕ)
    (S : Finset (Fin n)) :
    (expandedOriginalAgentSet n k T S).card = S.card * k := by
  classical
  unfold expandedOriginalAgentSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have h' := (expandedAgentCode n k T).injective h
    simpa using h'

/-- A source good group of `|G|` goods has exactly `k|G|` copies. -/
theorem expandedOriginalGoodSet_card (n k T d : ℕ)
    (G : Finset (Fin n)) :
    (expandedOriginalGoodSet n k T d G).card = G.card * k := by
  classical
  unfold expandedOriginalGoodSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have h' := (expandedGoodCode n k T d).injective h
    simpa using h'

/-- The explicit square table restricts to the source table on original
agent and good copies. -/
theorem expandedSquareValueExplicit_original {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i h : Fin n) (a c : Fin k) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (h, c)))) =
        u i h := by
  simp [expandedSquareValueExplicit, expandedValue]

/-- The source reference-group supply ratio survives copying. -/
theorem expandedOriginalGroup_ratio {n k T d : ℕ}
    (S G : Finset (Fin n))
    (hsource : (G.card : ℝ) ≤ (S.card : ℝ) * (2 / 3 : ℝ)) :
    ((expandedOriginalGoodSet n k T d G).card : ℝ) ≤
      ((expandedOriginalAgentSet n k T S).card : ℝ) * (2 / 3 : ℝ) := by
  rw [expandedOriginalGoodSet_card, expandedOriginalAgentSet_card]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hprod := mul_nonneg (sub_nonneg.mpr hsource) hk
  push_cast
  nlinarith

/-- A source reference-group agent values precisely the copies of
its source group and the universal goods in the expanded table. -/
theorem expandedSourceReference_row_indicator {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i : Fin n) (a : Fin k) (G : Finset (Fin n))
    (hsource : ∀ h : Fin n, u i h = if h ∈ G then 1 else 0)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) g =
        (if g ∈ expandedOriginalGoodSet n k T d G then (1 : ℝ) else 0) +
          (if g ∈ expandedUniversalSet n k T d then (1 : ℝ) else 0) := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((g' | g') | g')
  · rcases g' with ⟨h, c⟩
    simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
      expandedUniversalSet, expandedValue, code, hsource h]
  · simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
      expandedUniversalSet, expandedValue, code]
  · simp [expandedSquareValueExplicit, expandedOriginalGoodSet,
      expandedUniversalSet, expandedValue, code]

/-- A row equal to the sum of two good-set indicators has value equal
to the sum of the corresponding bundle masses. This is the finite-sum
identity needed for source reference-group agents in the expanded market. -/
theorem crossValue_eq_twoBundleMasses_of_indicator {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (i j : Fin A) (G U : Finset (Fin A))
    (hrow : ∀ g, w i g =
      (if g ∈ G then (1 : ℝ) else 0) +
        (if g ∈ U then (1 : ℝ) else 0)) :
    crossValue w x i j = bundleMass x G j + bundleMass x U j := by
  classical
  unfold crossValue bundleMass
  calc
    (∑ g : Fin A, x j g * w i g) =
        ∑ g : Fin A,
          ((if g ∈ G then x j g else 0) +
            (if g ∈ U then x j g else 0)) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [hrow g]
      simp [mul_add, mul_ite]
    _ = (∑ g ∈ G, x j g) + (∑ g ∈ U, x j g) := by
      simp [Finset.sum_add_distrib]

/-- The copied source reference-group agent's bundle value splits into
reference-group good mass and universal-good mass. -/
theorem expandedSourceReference_crossValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (i : Fin n) (a : Fin k) (G : Finset (Fin n))
    (hsource : ∀ h : Fin n, u i h = if h ∈ G then 1 else 0)
    (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) j =
      bundleMass x (expandedOriginalGoodSet n k T d G) j +
        bundleMass x (expandedUniversalSet n k T d) j := by
  exact crossValue_eq_twoBundleMasses_of_indicator
    (expandedSquareValueExplicit (d := d) u) x
    (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) j
    (expandedOriginalGoodSet n k T d G)
    (expandedUniversalSet n k T d)
    (expandedSourceReference_row_indicator u i a G hsource)

end FairDivision.FE.Hardness
