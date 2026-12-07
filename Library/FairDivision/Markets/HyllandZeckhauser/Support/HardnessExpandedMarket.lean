import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCounts
import Mathlib.Data.Fintype.EquivFin

/-!
# The expanded market in the robust hardness reduction

The two finite sum types name the paper's three agent populations and
three good populations. Source agents and goods have `k` copies each;
the interpolation index enumerates the `2T-1` intermediate valuations
for each source agent. A later finite-type equivalence will transport
this market to the square `Fin A` interface used by the allocation and
supporting-price lemmas.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Original copies, additional reference agents, and interpolation agents. -/
abbrev ExpandedAgent (n k T : ℕ) :=
  ((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕
    (Fin n × Fin (2 * T - 1))

/-- Original copies, universally desirable goods, and all-zero goods. -/
abbrev ExpandedGood (n k T d : ℕ) :=
  ((Fin n × Fin k) ⊕ Fin (universalGoodCount n k d)) ⊕
    Fin (zeroGoodCount n k T d)

/-- The named agent populations have the manuscript's size `A`. -/
theorem expandedAgent_card (n k T : ℕ) :
    Fintype.card (ExpandedAgent n k T) = expandedAgentCount n k T := by
  simp [ExpandedAgent, expandedAgentCount, interpolationCount] <;> ring

/-- The named good populations have the same size as the agents. -/
theorem expandedGood_card (n k T d : ℕ) :
    Fintype.card (ExpandedGood n k T d) = expandedAgentCount n k T := by
  rw [← expandedGoodCount_eq_agentCount n k T d]
  simp [ExpandedGood, expandedGoodCount] <;> ring

/-- A fixed finite reindexing makes the expanded agents compatible with
the square matching-market interface. -/
noncomputable def expandedAgentEquivFin (n k T : ℕ) :
    ExpandedAgent n k T ≃ Fin (expandedAgentCount n k T) :=
  Fintype.equivFinOfCardEq (expandedAgent_card n k T)

/-- The corresponding finite reindexing of expanded goods. The eventual
computational reduction will use an explicit coding instead. -/
noncomputable def expandedGoodEquivFin (n k T d : ℕ) :
    ExpandedGood n k T d ≃ Fin (expandedAgentCount n k T) :=
  Fintype.equivFinOfCardEq (expandedGood_card n k T d)

/-- The one varying nonzero level in an interpolation agent's row. -/
noncomputable def interpolationLevel (T : ℕ) (t : Fin (2 * T - 1)) : ℝ :=
  if t.val < T then ((t.val + 1 : ℕ) : ℝ) / (T : ℝ)
  else ((t.val + 1 - T : ℕ) : ℝ) / (2 * (T : ℝ))

/-- Original-good value at the `t`-th intermediate valuation. The first
stage raises high goods from zero to one; the second raises middle goods
from zero to one half. -/
noncomputable def interpolationValue (T : ℕ) (t : Fin (2 * T - 1))
    (v : ℝ) : ℝ :=
  if t.val < T then
    if v = 1 then interpolationLevel T t else 0
  else if v = 1 then 1
  else if v = 1 / 2 then interpolationLevel T t
  else 0

/-- Every intermediate row has at most the three values `0`, its current
level, and `1`, even after adding universally desirable goods. -/
theorem interpolationValue_threeLevels (T : ℕ)
    (t : Fin (2 * T - 1)) (v : ℝ) :
    interpolationValue T t v = 0 ∨
      interpolationValue T t v = interpolationLevel T t ∨
      interpolationValue T t v = 1 := by
  by_cases hphase : t.val < T
  · by_cases hv : v = 1
    · exact Or.inr (Or.inl (by simp [interpolationValue, hphase, hv]))
    · exact Or.inl (by simp [interpolationValue, hphase, hv])
  · by_cases hv : v = 1
    · exact Or.inr (Or.inr (by simp [interpolationValue, hphase, hv]))
    · by_cases hm : v = 1 / 2
      · exact Or.inr (Or.inl (by simp [interpolationValue, hphase, hv, hm]))
      · exact Or.inl (by
          simp only [interpolationValue, if_neg hphase, if_neg hv, if_neg hm])

/-- The manuscript's expanded utility table, before reindexing the two
finite populations by a common `Fin A`. -/
noncomputable def expandedValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) : ℝ :=
  match g with
  | .inl (.inl (h, _)) =>
      match a with
      | .inl (.inl (i, _)) => u i h
      | .inl (.inr _) => 0
      | .inr (i, t) => interpolationValue T t (u i h)
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- The whole expanded market retains at most three item values per
agent. The middle level may vary across interpolation agents but always
belongs to the fixed `1/(2T)` grid (proved separately). -/
theorem expandedValue_threeLevels {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (a : ExpandedAgent n k T) :
    ∃ r : ℝ, ∀ g : ExpandedGood n k T d,
      expandedValue u a g = 0 ∨ expandedValue u a g = r ∨
        expandedValue u a g = 1 := by
  rcases a with (a | a)
  · rcases a with (a | a)
    · rcases a with ⟨i, _⟩
      refine ⟨1 / 2, ?_⟩
      intro g
      rcases g with (g | g)
      · rcases g with (g | g)
        · simpa [expandedValue] using hsource i g.1
        · simp [expandedValue]
      · simp [expandedValue]
    · refine ⟨0, ?_⟩
      intro g
      rcases g with (g | g)
      · rcases g with (g | g) <;> simp [expandedValue]
      · simp [expandedValue]
  · rcases a with ⟨i, t⟩
    refine ⟨interpolationLevel T t, ?_⟩
    intro g
    rcases g with (g | g)
    · rcases g with (g | g)
      · simpa [expandedValue] using
          interpolationValue_threeLevels T t (u i g.1)
      · simp [expandedValue]
    · simp [expandedValue]

/-- Square-array presentation of the expanded market for the
mathematical matching and duality lemmas. The computational reduction
will provide a concrete index encoding instead of this choice-based one. -/
noncomputable def expandedSquareValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i g : Fin (expandedAgentCount n k T)) : ℝ :=
  expandedValue u
    ((expandedAgentEquivFin n k T).symm i)
    ((expandedGoodEquivFin n k T d).symm g)

/-- The three-value property survives reindexing to a square table. -/
theorem expandedSquareValue_threeLevels {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i : Fin (expandedAgentCount n k T)) :
    ∃ r : ℝ, ∀ g : Fin (expandedAgentCount n k T),
      expandedSquareValue (d := d) u i g = 0 ∨
      expandedSquareValue (d := d) u i g = r ∨
      expandedSquareValue (d := d) u i g = 1 := by
  obtain ⟨r, hr⟩ := expandedValue_threeLevels (d := d) u hsource
    ((expandedAgentEquivFin n k T).symm i)
  exact ⟨r, fun g => hr ((expandedGoodEquivFin n k T d).symm g)⟩

/-- Original copies retain the source valuation on every original
copy of a good. -/
theorem expandedValue_original {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (i h : Fin n) (a c : Fin k) :
    expandedValue u
      (Sum.inl (Sum.inl (i, a)) : ExpandedAgent n k T)
      (Sum.inl (Sum.inl (h, c)) : ExpandedGood n k T d) = u i h := by
  rfl

/-- Additional reference agents value every original good at zero. -/
theorem expandedValue_reference {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (i h : Fin n) (a c : Fin k) :
    expandedValue u
      (Sum.inl (Sum.inr (i, a)) : ExpandedAgent n k T)
      (Sum.inl (Sum.inl (h, c)) : ExpandedGood n k T d) = 0 := by
  rfl

/-- Copies of one source agent have identical full valuation rows. -/
theorem expandedValue_originalCopies_identical {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (i : Fin n) (a b : Fin k)
    (g : ExpandedGood n k T d) :
    expandedValue u (Sum.inl (Sum.inl (i, a))) g =
      expandedValue u (Sum.inl (Sum.inl (i, b))) g := by
  rcases g with (g | g)
  · rcases g with (g | g) <;> rfl
  · rfl

/-- All additional reference agents have one identical valuation row. -/
theorem expandedValue_references_identical {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i j : Fin n) (a b : Fin k)
    (g : ExpandedGood n k T d) :
    expandedValue u (Sum.inl (Sum.inr (i, a))) g =
      expandedValue u (Sum.inl (Sum.inr (j, b))) g := by
  rcases g with (g | g)
  · rcases g with (g | g) <;> rfl
  · rfl

/-- All agents value each universally desirable good at one. -/
theorem expandedValue_universal {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (a : ExpandedAgent n k T)
    (h : Fin (universalGoodCount n k d)) :
    expandedValue u a (.inl (.inr h)) = 1 := by
  rfl

/-- Every agent values each balancing all-zero good at zero. -/
theorem expandedValue_zero {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (a : ExpandedAgent n k T)
    (h : Fin (zeroGoodCount n k T d)) :
    expandedValue u a (.inr h) = 0 := by
  rfl

end FairDivision.FE.Hardness
