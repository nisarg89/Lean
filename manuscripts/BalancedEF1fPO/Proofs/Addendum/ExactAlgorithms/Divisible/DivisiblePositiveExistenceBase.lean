import FairDivision.Markets.Matching.DivisibleSupportedFace

/-!
# Empty-item and one-agent bases for divisible EF+PO existence

The positive-goods pseudo-market theorem is only needed when there are at
least two agents and a nonempty item set. The degenerate instances admit
canonical equal-mass EF+PO allocations for arbitrary signed values.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- With no items, the empty fractional table is EF and Pareto optimal. -/
theorem exists_divisibleEFPO_empty {n : ℕ}
    (v : Fin n → Fin 0 → ℝ) :
    ∃ x : Fin n → Fin 0 → ℝ,
      IsEqualMassFractional x ∧ IsDivisibleEF v x ∧ IsDivisiblePO v x := by
  let x : Fin n → Fin 0 → ℝ := fun _ _ => 0
  refine ⟨x, ?_, ?_, ?_⟩
  · simp [IsEqualMassFractional, x]
  · simp [IsDivisibleEF, fractionalValue]
  · intro y hy hdom
    obtain ⟨_, i, hstrict⟩ := hdom
    simpa [fractionalValue] using hstrict

/-- With one agent, allocating every item to that agent is EF and Pareto
optimal; positivity of the values is unnecessary. -/
theorem exists_divisibleEFPO_one (m : ℕ)
    (v : Fin 1 → Fin m → ℝ) :
    ∃ x : Fin 1 → Fin m → ℝ,
      IsEqualMassFractional x ∧ IsDivisibleEF v x ∧ IsDivisiblePO v x := by
  let x : Fin 1 → Fin m → ℝ := fun _ _ => 1
  have hx : IsEqualMassFractional x := by
    refine ⟨?_, ?_, ?_⟩
    · intro i g
      simp [x]
    · intro g
      simp [x]
    · intro i
      simp [x]
  refine ⟨x, hx, ?_, ?_⟩
  · intro i j
    have hij : i = j := Subsingleton.elim i j
    subst j
    exact le_rfl
  · intro y hy hdom
    have hxy : y = x := by
      funext i g
      fin_cases i
      simpa [x] using hy.2.1 g
    obtain ⟨_, i, hstrict⟩ := hdom
    rw [hxy] at hstrict
    exact (lt_irrefl _) hstrict

end FairDivision.FE
