import FairDivision.Computation.Optimization.Prefixes.PrefixBest

/-!
# Interlacing from equality in a combined prefix envelope

A price-prefix maximum on two disjoint item lists dominates the sum of
prefix maxima chosen separately from each list. If the combined
`2ℓ`-prefix equals the sum of the two `ℓ`-prefixes, shifted choices of
`ℓ+1` and `ℓ-1` items give the interlacing inequalities for consecutive
prefix increments. This avoids any sorting implementation.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Candidate sublists of an arbitrary finite index type. -/
def finitePrefixCandidates {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (ℓ : ℕ) : Finset (Finset ι) :=
  X.powerset.filter (fun S => S.card ≤ ℓ)

theorem finitePrefixCandidates_nonempty {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (ℓ : ℕ) :
    (finitePrefixCandidates X ℓ).Nonempty := by
  refine ⟨∅, ?_⟩
  simp [finitePrefixCandidates]

/-- Best sum of at most `ℓ` entries of any finite list. -/
noncomputable def finitePrefixBest {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (X : Finset ι) (ℓ : ℕ) : ℝ :=
  (finitePrefixCandidates X ℓ).sup'
    (finitePrefixCandidates_nonempty X ℓ)
    (fun S => ∑ x ∈ S, u x)

/-- The generic prefix definition agrees with the price-prefix definition
used for finite item indices. -/
theorem finitePrefixBest_fin {m : ℕ}
    (p : Fin m → ℝ) (X : Finset (Fin m)) (ℓ : ℕ) :
    finitePrefixBest p X ℓ = prefixBest p X ℓ := by
  rfl

/-- A separated choice from each list is feasible for their disjoint
union's combined prefix maximum. -/
theorem separated_prefix_le_combined
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : α → ℝ) (v : β → ℝ)
    (X : Finset α) (Y : Finset β)
    (S : Finset α) (T : Finset β)
    (a b : ℕ)
    (hSX : S ⊆ X) (hScard : S.card ≤ a)
    (hTY : T ⊆ Y) (hTcard : T.card ≤ b) :
    (∑ x ∈ S, u x) + (∑ y ∈ T, v y) ≤
      finitePrefixBest (Sum.elim u v) (X.disjSum Y) (a + b) := by
  have hcandidate : S.disjSum T ∈
      finitePrefixCandidates (X.disjSum Y) (a + b) := by
    simp only [finitePrefixCandidates, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · exact Finset.disjSum_mono hSX hTY
    · rw [Finset.card_disjSum]
      omega
  calc
    (∑ x ∈ S, u x) + (∑ y ∈ T, v y) =
        ∑ z ∈ S.disjSum T, Sum.elim u v z := by
          rw [Finset.sum_disjSum]
          rfl
    _ ≤ finitePrefixBest (Sum.elim u v) (X.disjSum Y) (a + b) := by
          unfold finitePrefixBest
          rw [Finset.le_sup'_iff]
          exact ⟨S.disjSum T, hcandidate, le_rfl⟩

/-- The combined prefix maximum dominates independently optimal prefixes
of lengths `a` and `b`. -/
theorem separate_optima_le_combined
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : α → ℝ) (v : β → ℝ)
    (X : Finset α) (Y : Finset β) (a b : ℕ) :
    finitePrefixBest u X a + finitePrefixBest v Y b ≤
      finitePrefixBest (Sum.elim u v) (X.disjSum Y) (a + b) := by
  obtain ⟨S, hS, hSval⟩ :=
    Finset.exists_mem_eq_sup' (finitePrefixCandidates_nonempty X a)
      (fun S => ∑ x ∈ S, u x)
  obtain ⟨T, hT, hTval⟩ :=
    Finset.exists_mem_eq_sup' (finitePrefixCandidates_nonempty Y b)
      (fun T => ∑ y ∈ T, v y)
  have hScand : S ⊆ X ∧ S.card ≤ a := by
    simpa [finitePrefixCandidates] using hS
  have hTcand : T ⊆ Y ∧ T.card ≤ b := by
    simpa [finitePrefixCandidates] using hT
  have hle := separated_prefix_le_combined u v X Y S T a b
    hScand.1 hScand.2 hTcand.1 hTcand.2
  change finitePrefixBest u X a = (∑ x ∈ S, u x) at hSval
  change finitePrefixBest v Y b = (∑ y ∈ T, v y) at hTval
  rw [hSval, hTval]
  exact hle

/-- Equality at the balanced combined prefix forces both directions of
interlacing for the consecutive prefix increments. -/
theorem prefix_increment_interlace_of_envelope_eq
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : α → ℝ) (v : β → ℝ)
    (X : Finset α) (Y : Finset β) (k : ℕ)
    (heq : finitePrefixBest (Sum.elim u v)
        (X.disjSum Y) (2 * (k + 1)) =
      finitePrefixBest u X (k + 1) +
        finitePrefixBest v Y (k + 1)) :
    finitePrefixBest u X (k + 2) -
        finitePrefixBest u X (k + 1) ≤
      finitePrefixBest v Y (k + 1) -
        finitePrefixBest v Y k ∧
    finitePrefixBest v Y (k + 2) -
        finitePrefixBest v Y (k + 1) ≤
      finitePrefixBest u X (k + 1) -
        finitePrefixBest u X k := by
  have hleft := separate_optima_le_combined u v X Y (k + 2) k
  have hright := separate_optima_le_combined u v X Y k (k + 2)
  have hcardleft : k + 2 + k = 2 * (k + 1) := by omega
  have hcardright : k + (k + 2) = 2 * (k + 1) := by omega
  rw [hcardleft, heq] at hleft
  rw [hcardright, heq] at hright
  constructor <;> linarith

end FairDivision.Optimization
