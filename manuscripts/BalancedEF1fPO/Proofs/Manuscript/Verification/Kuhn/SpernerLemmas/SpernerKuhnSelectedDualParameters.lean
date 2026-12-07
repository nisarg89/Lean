import BalancedEF1fPO.Proofs.Manuscript.Verification.Kuhn.SpernerLemmas.SpernerKuhnSelectedDualLabel
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryItemSelector

/-!
# The selected-dual top label with the manuscript's rational parameters

The continuous dual selector now uses the singleton-value box `M₀ = 4V+1`.
Here the finite H/K support margin is instantiated from the same rational
`ρ`, `δ`, and prefix-penalty budget used in Section 4. This is a mathematical
coloring theorem; exact rational QP/flow selection and FP cost are separate.


-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open FairDivision.Optimization

/-- The rational version of the exact signed price-prefix envelope. -/
def rationalPricePrefixBound (n m : ℕ) (M : ℚ) : ℚ :=
  ∑ _i : Fin n, ∑ t ∈ Finset.range (m / n + 1),
    (2 : ℚ) * ((t + 1 : ℕ) : ℚ) * M

namespace SpernerSlotScoreParameterRAM

theorem rationalPricePrefixBound_closed (n m : ℕ) (M : ℚ) :
    rationalPricePrefixBound n m M =
      (n : ℚ) * M * ((m / n + 1 : ℕ) : ℚ) *
        ((m / n + 2 : ℕ) : ℚ) := by
  have hsum (k : ℕ) :
      (∑ t ∈ Finset.range k, (2 : ℚ) * ((t + 1 : ℕ) : ℚ) * M) =
        M * (k : ℚ) * ((k + 1 : ℕ) : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  simp only [rationalPricePrefixBound, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end SpernerSlotScoreParameterRAM

/-- The rational envelope casts to the real envelope used by the selected dual. -/
theorem pricePrefixBound_cast (n m : ℕ) (M : ℚ) :
    pricePrefixBound n m (M : ℝ) =
      (rationalPricePrefixBound n m M : ℝ) := by
  simp [pricePrefixBound, rationalPricePrefixBound]

/-- The exact prefix envelope is positive for a positive common box. -/
theorem rationalPricePrefixBound_pos (n m : ℕ) (hn : 0 < n)
    (M : ℚ) (hM : 0 < M) :
    0 < rationalPricePrefixBound n m M := by
  unfold rationalPricePrefixBound
  have hrange : (Finset.range (m / n + 1)).Nonempty := by
    exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hinner : 0 < ∑ t ∈ Finset.range (m / n + 1),
      (2 : ℚ) * ((t + 1 : ℕ) : ℚ) * M := by
    apply Finset.sum_pos
    · intro t ht
      positivity
    · exact hrange
  apply Finset.sum_pos
  · intro i hi
    exact hinner
  · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- The rational baseline lies strictly inside the weight simplex. -/
theorem membershipRho_mul_lt_one (n : ℕ) (H K : ℚ)
    (hn : 0 < n) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    (n : ℚ) * membershipRho n H K < 1 := by
  let C : ℚ := membershipGamma + H + (((n - 1 : ℕ) : ℚ) * K)
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hCγ : membershipGamma ≤ C := by
    dsimp [C]
    have hnk : (0 : ℚ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hnk hK]
  have hC : 0 < C := lt_of_lt_of_le membershipGamma_pos hCγ
  have hid : (n : ℚ) * membershipRho n H K =
      membershipGamma / (4 * C) := by
    dsimp [membershipRho, C]
    field_simp [ne_of_gt hnq, ne_of_gt hC]
  calc
    (n : ℚ) * membershipRho n H K =
        membershipGamma / (4 * C) := hid
    _ ≤ 1 / 4 := by
      apply (div_le_iff₀ (by positivity : (0 : ℚ) < 4 * C)).mpr
      nlinarith [hCγ]
    _ < 1 := by norm_num

/-- Under the paper's H/K and prefix-penalty choices, the continuous
selected dual gives a proper finite Kuhn coloring at the exact `M₀` box. -/
theorem exists_kuhnFiniteTopColoring_manuscript_parameters
    {d q m D : ℕ} (hq : 0 < q) (hm : d + 1 ≤ m) (hD : 0 < D)
    (v : Fin (d + 1) → Fin m → ℝ)
    (V : ℚ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ (V : ℝ))
    (lam : ℝ) (hlam : 0 < lam) :
    let n : ℕ := d + 1
    let r : ℕ := m / n
    let M₀ : ℚ := 4 * V + 1
    let H : ℚ := 2 * ((r : ℚ) + 2) * V
    let K : ℚ := 2 * ((r : ℚ) + 1) * V
    let ρ : ℚ := membershipRho n H K
    let δ : ℚ := membershipDelta n D ρ
    let CΦ : ℚ := rationalPricePrefixBound n m M₀
    let ε : ℚ := δ / (2 * CΦ)
    ∃ z : stdSimplex ℝ (Fin n) → DualPoint n m,
      ∃ A : Pt d q → BalancedAllocation n m,
        ∃ C : SpernerColoring d q,
          Continuous z ∧
          (∀ w, z w ∈ dualFeasibleBox v (simplexWeights (ρ : ℝ) w)
              (dualBoxRadiusAt (V : ℝ)) ∧
            ∀ u ∈ dualFeasibleBox v (simplexWeights (ρ : ℝ) w)
                (dualBoxRadiusAt (V : ℝ)),
              regularizedDualObjective lam (z w) ≤
                regularizedDualObjective lam u) ∧
          (∀ t, IsScoreMax v
            (simplexWeights (ρ : ℝ) (kuhnFiniteGridWeight hq t))
            (z (kuhnFiniteGridWeight hq t)).2 (ε : ℝ) (A t).1) ∧
          (∀ t, C.color t =
            finiteShiftedLabel (Nat.succ_pos d) hm v
              (ρ : ℝ) (membershipGamma : ℝ) (δ : ℝ)
              (kuhnFiniteGridWeight hq t) (A t)) := by
  classical
  let n : ℕ := d + 1
  let r : ℕ := m / n
  let M₀ : ℚ := 4 * V + 1
  let H : ℚ := 2 * ((r : ℚ) + 2) * V
  let K : ℚ := 2 * ((r : ℚ) + 1) * V
  let ρ : ℚ := membershipRho n H K
  let δ : ℚ := membershipDelta n D ρ
  let CΦ : ℚ := rationalPricePrefixBound n m M₀
  let ε : ℚ := δ / (2 * CΦ)
  have hn : 0 < n := Nat.succ_pos d
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hρ : 0 < ρ := membershipRho_pos n H K hn hH hK
  have hρUpperQ : (n : ℚ) * ρ < 1 :=
    membershipRho_mul_lt_one n H K hn hH hK
  have hρUpper : (n : ℝ) * (ρ : ℝ) < 1 := by exact_mod_cast hρUpperQ
  have hM₀ : 0 < M₀ := by dsimp [M₀]; linarith
  have hCΦ : 0 < CΦ := rationalPricePrefixBound_pos n m hn M₀ hM₀
  have hδ : 0 < δ := membershipDelta_pos n D ρ hn hD hρ
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hprefix : ε * CΦ ≤ δ / 2 := by
    have hCΦne : CΦ ≠ 0 := ne_of_gt hCΦ
    dsimp [ε]
    field_simp [hCΦne]
    rfl
  have hM₀cast : dualBoxRadiusAt (V : ℝ) = (M₀ : ℝ) := by
    simp [dualBoxRadiusAt, M₀]
  have hCcast : pricePrefixBound n m (dualBoxRadiusAt (V : ℝ)) =
      (CΦ : ℝ) := by
    rw [hM₀cast]
    exact pricePrefixBound_cast n m M₀
  have hHcast : (H : ℝ) = 2 * (((m / n : ℕ) : ℝ) + 2) * (V : ℝ) := by
    simp [H, r]
  have hKcast : (K : ℝ) = 2 * (((m / n : ℕ) : ℝ) + 1) * (V : ℝ) := by
    simp [K, r]
  have hmargin := membershipLabel_item_margin_from_rational_data
    hn hD (dualBoxRadiusAt (V : ℝ)) H K V CΦ ε hH hK
    hprefix hHcast hKcast hCcast
  have hVreal : (0 : ℝ) ≤ V := by exact_mod_cast hV
  have hρreal : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hδreal : (0 : ℝ) ≤ δ := by exact_mod_cast (le_of_lt hδ)
  have hεreal : (0 : ℝ) ≤ ε := by exact_mod_cast hε
  have hγreal : (0 : ℝ) ≤ membershipGamma := by
    exact_mod_cast (le_of_lt membershipGamma_pos)
  simpa only [n, r, M₀, H, K, ρ, δ, CΦ, ε] using
    (exists_kuhnFiniteTopColoring_of_selectedDual hq hm v
      (V : ℝ) (ρ : ℝ) (membershipGamma : ℝ) (ε : ℝ) (δ : ℝ) lam
      hVreal hitem hρreal hγreal hρUpper hεreal hδreal hlam
      hmargin)

end FairDivision.FE
