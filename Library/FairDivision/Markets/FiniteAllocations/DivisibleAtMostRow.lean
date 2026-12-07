import FairDivision.Computation.Topology.FinitePriceBoxKakutani

/-!
# The compact at-most-mass consumption set

The positive-goods pseudo-market proof uses an at-most-mass individual
consumption set. It contains the zero bundle at every price, ensuring that
budget-feasible demand is nonempty. Exact mass is recovered after market
clearing; imposing it here would make demand empty at high prices.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Nonnegative bundles whose total mass does not exceed `q`. -/
def divisibleAtMostRow (m : ℕ) (q : ℝ) : Set (Fin m → ℝ) :=
  {z | (∀ g, 0 ≤ z g) ∧ (∑ g : Fin m, z g) ≤ q}

theorem divisibleAtMostRow_nonempty (m : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    (divisibleAtMostRow m q).Nonempty := by
  refine ⟨0, ?_⟩
  constructor
  · intro g
    exact le_refl _
  · simp [divisibleAtMostRow, hq]

theorem divisibleAtMostRow_convex (m : ℕ) (q : ℝ) :
    Convex ℝ (divisibleAtMostRow m q) := by
  intro x hx y hy a b ha hb hab
  change (∀ g, 0 ≤ (a • x + b • y) g) ∧
    (∑ g : Fin m, (a • x + b • y) g) ≤ q
  constructor
  · intro g
    change 0 ≤ a * x g + b * y g
    exact add_nonneg (mul_nonneg ha (hx.1 g)) (mul_nonneg hb (hy.1 g))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      a * (∑ g : Fin m, x g) + b * (∑ g : Fin m, y g) ≤ a * q + b * q :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = q := by rw [← add_mul, hab, one_mul]

theorem divisibleAtMostRow_isClosed (m : ℕ) (q : ℝ) :
    IsClosed (divisibleAtMostRow m q) := by
  have hnonneg : IsClosed {z : Fin m → ℝ | ∀ g, 0 ≤ z g} := by
    have h : IsClosed (⋂ g : Fin m, {z : Fin m → ℝ | 0 ≤ z g}) :=
      isClosed_iInter (fun g =>
        isClosed_le continuous_const (continuous_apply g))
    convert h using 1 <;> ext z <;> simp
  have hmass : IsClosed {z : Fin m → ℝ | (∑ g : Fin m, z g) ≤ q} :=
    isClosed_le (continuous_finset_sum _ (fun g _ => continuous_apply g))
      continuous_const
  change IsClosed ({z : Fin m → ℝ | ∀ g, 0 ≤ z g} ∩
    {z : Fin m → ℝ | (∑ g : Fin m, z g) ≤ q})
  exact hnonneg.inter hmass

theorem divisibleAtMostRow_isCompact (m : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    IsCompact (divisibleAtMostRow m q) := by
  have hsubset : divisibleAtMostRow m q ⊆
      FairDivision.Topology.finitePriceBox m q := by
    intro z hz g _
    exact ⟨hz.1 g,
      (Finset.single_le_sum
        (fun j _ => hz.1 j) (Finset.mem_univ g)).trans hz.2⟩
  exact (FairDivision.Topology.finitePriceBox_isCompact m q).of_isClosed_subset
    (divisibleAtMostRow_isClosed m q) hsubset

end FairDivision.FE
