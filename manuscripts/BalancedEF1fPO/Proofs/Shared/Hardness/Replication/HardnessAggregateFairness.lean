import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedEF1

/-!
# Additive envy after aggregating the copied market

Under exact quotas, every copied bundle has `Q` items. Dividing copied
utilities by `Q` turns the manuscript's `2 ε Q + 2` estimate into
`2 ε + 2/Q` additive envy in the source matching market.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Dividing a copied envy numerator by its positive quota. The original
proof is shared by both the historical unit-range and current two-range
specializations. -/
theorem divided_envy_bound_general
    (own other Q rate loss : ℝ) (hQ : 0 < Q)
    (hbound : other - own ≤ rate * Q + loss) :
    other / Q - own / Q ≤ rate + loss / Q := by
  have hQne : Q ≠ 0 := ne_of_gt hQ
  have hscaled : (other - own) / Q ≤ rate + loss / Q := by
    apply (div_le_iff₀ hQ).2
    have hid : (rate + loss / Q) * Q = rate * Q + loss := by
      field_simp [hQne]
    rw [hid]
    exact hbound
  calc
    other / Q - own / Q = (other - own) / Q := by ring
    _ ≤ rate + loss / Q := hscaled

/-- Historical unit-range specialization, with the same public statement. -/
theorem divided_envy_bound
    (own other Q ε : ℝ) (hQ : 0 < Q)
    (hbound : other - own ≤ 2 * ε * Q + 2) :
    other / Q - own / Q ≤ 2 * ε + 2 / Q := by
  exact divided_envy_bound_general own other Q (2 * ε) 2 hQ hbound

/-- Approximate copied goods EF1 implies the source-market additive envy
bound from the manuscript. -/
theorem additiveEF_of_copiedGoodsApproxEF1 {A Q : ℕ} (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (ε : ℝ) (hε : 0 ≤ ε) (hfair : CopiedGoodsApproxEF1 ε w B) :
    AdditiveEF (2 * ε + 2 / Q) w (aggregateCopies B) := by
  intro i j
  rw [aggregateCopies_crossValue w B i j,
    aggregateCopies_crossValue w B i i]
  exact divided_envy_bound _ _ _ _ (Nat.cast_pos.mpr hQ)
    (copiedGoodsEF1_source_envy_bound w hw B hquota ε hε hfair i j)

/-- Approximate copied chores EF1 has the same aggregate envy consequence. -/
theorem additiveEF_of_copiedChoresApproxEF1 {A Q : ℕ} (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (ε : ℝ) (hε : 0 ≤ ε) (hfair : CopiedChoresApproxEF1 ε w B) :
    AdditiveEF (2 * ε + 2 / Q) w (aggregateCopies B) := by
  intro i j
  rw [aggregateCopies_crossValue w B i j,
    aggregateCopies_crossValue w B i i]
  exact divided_envy_bound _ _ _ _ (Nat.cast_pos.mpr hQ)
    (copiedChoresEF1_source_envy_bound w hw B hquota ε hε hfair i j)

end FairDivision.FE.Hardness
