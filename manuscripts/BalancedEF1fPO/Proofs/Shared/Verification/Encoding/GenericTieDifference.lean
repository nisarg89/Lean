import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GenericTieCardinality
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.NormalizeTightness

/-!
# Generic tie obstruction for itemwise difference equations

Subtracting one anchor-agent equation per item eliminates that item's
price. Conversely, any solution of the difference equations recovers the
item prices, and the normalized transcendence-degree bound applies.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- More than `m + 2(n−1)` generic tight pairs cannot satisfy all their
itemwise difference equations with every weight nonzero. The selected base
agent for an item need not itself be in `E`; membership is imposed by the
later comparison-row construction. -/
theorem generic_tied_pair_card_le_of_difference
    {n m : ℕ} (anchor : Fin n)
    (E : Finset (Fin n × Fin m)) (base : Fin m → Fin n)
    (α ξ : Fin n → GenericValuationField (Fin n × Fin m))
    (hα : ∀ i, α i ≠ 0)
    (hdiff : ∀ ig ∈ E,
      α ig.1 * genericValuation ig -
        α (base ig.2) * genericValuation (base ig.2, ig.2) -
          ξ ig.1 + ξ (base ig.2) = 0) :
    E.card ≤ m + 2 * (n - 1) := by
  let p : Fin m → GenericValuationField (Fin n × Fin m) :=
    fun g => α (base g) * genericValuation (base g, g) - ξ (base g)
  have hrel : ∀ ig ∈ E,
      α ig.1 * genericValuation ig = ξ ig.1 + p ig.2 := by
    intro ig hig
    dsimp [p]
    linear_combination (hdiff ig hig)
  have hnorm := normalized_anchor anchor α ξ (hα anchor)
  have hαnorm : ∀ i, normalizedWeight anchor α i ≠ 0 := by
    intro i
    exact div_ne_zero (hα i) (hα anchor)
  apply generic_tied_pair_card_le_parameters anchor E
    (normalizedWeight anchor α) (normalizedPotential anchor α ξ)
    (normalizedPrice anchor α ξ p) hαnorm hnorm.1 hnorm.2
  intro ig hig
  exact normalized_tightness anchor
    (fun i g => genericValuation (i, g)) α ξ p
    (hα anchor) ig.1 ig.2 (hrel ig hig)

end FairDivision.FE
