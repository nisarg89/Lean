import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.NormalizedTieParameters

/-!
# Normalizing FE tightness parameters

Scale all weights, row potentials, and item prices by a chosen nonzero
weight, then shift the common row-potential constant into the prices. The
anchor weight becomes one and its row potential becomes zero, as in the
manuscript's transcendence-degree argument.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Normalized weights relative to an anchor agent. -/
def normalizedWeight {K : Type*} [Field K] {n : ℕ}
    (anchor : Fin n) (α : Fin n → K) (i : Fin n) : K :=
  α i / α anchor

/-- Normalized row potentials after subtracting the anchor potential. -/
def normalizedPotential {K : Type*} [Field K] {n : ℕ}
    (anchor : Fin n) (α ξ : Fin n → K) (i : Fin n) : K :=
  (ξ i - ξ anchor) / α anchor

/-- The corresponding shifted and scaled item prices. -/
def normalizedPrice {K : Type*} [Field K] {n m : ℕ}
    (anchor : Fin n) (α ξ : Fin n → K) (p : Fin m → K)
    (g : Fin m) : K :=
  (p g + ξ anchor) / α anchor

/-- The anchor weight is one and its row potential is zero. -/
theorem normalized_anchor {K : Type*} [Field K] {n : ℕ}
    (anchor : Fin n) (α ξ : Fin n → K) (hα : α anchor ≠ 0) :
    normalizedWeight anchor α anchor = 1 ∧
      normalizedPotential anchor α ξ anchor = 0 := by
  constructor
  · simp [normalizedWeight, hα]
  · simp [normalizedPotential]

/-- Every original tightness equality survives normalization. -/
theorem normalized_tightness {K : Type*} [Field K] {n m : ℕ}
    (anchor : Fin n) (z : Fin n → Fin m → K)
    (α ξ : Fin n → K) (p : Fin m → K)
    (hα : α anchor ≠ 0) (i : Fin n) (g : Fin m)
    (htie : α i * z i g = ξ i + p g) :
    normalizedWeight anchor α i * z i g =
      normalizedPotential anchor α ξ i +
        normalizedPrice anchor α ξ p g := by
  dsimp [normalizedWeight, normalizedPotential, normalizedPrice]
  field_simp [hα]
  linear_combination htie

end FairDivision.FE
