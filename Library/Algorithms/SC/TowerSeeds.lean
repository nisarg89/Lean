import Algorithms.SC.TowerPlan

/-! Fixed root maps for enumerating splitting tuples uniformly in the level. -/
noncomputable section
namespace SantaClaus.Tower

structure Seeds where
  seed : Fin 16256 → CodeField
  step : CodeField → Fin 128 → CodeField
  injective : Function.Injective seed
  initial : ∀ i, seed i ^ 128 + seed i ≠ 0
  distinct : ∀ x, x ^ 128 + x ≠ 0 → Function.Injective (step x)
  roots : ∀ x, x ^ 128 + x ≠ 0 → ∀ i,
    step x i ^ 128 + step x i = x ^ 128 / (x ^ (128-1) + 1)

end SantaClaus.Tower
