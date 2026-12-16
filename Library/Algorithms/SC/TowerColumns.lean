module

public import Algorithms.SC.TowerSeries

/-! Arithmetic for the two column blocks of the kernel and evaluation matrices. -/
public section
noncomputable section
namespace SantaClaus.Tower

abbrev Columns (n d e : ℕ) :=
  (Fin (d+1) × (Fin n → Fin 128)) ⊕ (Fin (e+1) × (Fin n → Fin 128))

variable {R K : Type*} [CommRing R] [Field K] {n d e : ℕ}

@[expose] def denominator (M : ℕ) (x : Fin (n+1) → R) : R :=
  (x 0 ^ 128 + x 0)^M

@[expose] def comparison (M T : ℕ) (x : Fin (n+1) → R) : Columns n d e → R
  | .inl a => (denominator M x * mono x a)^T
  | .inr b => -(denominator M x ^ (2*(T-1)) * (denominator M x * mono x b))

@[expose] def outputColumn (M : ℕ) (x : Fin (n+1) → K) : Columns n d e → K
  | .inl a => mono x a / denominator M x
  | .inr _ => 0

theorem mapDenominator {S : Type*} [CommRing S] (f : R →+* S)
    (M : ℕ) (x : Fin (n+1) → R) :
    f (denominator M x) = denominator M (fun i => f (x i)) := by
  simp only [denominator, map_pow, map_add]

theorem mapComparison {S : Type*} [CommRing S] (f : R →+* S)
    (M T : ℕ) (x : Fin (n+1) → R) (j : Columns n d e) :
    f (comparison M T x j) = comparison M T (fun i => f (x i)) j := by
  cases j <;> simp only [comparison, map_pow, map_mul, map_neg, mapDenominator, mapMono]

end SantaClaus.Tower
