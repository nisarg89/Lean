module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.BigOperators.Fin

/-! The finite series recurrence and monomial arithmetic used by the code generator. -/
public section
noncomputable section
namespace SantaClaus.Tower

variable {R K : Type*} [CommRing R] [Field K] {n d : ℕ}

@[expose] def mono (x : Fin (n+1) → R) (a : Fin (d+1) × (Fin n → Fin 128)) : R :=
  x 0 ^ a.1.val * ∏ i : Fin n, x i.succ ^ (a.2 i).val

@[expose] def nextSeries (p : PowerSeries K) (b : K) (k : ℕ) : PowerSeries K :=
  (fun v => p ^ 128 * (p ^ 127 + 1)⁻¹ - v ^ 128)^[k] (PowerSeries.C b)

@[expose] def chart (a : Fin (n+1) → K) (L : ℕ) : Fin (n+1) → PowerSeries K :=
  Fin.induction (PowerSeries.C (a 0) + PowerSeries.X)
    (fun j p => nextSeries p (a j.succ) (L * 128^n))

theorem chartZero (a : Fin (n+1) → K) (L : ℕ) :
    chart a L 0 = PowerSeries.C (a 0) + PowerSeries.X := by
  rfl

theorem chartSucc (a : Fin (n+1) → K) (L : ℕ) (i : Fin n) :
    chart a L i.succ = nextSeries (chart a L i.castSucc) (a i.succ) (L * 128^n) := by
  rfl

theorem mapMono {S : Type*} [CommRing S] (f : R →+* S)
    (x : Fin (n+1) → R) (a : Fin (d+1) × (Fin n → Fin 128)) :
    f (mono x a) = mono (fun i => f (x i)) a := by
  simp only [mono, map_mul, map_prod, map_pow]

end SantaClaus.Tower
