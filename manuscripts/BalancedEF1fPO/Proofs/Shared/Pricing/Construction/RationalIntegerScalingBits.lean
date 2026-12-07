import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScaling
import ArithmeticPrograms.WordPrograms.BinarySizeBounds

/-!
# Bit length of the common rational-table denominator

Mathlib's matrix denominator is an LCM of the input entry denominators. It
divides their product, so its binary length is bounded by the sum of their
binary lengths (plus the one-bit empty-product case). A separate encoding
lemma will relate these component lengths to the paper's total input length.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The shared denominator divides the product of all entry denominators. -/
theorem rationalTableDen_dvd_prod {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalTableDen v ∣
      ∏ p : Fin n × Fin m, (v p.1 p.2).den := by
  change (Finset.univ.lcm
    (fun p : Fin n × Fin m => (v p.1 p.2).den)) ∣
      ∏ p : Fin n × Fin m, (v p.1 p.2).den
  exact Finset.lcm_dvd_prod _ _

/-- The binary length of a finite product is at most one plus the sum of
its factor lengths, including for an empty product. -/
theorem natSize_finset_prod_le_one_add_sum {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) :
    Nat.size (∏ i ∈ s, f i) ≤
      1 + ∑ i ∈ s, Nat.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      calc
        Nat.size (f a * ∏ i ∈ s, f i) ≤
            Nat.size (f a) + Nat.size (∏ i ∈ s, f i) :=
          natSize_mul_le _ _
        _ ≤ Nat.size (f a) + (1 + ∑ i ∈ s, Nat.size (f i)) :=
          Nat.add_le_add_left ih _
        _ = 1 + (Nat.size (f a) + ∑ i ∈ s, Nat.size (f i)) := by omega

/-- The common denominator has at most the total denominator bit length of
all rational entries, plus one. -/
theorem natSize_rationalTableDen_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    Nat.size (rationalTableDen v) ≤
      1 + ∑ p : Fin n × Fin m, Nat.size ((v p.1 p.2).den) := by
  have hpos : 0 < ∏ p : Fin n × Fin m, (v p.1 p.2).den := by
    apply Finset.prod_pos
    intro p _
    exact (v p.1 p.2).den_pos
  have hle : rationalTableDen v ≤
      ∏ p : Fin n × Fin m, (v p.1 p.2).den :=
    Nat.le_of_dvd hpos (rationalTableDen_dvd_prod v)
  calc
    Nat.size (rationalTableDen v) ≤
        Nat.size (∏ p : Fin n × Fin m, (v p.1 p.2).den) :=
      Nat.size_le_size hle
    _ ≤ 1 + ∑ p : Fin n × Fin m, Nat.size ((v p.1 p.2).den) := by
      simpa using
        natSize_finset_prod_le_one_add_sum
          (Finset.univ : Finset (Fin n × Fin m))
          (fun p => (v p.1 p.2).den)

end FairDivision.FE
