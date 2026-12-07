import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.ComputableIntegerFairness
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalTableInputBits
import ArithmeticPrograms.Rational.RationalGridOutputBits
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreIntegerMatrixBits

/-!
# Magnitude and binary size of the integer fairness residual

This bounds the value returned by `integerFairnessResidual` on the common-
denominator integer table. It uses the actual finite sums and extrema in the
executable test. It does not count the operations of summation, extrema, or
integer comparison.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

private theorem natAbs_min_le {x y : ℤ} {B : ℕ}
    (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) :
    (min x y).natAbs ≤ B := by
  rcases le_total x y with h | h
  · simpa [min_eq_left h] using hx
  · simpa [min_eq_right h] using hy

private theorem natAbs_max_le {x y : ℤ} {B : ℕ}
    (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) :
    (max x y).natAbs ≤ B := by
  rcases le_total x y with h | h
  · simpa [max_eq_right h] using hy
  · simpa [max_eq_left h] using hx

theorem integerFiniteSum_natAbs_le {m : ℕ}
    (u : Fin m → ℤ) (s : Finset (Fin m)) (B : ℕ)
    (hu : ∀ g, (u g).natAbs ≤ B) :
    (∑ g ∈ s, u g).natAbs ≤ m * B := by
  have hs : s.card ≤ m := by
    simpa using (Finset.card_le_card (Finset.subset_univ s))
  calc
    (∑ g ∈ s, u g).natAbs ≤ ∑ g ∈ s, (u g).natAbs := by
      simpa using Int.natAbs_sum_le s u
    _ ≤ ∑ _g ∈ s, B := Finset.sum_le_sum (by
      intro g _
      exact hu g)
    _ = s.card * B := by simp
    _ ≤ m * B := Nat.mul_le_mul_right B hs

theorem integerRawEnvy_natAbs_le {n m : ℕ}
    (u : Fin n → Fin m → ℤ) (A : Allocation n m)
    (i j : Fin n) (B : ℕ)
    (hu : ∀ a g, (u a g).natAbs ≤ B) :
    (integerRawEnvy u A i j).natAbs ≤ 2 * m * B := by
  have hj := integerFiniteSum_natAbs_le (u i) (bundle A j) B (hu i)
  have hi := integerFiniteSum_natAbs_le (u i) (bundle A i) B (hu i)
  unfold integerRawEnvy
  calc
    ((∑ g ∈ bundle A j, u i g) -
        (∑ g ∈ bundle A i, u i g)).natAbs ≤
      (∑ g ∈ bundle A j, u i g).natAbs +
        (∑ g ∈ bundle A i, u i g).natAbs :=
      Int.natAbs_sub_le _ _
    _ ≤ m * B + m * B := Nat.add_le_add hj hi
    _ = 2 * m * B := by ring

theorem integerComparisonMin_natAbs_le {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℤ) (A : BalancedAllocation n m)
    (i : Fin n) (B : ℕ)
    (hu : ∀ g, (u g).natAbs ≤ B) :
    (integerComparisonMin hn hmn u A i).natAbs ≤ B := by
  have hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  obtain ⟨g, _hg, heq⟩ :=
    Finset.exists_mem_eq_inf' (s := bundle A.1 i) hX u
  have hbase : ((bundle A.1 i).inf' hX u).natAbs ≤ B := by
    rw [heq]
    exact hu g
  unfold integerComparisonMin
  dsimp
  split_ifs
  · exact natAbs_min_le hbase (by simp)
  · exact hbase

theorem integerComparisonMax_natAbs_le {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℤ) (A : BalancedAllocation n m)
    (i : Fin n) (B : ℕ)
    (hu : ∀ g, (u g).natAbs ≤ B) :
    (integerComparisonMax hn hmn u A i).natAbs ≤ B := by
  have hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  obtain ⟨g, _hg, heq⟩ :=
    Finset.exists_mem_eq_sup' (s := bundle A.1 i) hX u
  have hbase : ((bundle A.1 i).sup' hX u).natAbs ≤ B := by
    rw [heq]
    exact hu g
  unfold integerComparisonMax
  dsimp
  split_ifs
  · exact natAbs_max_le hbase (by simp)
  · exact hbase

/-- A bounded integer valuation table has a bounded capped fairness
residual. The bound is uniform over allocations and ordered agent pairs. -/
theorem integerFairnessResidual_natAbs_le {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin n → Fin m → ℤ) (A : BalancedAllocation n m)
    (i j : Fin n) (B : ℕ)
    (hu : ∀ a g, (u a g).natAbs ≤ B) :
    (integerFairnessResidual hn hmn u A i j).natAbs ≤
      (2 * m + 2) * B := by
  have hraw := integerRawEnvy_natAbs_le u A.1 i j B hu
  have hmin := integerComparisonMin_natAbs_le hn hmn (u i) A i B (hu i)
  have hmax := integerComparisonMax_natAbs_le hn hmn (u i) A j B (hu i)
  have hsecond :
      (integerRawEnvy u A.1 i j +
        integerComparisonMin hn hmn (u i) A i -
        integerComparisonMax hn hmn (u i) A j).natAbs ≤
        (2 * m + 2) * B := by
    calc
      _ ≤ (integerRawEnvy u A.1 i j +
            integerComparisonMin hn hmn (u i) A i).natAbs +
          (integerComparisonMax hn hmn (u i) A j).natAbs :=
        Int.natAbs_sub_le _ _
      _ ≤ (integerRawEnvy u A.1 i j).natAbs +
            (integerComparisonMin hn hmn (u i) A i).natAbs +
            (integerComparisonMax hn hmn (u i) A j).natAbs := by
        gcongr
        exact Int.natAbs_add_le _ _
      _ ≤ 2 * m * B + B + B := by omega
      _ = (2 * m + 2) * B := by ring
  unfold integerFairnessResidual
  apply natAbs_min_le
  · exact hraw.trans (by
      calc
        2 * m * B ≤ 2 * m * B + 2 * B := Nat.le_add_right _ _
        _ = (2 * m + 2) * B := by ring)
  · exact hsecond

/-- Every cleared rational value is bounded by the shared table maximum. -/
theorem rationalTableNum_natAbs_le_valueBound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (a : Fin n) (g : Fin m) :
    (rationalTableNum v a g).natAbs ≤ rationalTableValueBound v := by
  have h := rationalTableNum_abs_le_bound v a g
  have hcast : ((rationalTableNum v a g).natAbs : ℤ) ≤
      (rationalTableValueBound v : ℤ) := by
    simpa only [Int.natCast_natAbs] using h
  exact_mod_cast hcast

/-- Magnitude of the actual fairness-test integer on the cleared rational
input table. -/
theorem integerFairnessResidual_rationalTableNum_natAbs_le {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (A : BalancedAllocation n m)
    (i j : Fin n) :
    (integerFairnessResidual hn hmn (rationalTableNum v) A i j).natAbs ≤
      (2 * m + 2) * rationalTableValueBound v := by
  apply integerFairnessResidual_natAbs_le hn hmn
    (rationalTableNum v) A i j (rationalTableValueBound v)
  intro a g
  exact rationalTableNum_natAbs_le_valueBound v a g

/-- Binary size of the integer fairness residual in terms of the existing
cleared-table value bound. -/
theorem integerFairnessResidual_rationalTableNum_bits_le {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (A : BalancedAllocation n m)
    (i j : Fin n) :
    Nat.size (integerFairnessResidual hn hmn
      (rationalTableNum v) A i j).natAbs ≤
      Nat.size (2 * m + 2) + Nat.size (rationalTableValueBound v) := by
  exact (Nat.size_le_size
    (integerFairnessResidual_rationalTableNum_natAbs_le hn hmn v A i j)).trans
    (natSize_mul_le _ _)

/-- A uniform polynomial binary-size envelope for every fairness residual
used by the integerized fixed-agent candidate filter. -/
theorem integerFairnessResidual_rationalTableNum_bits_le_inputBits {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (A : BalancedAllocation n m)
    (i j : Fin n) :
    Nat.size (integerFairnessResidual hn hmn
      (rationalTableNum v) A i j).natAbs ≤
      Nat.size (2 * m + 2) + 1 + 2 * rationalTableInputBits v := by
  have h₁ := integerFairnessResidual_rationalTableNum_bits_le hn hmn v A i j
  have h₂ := natSize_rationalTableValueBound_le_inputBits v
  omega

end FairDivision.FE
