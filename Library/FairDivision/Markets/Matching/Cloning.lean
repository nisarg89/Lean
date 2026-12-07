import FairDivision.Markets.Matching.DivisibleSupportedFace
import FairDivision.Markets.Matching.HardnessMatchingBasics
import Mathlib.Data.Fin.Tuple.Basic

/-! Cloning and aggregation for the reduction to square matching markets. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open FairDivision.FE.Hardness

theorem matching_iff_equal_mass {N : ℕ} (x : Fin N → Fin N → ℝ) :
    IsMatchingFractional x ↔ IsEqualMassFractional x := by
  constructor
  · intro h
    refine ⟨h.1, h.2.2, fun i => ?_⟩
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt))
    rw [h.2.1, div_self hN]
  · intro h
    refine ⟨h.1, fun i => ?_, h.2.1⟩
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt))
    rw [h.2.2, div_self hN]

abbrev cloneIndex (n m : ℕ) : (Fin n × Fin m) ≃ Fin (n * m) := finProdFinEquiv

def copyIndex (n m : ℕ) : (Fin m × Fin n) ≃ Fin (n * m) :=
  (Equiv.prodComm (Fin m) (Fin n)).trans (cloneIndex n m)

def cloneValues {K : Type*} {n m : ℕ} (v : Fin n → Fin m → K) :
    Fin (n * m) → Fin (n * m) → K :=
  fun i g => v ((cloneIndex n m).symm i).1 ((copyIndex n m).symm g).1

noncomputable def aggregate {K : Type*} [Field K] {n m : ℕ}
    (z : Fin (n * m) → Fin (n * m) → K) : Fin n → Fin m → K :=
  fun i g => (∑ a : Fin m, ∑ b : Fin n,
    z (cloneIndex n m (i, a)) (copyIndex n m (g, b))) / (n : K)

noncomputable def expand {K : Type*} [Field K] {n m : ℕ}
    (x : Fin n → Fin m → K) : Fin (n * m) → Fin (n * m) → K :=
  fun i g => cloneValues x i g / (m : K)

private theorem sum_clones {n m : ℕ} (f : Fin (n * m) → ℝ) :
    (∑ i : Fin n, ∑ a : Fin m, f (cloneIndex n m (i, a))) = ∑ k, f k := by
  simpa only [Fintype.sum_prod_type] using Equiv.sum_comp (cloneIndex n m) f

private theorem sum_copies {n m : ℕ} (f : Fin (n * m) → ℝ) :
    (∑ g : Fin m, ∑ b : Fin n, f (copyIndex n m (g, b))) = ∑ k, f k := by
  simpa only [Fintype.sum_prod_type] using Equiv.sum_comp (copyIndex n m) f

theorem aggregate_feasible {n m : ℕ} (hn : 0 < n)
    (z : Fin (n * m) → Fin (n * m) → ℝ) (hz : IsMatchingFractional z) :
    IsEqualMassFractional (aggregate z) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  refine ⟨?_, ?_, ?_⟩
  · intro i g
    exact div_nonneg
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hz.1 _ _)
      (Nat.cast_nonneg n)
  · intro g
    unfold aggregate
    rw [← Finset.sum_div]
    have hsum :
        (∑ i : Fin n, ∑ a : Fin m, ∑ b : Fin n,
          z (cloneIndex n m (i, a)) (copyIndex n m (g, b))) = (n : ℝ) := by
      rw [sum_clones (fun a => ∑ b : Fin n, z a (copyIndex n m (g, b)))]
      rw [Finset.sum_comm]
      simp [hz.2.2]
    rw [hsum, div_self hn']
  · intro i
    unfold aggregate
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    trans ∑ _a : Fin m, (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro a _
      rw [sum_copies, hz.2.1]
    · simp

theorem expand_feasible {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Fin m → ℝ) (hx : IsEqualMassFractional x) :
    IsMatchingFractional (expand x) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  refine ⟨?_, ?_, ?_⟩
  · intro i g
    exact div_nonneg (hx.1 _ _) (Nat.cast_nonneg m)
  · intro i
    rw [← sum_copies]
    simp only [expand, cloneValues, Equiv.symm_apply_apply, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← Finset.sum_div, hx.2.2]
    field_simp
  · intro g
    rw [← sum_clones]
    simp only [expand, cloneValues, Equiv.symm_apply_apply, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    have hcancel (i : Fin n) :
        (m : ℝ) * (x i ((copyIndex n m).symm g).1 / (m : ℝ)) =
          x i ((copyIndex n m).symm g).1 := by
      field_simp
    simp_rw [hcancel]
    exact hx.2.1 _

private theorem aggregate_value {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (z : Fin (n * m) → Fin (n * m) → ℝ) (i j : Fin n) (a : Fin m) :
    (∑ g : Fin m, aggregate z j g * v i g) =
      (∑ b : Fin m, crossValue (cloneValues v) z
        (cloneIndex n m (i, a)) (cloneIndex n m (j, b))) / (n : ℝ) := by
  unfold crossValue
  simp_rw [← sum_copies]
  simp only [aggregate, cloneValues, Equiv.symm_apply_apply]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

private theorem expand_value {n m : ℕ} (v x : Fin n → Fin m → ℝ)
    (i j : Fin n) (a b : Fin m) :
    crossValue (cloneValues v) (expand x) (cloneIndex n m (i, a)) (cloneIndex n m (j, b)) =
      ((n : ℝ) * (∑ g : Fin m, x j g * v i g)) / (m : ℝ) := by
  unfold crossValue
  rw [← sum_copies]
  simp only [expand, cloneValues, Equiv.symm_apply_apply, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, div_mul_eq_mul_div,
    mul_div_assoc]
  congr 1
  simp_rw [← mul_div_assoc]
  exact (Finset.sum_div _ _ _).symm

theorem aggregate_fair_and_optimal {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℝ) (z : Fin (n * m) → Fin (n * m) → ℝ)
    (hef : IsDivisibleEF (cloneValues v) z) (hpo : IsMatchingPO (cloneValues v) z) :
    IsEqualMassFractional (aggregate z) ∧ IsDivisibleEF v (aggregate z) ∧
      IsDivisiblePO v (aggregate z) := by
  let a₀ : Fin m := ⟨0, hm⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hef' (i j : Fin (n * m)) :
      crossValue (cloneValues v) z i j ≤ crossValue (cloneValues v) z i i := hef i j
  have clone_eq (i : Fin n) (a b : Fin m) :
      crossValue (cloneValues v) z (cloneIndex n m (i, a)) (cloneIndex n m (i, b)) =
        crossValue (cloneValues v) z (cloneIndex n m (i, a)) (cloneIndex n m (i, a)) := by
    apply le_antisymm (hef' _ _)
    have h := hef' (cloneIndex n m (i, b)) (cloneIndex n m (i, a))
    simpa [crossValue, cloneValues] using h
  have own_value (i : Fin n) (a : Fin m) :
      crossValue (cloneValues v) z (cloneIndex n m (i, a)) (cloneIndex n m (i, a)) =
        ((n : ℝ) * fractionalValue v (aggregate z) i) / (m : ℝ) := by
    unfold fractionalValue
    rw [aggregate_value v z i i a]
    simp_rw [clone_eq i a]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨aggregate_feasible hn z hpo.1, ?_, ?_⟩
  · intro i j
    unfold fractionalValue
    rw [aggregate_value v z i j a₀, aggregate_value v z i i a₀]
    apply div_le_div_of_nonneg_right _ hn'.le
    apply Finset.sum_le_sum
    intro b _
    exact (hef' _ _).trans_eq (clone_eq i a₀ b).symm
  · intro y hy ⟨hweak, i, hstrict⟩
    apply hpo.2 (expand y) (expand_feasible hn hm y hy)
    constructor
    · intro k
      obtain ⟨⟨j, a⟩, rfl⟩ := (cloneIndex n m).surjective k
      rw [own_value, expand_value]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hweak j) hn'.le) hm'.le
    · refine ⟨cloneIndex n m (i, a₀), ?_⟩
      rw [own_value, expand_value]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hstrict hn') hm'

@[norm_cast]
theorem ratCast_aggregate {n m : ℕ} (z : Fin (n * m) → Fin (n * m) → ℚ)
    (i : Fin n) (g : Fin m) :
    ((aggregate z i g : ℚ) : ℝ) = aggregate (fun a b => (z a b : ℝ)) i g := by
  simp [aggregate]

end FairDivision.FE.MixedManna.DivisibleMembership
