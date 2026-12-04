import EF1FPO.StronglyPolynomial.RamSize
import Lax109476Proofs.RationalSizeBounds

/-! Common-denominator and bit bounds for finite rational affine updates. -/

namespace AdditamentPB

open Finset
open OAI.Optimization.LinearProgramming
open scoped BigOperators

/-- A common denominator is maintained under affine updates without multiplying
it separately for each summand. -/
theorem affine_denominator_dvd {ι : Type*} (I : Finset ι) (x a : ι → ℚ)
    (b : ℚ) (D K : ℕ) (hx : ∀ i ∈ I, (x i).den ∣ D) (ha : ∀ i ∈ I, (a i).den ∣ K)
    (hb : b.den ∣ K) : (b + ∑ i ∈ I, a i * x i).den ∣ K * D := by
  classical
  have hadd (v w : ℚ) (hv : v.den ∣ K * D) (hw : w.den ∣ K * D) :
      (v + w).den ∣ K * D := (Rat.add_den_dvd_lcm v w).trans (Nat.lcm_dvd hv hw)
  apply hadd
  · exact hb.trans (Nat.dvd_mul_right _ _)
  · have hs : ∀ i ∈ I, (a i * x i).den ∣ K * D :=
      fun i hi => (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (ha i hi) (hx i hi))
    clear hx ha hb
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [sum_insert hi]
      exact hadd _ _ (hs i (mem_insert_self i I))
        (ih (fun j hj => hs j (mem_insert_of_mem hj)))

/-- An absolute bound and common denominator bound both rational components. -/
theorem height_of_dvd_and_abs {q : ℚ} {D K L : ℕ}
    (hDpos : 0 < D) (hD : q.den ∣ D) (hDL : D ≤ 2 ^ L) (habs : |q| ≤ (2 : ℚ) ^ K) :
    EF1FPO.V5RamSize.Height (K + L) q := by
  have hd := Nat.le_of_dvd hDpos hD
  have hdpos : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hden : (q.den : ℚ) ≤ (2 : ℚ) ^ L := by exact_mod_cast hd.trans hDL
  have hn : (q.num : ℚ) = q * (q.den : ℚ) := by
    calc
      (q.num : ℚ) = (q.num : ℚ) / (q.den : ℚ) * q.den := (div_mul_cancel₀ _ hdpos.ne').symm
      _ = _ := by rw [Rat.num_div_den]
  have habsNum : |(q.num : ℚ)| ≤ (2 : ℚ) ^ (K + L) := by
    rw [hn, abs_mul, abs_of_nonneg hdpos.le, pow_add]
    exact mul_le_mul habs hden hdpos.le (by positivity)
  have hnum : q.num.natAbs ≤ 2 ^ (K + L) := by
    have hn' : (q.num.natAbs : ℚ) = |(q.num : ℚ)| := by
      calc
        (q.num.natAbs : ℚ) = ((q.num.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
        _ = |(q.num : ℚ)| := by rw [Int.natCast_natAbs, Int.cast_abs]
    rw [← hn'] at habsNum
    exact_mod_cast habsNum
  have hden' : q.den ≤ 2 ^ (K + L) :=
    hd.trans (hDL.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨hnum,hden'⟩

/-- An absolute bound and common denominator bound the stored rational's bit length. -/
theorem ratBits_of_dvd_and_abs {q : ℚ} {D K L : ℕ}
    (hDpos : 0 < D) (hD : q.den ∣ D) (hDL : D ≤ 2 ^ L) (habs : |q| ≤ (2 : ℚ) ^ K) :
    RAM.ratBits q ≤ 3 + 2 * (K + L) :=
  (height_of_dvd_and_abs hDpos hD hDL habs).ratBits

/-- Selecting either operand via a minimum or maximum preserves a common
denominator and an absolute bound. -/
theorem rational_min_max_envelope {x y B : ℚ} {D : ℕ}
    (hx : x.den ∣ D) (hy : y.den ∣ D) (hxb : |x| ≤ B) (hyb : |y| ≤ B) :
    (min x y).den ∣ D ∧ |min x y| ≤ B ∧ (max x y).den ∣ D ∧ |max x y| ≤ B := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h, max_eq_right h] using
      (show x.den ∣ D ∧ |x| ≤ B ∧ y.den ∣ D ∧ |y| ≤ B from ⟨hx, hxb, hy, hyb⟩)
  · simpa only [min_eq_right h, max_eq_left h] using
      (show y.den ∣ D ∧ |y| ≤ B ∧ x.den ∣ D ∧ |x| ≤ B from ⟨hy, hyb, hx, hxb⟩)

/-- An affine combination of bounded values has magnitude at most the bound
on one product times the number of terms, including the constant term. -/
theorem affine_abs_bound {ι : Type*} (I : Finset ι) (x a : ι → ℚ)
    (b B M : ℚ) (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hx : ∀ i ∈ I, |x i| ≤ M) (ha : ∀ i ∈ I, |a i| ≤ B) (hb : |b| ≤ B) :
    |b + ∑ i ∈ I, a i * x i| ≤ (I.card + 1 : ℚ) * B * M := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
  have hb' : |b| ≤ B * M := hb.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hM hB)
  calc
    |b + ∑ i ∈ I, a i * x i| ≤ |b| + |∑ i ∈ I, a i * x i| := abs_add_le _ _
    _ ≤ |b| + ∑ i ∈ I, |a i * x i| :=
      add_le_add le_rfl (abs_sum_le_sum_abs _ _)
    _ ≤ B * M + ∑ i ∈ I, B * M := add_le_add hb' (sum_le_sum (fun i hi => by
      rw [abs_mul]
      exact mul_le_mul (ha i hi) (hx i hi) (abs_nonneg _) hB))
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Clipping at a fixed divisor is affine in the stored amounts. -/
theorem fixed_divisor_affine_form {ι : Type*} (I : Finset ι) (x : ι → ℚ)
    (balance divisor : ℚ) :
    (balance - ∑ i ∈ I, x i) / divisor =
      balance / divisor + ∑ i ∈ I, (-divisor⁻¹) * x i := by
  simp only [div_eq_mul_inv, neg_mul, sum_neg_distrib, ← mul_sum]
  ring

/-- A divisor formed from a reserve size and a finite utility sum has a
bounded inverse whenever the input heights are bounded. -/
theorem inverse_utility_sum_height {ι : Type*} (I : Finset ι) (u : ι → ℚ)
    (reserve : ℚ) {L : ℕ}
    (hReserve : EF1FPO.V5RamSize.Height L reserve)
    (hUtility : ∀ i ∈ I, 0 ≤ u i ∧ EF1FPO.V5RamSize.Height L (u i)) :
    EF1FPO.V5RamSize.Height (L + (L * (I.card + 1) + I.card) + 1)
      (reserve + ∑ i ∈ I, u i)⁻¹ := by
  exact (hReserve.add (EF1FPO.V5RamSize.height_sum_nonneg I u hUtility)).inv

/-- Successive affine updates add the per-round coefficient lengths to the
rational bit bound. The coefficients may be chosen separately at each step
and output coordinate after comparing stored values. -/
theorem affineTrace_ratBits {ι : Type*} [Fintype ι] (state : ℕ → ι → ℚ)
    (factor : ℕ → ℕ) {rounds D seedAbs seedDen coefAbs coefDen dim : ℕ}
    (hD : 0 < D) (hSeedDen : D ≤ 2 ^ seedDen)
    (hSeedDvd : ∀ i, (state 0 i).den ∣ D)
    (hSeedAbs : ∀ i, |state 0 i| ≤ (2 : ℚ) ^ seedAbs)
    (hCard : Fintype.card ι + 1 ≤ 2 ^ dim)
    (hFactor : ∀ r < rounds, 0 < factor r ∧ Nat.size (factor r) ≤ coefDen)
    (hStep : ∀ r < rounds, ∀ j, ∃ (a : ι → ℚ) (b : ℚ),
      state (r + 1) j = b + ∑ i, a i * state r i ∧
      b.den ∣ factor r ∧ |b| ≤ (2 : ℚ) ^ coefAbs ∧
      ∀ i, (a i).den ∣ factor r ∧ |a i| ≤ (2 : ℚ) ^ coefAbs) :
    ∀ r ≤ rounds, ∀ j, RAM.ratBits (state r j) ≤
      3 + 2 * (seedAbs + seedDen + r * (dim + coefAbs + coefDen)) := by
  classical
  let denAt := fun r => D * ∏ k ∈ range r, factor k
  let exponent := fun r => seedAbs + r * (dim + coefAbs)
  have hPos (r : ℕ) (hr : r ≤ rounds) : 0 < denAt r := by
    exact Nat.mul_pos hD (prod_pos fun j hj =>
      (hFactor j ((mem_range.mp hj).trans_le hr)).1)
  have hStepDen (r : ℕ) : denAt (r + 1) = factor r * denAt r := by
    simp only [denAt, prod_range_succ]
    ac_rfl
  have hCard' : (Fintype.card ι + 1 : ℚ) ≤ (2 : ℚ) ^ dim := by
    exact_mod_cast hCard
  have hState (r : ℕ) (hr : r ≤ rounds) (j : ι) :
      (state r j).den ∣ denAt r ∧ |state r j| ≤ (2 : ℚ) ^ exponent r := by
    induction r generalizing j with
    | zero =>
      simpa [denAt, exponent] using (show
        (state 0 j).den ∣ D ∧ |state 0 j| ≤ (2 : ℚ) ^ seedAbs from
        ⟨hSeedDvd j, hSeedAbs j⟩)
    | succ r ih =>
      have hr' : r < rounds := Nat.lt_of_succ_le hr
      have hOld (i : ι) := ih hr'.le i
      obtain ⟨a, b, he, hbD, hbB, ha⟩ := hStep r hr' j
      have hdiv := affine_denominator_dvd univ (state r) a b (denAt r) (factor r)
        (fun i _ => (hOld i).1) (fun i _ => (ha i).1) hbD
      have hnum := affine_abs_bound univ (state r) a b ((2 : ℚ) ^ coefAbs) ((2 : ℚ) ^ exponent r)
        (by positivity) (one_le_pow₀ (by norm_num))
        (fun i _ => (hOld i).2) (fun i _ => (ha i).2) hbB
      refine ⟨?_, ?_⟩
      · rw [he, hStepDen r]
        exact hdiv
      · rw [he]
        calc
          _ ≤ (Fintype.card ι + 1 : ℚ) * (2 : ℚ) ^ coefAbs * (2 : ℚ) ^ exponent r := by
            simpa only [card_univ] using hnum
          _ ≤ (2 : ℚ) ^ dim * (2 : ℚ) ^ coefAbs * (2 : ℚ) ^ exponent r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCard' (by positivity)) (by positivity)
          _ = (2 : ℚ) ^ exponent (r + 1) := by
            rw [← pow_add, ← pow_add]
            congr 1
            simp only [exponent, Nat.add_mul, one_mul]
            omega
  intro r hr j
  have hSize : (∑ k ∈ range r, Nat.size (factor k)) ≤ r * coefDen := by
    calc
      _ ≤ ∑ _ ∈ range r, coefDen :=
        sum_le_sum (fun k hk => (hFactor k ((mem_range.mp hk).trans_le hr)).2)
      _ = _ := by simp
  have hProd : (∏ k ∈ range r, factor k) ≤ 2 ^ (r * coefDen) :=
    (Lax109476Proofs.RationalSizeBounds.product_le_two_pow_sum_size (range r) factor).trans
      (Nat.pow_le_pow_right (by decide) hSize)
  have hDen : denAt r ≤ 2 ^ (seedDen + r * coefDen) := by
    rw [pow_add]
    exact Nat.mul_le_mul hSeedDen hProd
  have hb := ratBits_of_dvd_and_abs (hPos r hr) (hState r hr j).1 hDen (hState r hr j).2
  apply hb.trans
  simp only [exponent, Nat.mul_add]
  omega

end AdditamentPB
