import Mathlib

/-! Two-generation contraction in the colored tree of Proposition 2. -/
noncomputable section
namespace SantaClaus

theorem twoGenerationContraction {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ j, p j ≤ 1) (allowed : Finset (Fin n)) :
    ∑ j ∈ allowed, p j * (∑ i ∈ Finset.univ.erase j, p i) ≤ 1 - 1 / (n : ℝ) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) p
  simp at cs
  have hs : (∑ j, p j) ^ 2 ≤ 1 :=
    pow_le_one₀ (Finset.sum_nonneg fun j _ => hp j) ht
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ allowed)
    fun j _ _ => mul_nonneg (hp j) (Finset.sum_nonneg fun i _ => hp i)).trans ?_
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), mul_sub, ← pow_two]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← pow_two]
  have h : (1 : ℝ) / n ≤ 1 - ((∑ j, p j) ^ 2 - ∑ j, p j ^ 2) :=
    (div_le_iff₀ (by positivity)).2 (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hs)])
  linarith

theorem contractedMomentBound {n : ℕ} (hn : 0 < n) (M : ℕ → ℝ) (P : ℝ)
    (h0 : M 0 ≤ n * P) (hs : ∀ d, M (d+1) ≤ (1 - 1/(n : ℝ)) * M d + P) :
    ∀ d, M d ≤ n * P := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by linarith))
  intro d
  induction d with
  | zero => exact h0
  | succ d ih =>
    calc
      M (d + 1) ≤ (1 - 1/(n:ℝ)) * M d + P := hs d
      _ ≤ (1 - 1/(n:ℝ)) * (n * P) + P := by gcongr
      _ = n * P := by field_simp; ring

/-- In expanding a power of a sum, charge mixed terms to ordered pairs of distinct
summands. This uses only pairwise independence after conditioning on two generations. -/
theorem branchPower {α : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (x : α → ℝ) (hx : ∀ a ∈ s, 0 ≤ x a) (k : ℕ) :
    (∑ a ∈ s, x a) ^ (k + 1) ≤ (∑ a ∈ s, x a ^ (k + 1)) +
      (k + 1 : ℝ) * (s.card : ℝ) ^ k *
        ∑ a ∈ s, ∑ b ∈ s.erase a, x a ^ k * x b := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s x hs
  have hsum : x i ≤ ∑ a ∈ s, x a := Finset.single_le_sum hx hi
  have hi0 := hx i hi
  have hsum0 := hi0.trans hsum
  have htop : ∑ a ∈ s, x a ≤ s.card * x i := by
    simpa using Finset.sum_le_card_nsmul s x (x i) hmax
  have hsingle : x i ^ (k+1) ≤ ∑ a ∈ s, x a ^ (k+1) :=
    Finset.single_le_sum (fun a ha => pow_nonneg (hx a ha) _) hi
  have hm : (∑ b ∈ s.erase i, x i ^ k * x b) ≤
      ∑ a ∈ s, ∑ b ∈ s.erase a, x a ^ k * x b :=
    Finset.single_le_sum (f := fun a => ∑ b ∈ s.erase a, x a ^ k * x b)
      (fun a ha => Finset.sum_nonneg fun b hb =>
        mul_nonneg (pow_nonneg (hx a ha) _) (hx b (Finset.mem_of_mem_erase hb))) hi
  have hpow := (le_abs_self _).trans (abs_pow_sub_pow_le (∑ a ∈ s, x a) (x i) (k+1))
  rw [abs_of_nonneg (sub_nonneg.mpr hsum), abs_of_nonneg hsum0, abs_of_nonneg hi0,
    max_eq_left hsum, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hpow
  apply sub_le_iff_le_add'.mp
  calc
    _ ≤ (∑ a ∈ s, x a) ^ (k+1) - x i ^ (k+1) := sub_le_sub_left hsingle _
    _ ≤ _ := hpow
    _ ≤ ((∑ a ∈ s, x a) - x i) * (k + 1 : ℝ) * (s.card * x i) ^ k := by
      have := sub_nonneg.mpr hsum
      gcongr
    _ = (k + 1 : ℝ) * (s.card : ℝ) ^ k * (∑ b ∈ s.erase i, x i ^ k * x b) := by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hi, mul_pow]
      ring
    _ ≤ _ := by gcongr

/-- The averaged mixed terms admit a polynomial bound in the number of branches
and the lower moments. The weights can already include the first two generations. -/
-- uses: branchPower
theorem branchMoment {α Ω : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (T : Finset Ω) (w : Ω → ℝ) (hw : ∀ z ∈ T, 0 ≤ w z)
    (x : Ω → α → ℝ) (hx : ∀ z ∈ T, ∀ a ∈ s, 0 ≤ x z a)
    (k : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (hm : ∀ a ∈ s, ∀ b ∈ s.erase a, ∑ z ∈ T, w z * (x z a ^ k * x z b) ≤ C) :
    ∑ z ∈ T, w z * (∑ a ∈ s, x z a) ^ (k + 1) ≤
      (∑ z ∈ T, w z * ∑ a ∈ s, x z a ^ (k + 1)) +
      (k + 1 : ℝ) * (s.card : ℝ) ^ (k + 2) * C := by
  let K := (k+1 : ℝ) * (s.card : ℝ) ^ k
  let cross := fun (z : Ω) => ∑ a ∈ s, ∑ b ∈ s.erase a, x z a ^ k * x z b
  have hcross : ∑ z ∈ T, w z * cross z ≤ (s.card : ℝ) ^ 2 * C := by
    unfold cross
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, pow_two, mul_assoc]
    have hh (a : α) (ha : a ∈ s) :
        ∑ z ∈ T, ∑ b ∈ s.erase a, w z * (x z a ^ k * x z b) ≤ s.card * C := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ C (hm a ha)).trans ?_
      rw [nsmul_eq_mul]
      have hh' := Finset.card_le_card (Finset.erase_subset a s)
      gcongr
    simpa using Finset.sum_le_card_nsmul _ _ ((s.card : ℝ) * C) hh
  have hmain (z : Ω) (hz : z ∈ T) :
      w z * (∑ a ∈ s, x z a) ^ (k + 1) ≤
        w z * (∑ a ∈ s, x z a ^ (k + 1)) + K * (w z * cross z) := by
    exact (mul_le_mul_of_nonneg_left (branchPower s hs (x z) (hx z hz) k) (hw z hz)).trans_eq
      (by unfold K cross; ring)
  refine (Finset.sum_le_sum hmain).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hK : 0 ≤ K := by unfold K; positivity
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hcross hK).trans_eq (by unfold K; rw [pow_add]; ring)

/-- Moment number k + 1 is bounded by a monomial of degree depending only on k. -/
def momentDegree : ℕ → ℕ
  | 0 => 2
  | k+1 => momentDegree k + 3*k + 12

/-- The local block contains the root and at most n children. The remaining at most
n² terms are grandchildren. Their mixed terms use moments k+1 and 1. -/
def blockError (n k : ℕ) (A L : ℝ) : ℝ :=
  (n + 1 : ℝ) ^ (k+2) + (k + 2 : ℝ) * ((n:ℝ)^2 + 1) ^ (k+3) *
    (max ((n + 1 : ℝ) ^ (k+1)) A * max (n + 1 : ℝ) L)

theorem blockError_bound {n : ℕ} (hn : 0 < n) (k : ℕ) (A L : ℝ)
    (hA : A ≤ (n + 1 : ℝ) ^ momentDegree k) (hL : L ≤ (n + 1 : ℝ)^2) :
    blockError n k A L ≤ (n + 1 : ℝ) ^ (momentDegree k + 3*k + 11) := by
  let N := (n + 1 : ℝ)
  have hN : (2:ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 2 ≤ n+1 by omega)
  have h1 : (1:ℝ) ≤ N := by linarith
  have he : k + 1 ≤ momentDegree k := by
    cases k <;> rw [momentDegree] <;> omega
  have hA' : max (N ^ (k+1)) A ≤ N ^ momentDegree k :=
    max_le (pow_le_pow_right₀ h1 he) hA
  have hL' : max N L ≤ N ^ 2 := max_le (by nlinarith) hL
  have hcard : (n:ℝ) ^ 2 + 1 ≤ N ^ 2 := by dsimp [N]; nlinarith
  have hk : (k + 2:ℝ) ≤ N ^ (k+2) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hN (k+2))
    exact_mod_cast (Nat.lt_two_pow_self (n := k+2)).le
  let d := momentDegree k + 3 * k + 10
  have hp : N ^ (k+2) ≤ N ^ d := pow_le_pow_right₀ h1 (by dsimp [d]; omega)
  have hb : (k+2:ℝ) * ((n:ℝ)^2 + 1) ^ (k+3) *
      (max (N ^ (k+1)) A * max N L) ≤ N ^ d := by
    calc
      _ ≤ N ^ (k+2) * (N^2)^(k+3) * (N ^ momentDegree k * N^2) := by
        have hn0 : 0 ≤ N := by linarith
        gcongr
      _ = N ^ d := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        dsimp [d]
        omega
  calc
    blockError n k A L ≤ N ^ d + N ^ d := add_le_add hp hb
    _ = N ^ d * 2 := (mul_two _).symm
    _ ≤ N ^ d * N := mul_le_mul_of_nonneg_left hN (by dsimp [N]; positivity)
    _ = N ^ (d + 1) := (pow_succ _ _).symm

/-- Uniform over the truncation depth. M k d denotes the largest moment of order
k + 1 among incoming colors at depth d in blocks of two generations. -/
-- uses: contractedMomentBound blockError_bound
theorem uniformMomentBound {n : ℕ} (hn : 0 < n) (M : ℕ → ℕ → ℝ)
    (h0 : ∀ k, M k 0 ≤ (n + 1 : ℝ) ^ (k+1))
    (h1 : ∀ d, M 0 (d+1) ≤ (1 - 1/(n:ℝ)) * M 0 d + (n + 1 : ℝ))
    (hs : ∀ k d, M (k+1) (d+1) ≤ (1 - 1/(n:ℝ)) * M (k+1) d +
      blockError n k (M k d) (M 0 d)) :
    ∀ k d, M k d ≤ (n + 1 : ℝ) ^ momentDegree k := by
  let N := (n + 1 : ℝ)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hN : (1:ℝ) ≤ N := by dsimp [N]; linarith
  have hnN : (n:ℝ) ≤ N := by dsimp [N]; linarith
  have hN0 : 0 ≤ N := by linarith
  have hfirst (d : ℕ) : M 0 d ≤ N ^ 2 := by
    have hb : M 0 0 ≤ n * N := by
      refine (h0 0).trans ?_
      change N ^ 1 ≤ n * N
      rw [pow_one]
      exact le_mul_of_one_le_left hN0 hn'
    exact (contractedMomentBound hn (M 0) N hb h1 d).trans (by rw [pow_two]; gcongr)
  intro k
  induction k with
  | zero => exact hfirst
  | succ k ih =>
    let t := momentDegree k + 3*k + 11
    have hp : 0 ≤ N ^ t := by positivity
    have hb : M (k+1) 0 ≤ n * N ^ t := by
      refine (h0 _).trans (le_trans ?_ (le_mul_of_one_le_left hp hn'))
      exact pow_le_pow_right₀ hN (by dsimp [t]; omega)
    have hstep (d : ℕ) : M (k+1) (d+1) ≤
        (1 - 1/(n:ℝ)) * M (k+1) d + N ^ t :=
      (hs k d).trans (add_le_add le_rfl (blockError_bound hn k _ _ (ih d) (hfirst d)))
    intro d
    calc
      _ ≤ n * N ^ t := contractedMomentBound hn _ _ hb hstep d
      _ ≤ N * N ^ t := mul_le_mul_of_nonneg_right hnN hp
      _ = N ^ (t + 1) := (pow_succ' _ _).symm
      _ = (n + 1 : ℝ) ^ momentDegree (k+1) := by rw [momentDegree]

end SantaClaus
