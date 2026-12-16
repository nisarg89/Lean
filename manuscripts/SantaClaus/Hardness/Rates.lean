import SantaClaus.Hardness.ScanBounds

/-! Rate conditions and polynomial-time power rounding. -/
noncomputable section
namespace SantaClaus
open Filter Topology
open scoped Classical

/-- A finite table will only need the entries for the retained leading bits. -/
-- uses: roundPower_ceil
theorem powerTable {e : ℝ} (he : 0 ≤ e) :
    ∃ (N : ℕ) (f : ℕ → ℕ), ∀ q : ℕ, 1 ≤ q →
      0 < f q ∧ (q : ℝ)^e ≤ f q ∧ (f q : ℝ) ≤ 2 * (q : ℝ)^e ∧
      (N < q → ((q : ℝ) + 1)^e ≤ f q) := by
  have hlim : ∀ᶠ q : ℕ in atTop, (⌈((q : ℝ) + 1)^e⌉₊ : ℝ) ≤ 2 * (q : ℝ)^e := by
    rcases he.eq_or_lt with h | h
    · subst e
      simp
    have hi : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hr : Tendsto (fun q : ℕ => (1 + (q : ℝ)⁻¹)^e) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hi).rpow_const (Or.inr he)
    have hp : Tendsto (fun q : ℕ => (q : ℝ)^e) atTop atTop :=
      (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop (0 : ℕ), hr.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3/2)),
      hp.eventually (eventually_ge_atTop 2)] with q hq h₁ h₂
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have h₃ : ((q : ℝ) + 1)^e ≤ 3/2 * (q : ℝ)^e := by
      rw [show (q : ℝ) + 1 = (1 + (q : ℝ)⁻¹) * q by field_simp,
        Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right h₁.le (by positivity)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ((q : ℝ) + 1)^e)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
  refine ⟨N, fun q => if N < q then ⌈((q : ℝ) + 1)^e⌉₊ else ⌈(q : ℝ)^e⌉₊, ?_⟩
  intro q hq
  dsimp only
  split_ifs with h
  · have hq' : 0 < (q : ℝ) := by positivity
    refine ⟨Nat.ceil_pos.mpr (by positivity), ?_, hN q h.le, fun _ => Nat.le_ceil _⟩
    exact (Real.rpow_le_rpow (by positivity) (by linarith : (q : ℝ) ≤ q + 1) he).trans (Nat.le_ceil _)
  · have hq' : 0 < (q : ℝ) := by positivity
    exact ⟨Nat.ceil_pos.mpr (by positivity), (roundPower_ceil he hq).1, (roundPower_ceil he hq).2,
      fun hn => (h hn).elim⟩

-- uses:
theorem rationalScale (e : ℚ) (he : 0 ≤ e) (i : ℕ) :
    ((2 : ℝ) ^ (e.den * i)) ^ (e : ℝ) = (2 : ℝ) ^ (e.num.toNat * i) := by
  have hden : (e.den : ℝ) ≠ 0 := by exact_mod_cast e.den_pos.ne'
  have hn : (e.num.toNat : ℝ) = (e.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr he)
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) (e.num.toNat * i)]
  push_cast
  rw [Rat.cast_def, hn]
  congr 1
  field_simp

-- uses:
theorem dropNatBits (n r : ℕ) : (natBits n).drop r = natBits (n / 2^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div2_val]
    rw [← List.drop_drop (j := r) (i := 1), ih]
    simp [natBits, Nat.div2_bits_eq_tail]

-- uses: rationalScale
theorem scaledPowerTable (e : ℚ) (he : 0 ≤ e) (n i : ℕ) (hn : 0 < n)
    {N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ q : ℕ, 1 ≤ q →
      0 < f q ∧ (q : ℝ)^(e : ℝ) ≤ f q ∧ (f q : ℝ) ≤ 2 * (q : ℝ)^(e : ℝ) ∧
      (N < q → ((q : ℝ) + 1)^(e : ℝ) ≤ f q))
    (hsize : 0 < i → N.size < (natBits (n / 2^(e.den * i))).length) :
    let q := n / 2^(e.den * i)
    let m := 2^(e.num.toNat * i) * f q
    0 < f q ∧ (n : ℝ)^(e : ℝ) ≤ m ∧ (m : ℝ) ≤ 2 * (n : ℝ)^(e : ℝ) := by
  let q := n / 2^(e.den * i)
  have hq : 0 < i → N < q := by
    intro hi
    by_contra! h
    exact (not_lt_of_ge (Nat.size_le_size h)) (by simpa [natBits, Nat.size_eq_bits_len, q] using hsize hi)
  have hq' : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos i with h | h
    · simpa [q, h]
    · exact Nat.zero_lt_of_lt (hq h)
  obtain ⟨hfq, h₁, h₂, h₃⟩ := hf q hq'
  have he' : 0 ≤ (e : ℝ) := by exact_mod_cast he
  have hlow : (q : ℝ) * (2 : ℝ)^(e.den * i) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n (2^(e.den * i))
  have hhigh : (n : ℝ) ≤ ((q : ℝ) + 1) * (2 : ℝ)^(e.den * i) := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(e.den * i))).mp
      (Nat.lt_succ_self q)).le
  refine ⟨hfq, ?_, ?_⟩
  · change (n : ℝ)^(e : ℝ) ≤ ((2^(e.num.toNat*i) * f q : ℕ) : ℝ)
    push_cast
    rcases Nat.eq_zero_or_pos i with h | h
    · simpa [h, q] using h₁
    · apply (Real.rpow_le_rpow (by positivity) hhigh he').trans
      rw [Real.mul_rpow (by positivity) (by positivity), rationalScale e he, mul_comm]
      exact mul_le_mul_of_nonneg_left (h₃ (hq h)) (by positivity)
  · change ((2^(e.num.toNat*i) * f q : ℕ) : ℝ) ≤ _
    push_cast
    have h := Real.rpow_le_rpow (by positivity) hlow he'
    rw [Real.mul_rpow (by positivity) (by positivity), rationalScale e he] at h
    calc
      _ ≤ (2 : ℝ)^(e.num.toNat*i) * (2 * (q : ℝ)^(e : ℝ)) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 2 * ((q : ℝ)^(e : ℝ) * (2 : ℝ)^(e.num.toNat*i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

-- uses: powerTable scaledPowerTable dropNatBits shiftNatBits natBits_injective leadingBits
theorem rationalPowerRounding (e : ℚ) (he : 0 ≤ e) : PowerRounding e := by
  obtain ⟨N, f, hf⟩ := powerTable (by exact_mod_cast he : 0 ≤ (e : ℝ))
  let T := fun w : Word => natBits (f (Function.invFun natBits w))
  obtain ⟨M, C, d, hM⟩ := leadingBits e.num.toNat e.den N.size e.den_pos T
  refine ⟨M, C, d, ?_⟩
  intro n
  obtain ⟨w, hw, i, hsize, _, hy⟩ := hM (natBits n.val)
  refine ⟨w, hw, ?_⟩
  rw [dropNatBits] at hsize hy
  obtain ⟨hq, hlo, hhi⟩ := scaledPowerTable e he n.val i n.property hf hsize
  refine ⟨2^(e.num.toNat * i) * f (n.val / 2^(e.den * i)), ?_, hlo, hhi⟩
  rw [hy, shiftNatBits hq]
  unfold T
  rw [Function.leftInverse_invFun natBits_injective _]

end SantaClaus
