import AdditamentCore.Proofs.Entropy.Bounds

/-! The unique-winner family for every smaller harmonic entropy factor. -/

namespace AdditamentPB

open Finset

noncomputable def harmonicTangent : ℝ := Real.pi ^ 2 / 6 - 1

private theorem hasSum_harmonic_at_one :
    HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
  simpa [Nat.cast_add, show (2 : ℝ) = 1 + 1 by norm_num, add_assoc] using
    hasSum_reciprocal_difference 0 1

theorem harmonicExtension_at_one : harmonicExtension 1 = 1 := by
  simpa [harmonicExtension, show (2 : ℝ) = 1 + 1 by norm_num, add_assoc] using
    hasSum_harmonic_at_one.tsum_eq

private theorem reciprocal_tangent_error {t h : ℝ} (ht : 0 < t) (hth : 0 < t + h) :
    1 / (t + h) - 1 / t + h / t ^ 2 = h ^ 2 / (t ^ 2 * (t + h)) := by
  field_simp [ht.ne', hth.ne']
  ring

private theorem term_tangent_error {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) +
      (x - 1) * (1 / ((k : ℝ) + 2) ^ 2)) -
      (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + x)) =
      (x - 1) ^ 2 / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1 + x)) := by
  have h := reciprocal_tangent_error (t := (k : ℝ) + 2) (h := x - 1) (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [show (k : ℝ) + 2 + (x - 1) = (k : ℝ) + 1 + x by ring] at h
  rw [mul_one_div]
  linarith

theorem harmonicExtension_tangent {x : ℝ} (hx : 0 ≤ x) :
    harmonicExtension x ≤ 1 + harmonicTangent * (x - 1) ∧
      (x ≠ 1 → harmonicExtension x < 1 + harmonicTangent * (x - 1)) := by
  let A := fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + x)
  let B := fun k : ℕ => (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) +
    (x - 1) * (1 / ((k : ℝ) + 2) ^ 2)
  have hsA : Summable A := summable_harmonicExtension hx
  have hsB : HasSum B (1 + harmonicTangent * (x - 1)) := by
    rw [mul_comm, harmonicTangent]
    exact hasSum_harmonic_at_one.add (hasSum_shifted_reciprocal_sq.mul_left (x - 1))
  have hAB (k) : A k ≤ B k := by
    apply sub_nonneg.mp
    change 0 ≤ B k - A k
    rw [show B k - A k =
      (x - 1) ^ 2 / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1 + x)) from term_tangent_error hx k]
    positivity
  have hlt (hne : x ≠ 1) : A 0 < B 0 := by
    apply sub_pos.mp
    change 0 < B 0 - A 0
    have hzero : B 0 - A 0 = (x - 1) ^ 2 / (((0 : ℝ) + 2) ^ 2 * ((0 : ℝ) + 1 + x)) := by
      simpa only [A, B, Nat.cast_zero] using term_tangent_error hx 0
    rw [hzero]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  unfold harmonicExtension
  rw [← hsB.tsum_eq]
  exact ⟨Summable.tsum_le_tsum hAB hsA hsB.summable,
    fun hne => Summable.tsum_lt_tsum hAB (hlt hne) hsA hsB.summable⟩

/-- There is one unanimously valued expensive candidate, followed by `n` cheap candidates. -/
noncomputable def entropySharpElection (n : ℕ) (hn : 2 ≤ n) : Election n (n + 1) where
  voters_pos := by omega
  candidates_pos := by omega
  budget := 2 * n
  budget_pos := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  cost c := if c.val = 0 then n else 1
  cost_pos c := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    split <;> positivity
  utility i c := if c.val = 0 then 1 else
    if (c.val - 1 + n - i.val) % n < Nat.floor (entropyConstant * n) then 1 / (n : ℝ) else 0
  utility_nonneg i c := by
    split
    · norm_num
    · split <;> positivity
  utility_le_one i c := by
    have hone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    split
    · exact le_rfl
    · split
      · exact (div_le_one (zero_lt_one.trans_le hone)).mpr hone
      · norm_num
  utility_attains_one i := ⟨0, by simp⟩

private theorem sharp_cost {n : ℕ} (hn : 2 ≤ n) (c : Fin (n + 1)) :
    (entropySharpElection n hn).cost c = if c = 0 then (n : ℝ) else 1 := by
  by_cases hc : c = 0
  · subst c
    rfl
  · have hcv : c.val ≠ 0 := fun h => hc (Fin.ext h)
    simp [entropySharpElection, hc]

private theorem sharp_expensive_utility {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (entropySharpElection n hn).utility i 0 = 1 := rfl

private theorem sharp_cheap_utility {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (entropySharpElection n hn).utility i j.succ =
      if (j - i).val < Nat.floor (entropyConstant * n) then 1 / (n : ℝ) else 0 := by
  have hval : j.val + n - i.val = n - i.val + j.val := by omega
  simp [entropySharpElection, Fin.val_sub, hval]

private theorem sharp_support_sum {n k : ℕ} (hk : k ≤ n) (e : Fin n ≃ Fin n) :
    (∑ i, if (e i).val < k then 1 / (n : ℝ) else 0) = (k : ℝ) / n := by
  rw [Equiv.sum_comp e (fun i : Fin n => if i.val < k then 1 / (n : ℝ) else 0)]
  rw [← sum_filter]
  simp [Fin.card_filter_val_lt, min_eq_right hk, div_eq_mul_inv]

private theorem sharp_row_value {n : ℕ} (hn : 2 ≤ n)
    (hk : Nat.floor (entropyConstant * n) ≤ n) (i : Fin n) :
    (entropySharpElection n hn).value i univ = 1 + (Nat.floor (entropyConstant * n) : ℝ) / n := by
  let : NeZero n := ⟨by omega⟩
  let e : Fin n ≃ Fin n :=
    { toFun := fun j => j - i
      invFun := fun j => j + i
      left_inv := fun j => sub_add_cancel j i
      right_inv := fun j => add_sub_cancel_right j i }
  change (∑ c, (entropySharpElection n hn).utility i c) = _
  rw [Fin.sum_univ_succ, sharp_expensive_utility]
  simp_rw [sharp_cheap_utility]
  congr 1
  exact sharp_support_sum hk e

private theorem sharp_cheap_column_value {n : ℕ} (hn : 2 ≤ n)
    (hk : Nat.floor (entropyConstant * n) ≤ n) (j : Fin n) :
    (∑ i, (entropySharpElection n hn).utility i j.succ) =
      (Nat.floor (entropyConstant * n) : ℝ) / n := by
  let : NeZero n := ⟨by omega⟩
  let e : Fin n ≃ Fin n :=
    { toFun := fun i => j - i
      invFun := fun i => j - i
      left_inv := fun i => sub_sub_cancel j i
      right_inv := fun i => sub_sub_cancel j i }
  simp_rw [sharp_cheap_utility]
  exact sharp_support_sum hk e

private theorem sharp_hare_rate {n : ℕ} (hn : 2 ≤ n) :
    (entropySharpElection n hn).rate .hare = 1 / 2 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change (n : ℝ) / (2 * n) = 1 / 2
  field_simp [hpos.ne']

private theorem sharp_split_zero {n : ℕ} (Z : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ) :
    (∑ c ∈ Z, f c) =
      (if 0 ∈ Z then f 0 else 0) + ∑ c ∈ Z.erase 0, f c := by
  by_cases h : 0 ∈ Z
  · rw [ite_eq_left h]
    exact (sum_erase_add Z f h).symm.trans (add_comm ..)
  · simp [h]

private theorem sharp_costOf {n : ℕ} (hn : 2 ≤ n) (Z : Finset (Fin (n + 1))) :
    (entropySharpElection n hn).costOf Z =
      (if 0 ∈ Z then (n : ℝ) else 0) + ((Z.erase 0).card : ℝ) := by
  unfold Election.costOf
  rw [sharp_split_zero]
  simp only [sharp_cost, ite_true]
  congr 1
  rw [show (∑ c ∈ Z.erase 0, if c = 0 then (n : ℝ) else 1) =
    ∑ _c ∈ Z.erase 0, (1 : ℝ) from sum_congr rfl (fun c hc => by simp [(mem_erase.mp hc).1])]
  simp

private theorem sharp_total_value {n : ℕ} (hn : 2 ≤ n) (Z : Finset (Fin (n + 1)))
    (hk : Nat.floor (entropyConstant * n) ≤ n) :
    (∑ i, (entropySharpElection n hn).value i Z) =
      (if 0 ∈ Z then (n : ℝ) else 0) +
        ((Z.erase 0).card : ℝ) * ((Nat.floor (entropyConstant * n) : ℝ) / n) := by
  let E := entropySharpElection n hn
  change (∑ i, ∑ c ∈ Z, E.utility i c) = _
  rw [sum_comm, sharp_split_zero]
  have hcol : (∑ i, E.utility i 0) = (n : ℝ) := by
    simp [E, sharp_expensive_utility]
  rw [hcol]
  congr 1
  rw [show (∑ c ∈ Z.erase 0, ∑ i, E.utility i c) =
    ∑ _c ∈ Z.erase 0, ((Nat.floor (entropyConstant * n) : ℝ) / n) from
    sum_congr rfl (fun c hc => by
      cases c using Fin.cases with
      | zero => exact ((mem_erase.mp hc).1 rfl).elim
      | succ j => exact sharp_cheap_column_value hn hk j)]
  simp

private theorem sharp_harmonicScore_singleton {n : ℕ} (hn : 2 ≤ n) :
    (entropySharpElection n hn).harmonicScore {0} = (n : ℝ) / 2 := by
  let E := entropySharpElection n hn
  let W : Finset (Fin (n + 1)) := {0}
  let P : OrdinaryPayments E W :=
    { payment := fun _ c => if c = 0 then 1 / 2 else 0
      reserve := fun _ => 1 / 2
      reserveSize_pos := fun _ => zero_lt_one
      payment_nonneg := by intro i c; split <;> norm_num
      payment_outside := by intro i c hc; simp_all [W]
      reserve_nonneg := fun _ => by norm_num
      budget := by intro i; simp [W]; norm_num
      cap := by
        intro c hc
        have hc' : c = 0 := mem_singleton.mp hc
        subst c
        simp [E, sharp_hare_rate, sharp_cost, mul_comm]
      payment_le := by
        intro i c hc
        have hc' : c = 0 := mem_singleton.mp hc
        subst c
        simp [E, sharp_expensive_utility] }
  have hval (i : Fin n) : E.value i W = 1 := by
    simp [FairDivision.additiveValue, W, E, sharp_expensive_utility]
  have hrow (i : Fin n) :
      harmonicUtility W (E.utility i) (P.payment i) = 1 := by
    rw [harmonicUtility_eq_of_saturated (fun c _ => E.utility_nonneg i c)]
    · change harmonicExtension (E.value i W) = 1
      rw [hval, harmonicExtension_at_one]
    · intro c hc
      have hc' : c = 0 := mem_singleton.mp hc
      subst c
      change (1 / 2 : ℝ) = E.utility i 0 / (1 + E.value i W)
      rw [hval, sharp_expensive_utility]
      norm_num
  have hP : E.totalHarmonic W P.payment = (n : ℝ) := by
    simp [Election.totalHarmonic, hrow]
  have hupper (Q : OrdinaryPayments E W) : E.totalHarmonic W Q.payment ≤ (n : ℝ) := by
    have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => show
      harmonicUtility W (E.utility i) (Q.payment i) ≤ 1 from by
        calc
          harmonicUtility W (E.utility i) (Q.payment i) ≤ harmonicExtension (E.value i W) :=
            harmonicUtility_le (fun c _ => E.utility_nonneg i c) (fun c _ => Q.payment_nonneg i c)
          _ = 1 := by rw [hval, harmonicExtension_at_one])
    simpa [Election.totalHarmonic] using h
  have hEntropy : E.harmonicEntropy W = (n : ℝ) := by
    unfold Election.harmonicEntropy
    refine le_antisymm (csSup_le ⟨_, ⟨P, rfl⟩⟩ (fun x ⟨Q, hQ⟩ => hQ ▸ hupper Q)) ?_
    rw [← hP]
    exact le_csSup ⟨n, fun x ⟨Q, hQ⟩ => hQ ▸ hupper Q⟩ ⟨P, rfl⟩
  change E.harmonicScore W = _
  rw [Election.harmonicScore, hEntropy, sharp_hare_rate hn, sharp_costOf hn]
  simp [W]
  ring

private theorem harmonicTangent_half_lt : (1 / 2 : ℝ) < harmonicTangent := by
  unfold harmonicTangent
  nlinarith [Real.pi_gt_three, Real.pi_pos, sq_nonneg (Real.pi - 3)]

private theorem entropyConstant_mul_tangent : entropyConstant * harmonicTangent = 1 / 2 := by
  unfold entropyConstant harmonicTangent
  have hden : Real.pi ^ 2 - 6 ≠ 0 := by nlinarith [Real.pi_gt_three, Real.pi_pos]
  field_simp [hden]
  ring

private theorem sharp_k_range {n : ℕ} (hn : 2 ≤ n) :
    0 < Nat.floor (entropyConstant * n) ∧ Nat.floor (entropyConstant * n) ≤ n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hklo : (1 : ℝ) ≤ entropyConstant * n := by
    nlinarith [mul_le_mul_of_nonneg_right one_half_lt_entropyConstant.le hnpos.le]
  have hkhi := mul_lt_mul_of_pos_right (entropyConstant_lt_decimal.trans (by norm_num : (0.776 : ℝ) < 1)) hnpos
  have hklo' : 1 ≤ Nat.floor (entropyConstant * n) :=
    Nat.le_floor (by simpa only [Nat.cast_one] using hklo)
  exact ⟨hklo', ((Nat.floor_lt (mul_nonneg entropyConstant_pos.le hnpos.le)).mpr (by simpa using hkhi)).le⟩

private theorem harmonicEntropy_tangent_total (E : Election n m) (Z : Finset (Fin m)) :
    E.harmonicEntropy Z ≤ n * (1 - harmonicTangent) + harmonicTangent * (∑ i, E.value i Z) ∧
    ((∃ i, E.value i Z ≠ 1) →
      E.harmonicEntropy Z < n * (1 - harmonicTangent) + harmonicTangent * (∑ i, E.value i Z)) := by
  obtain ⟨P, hP⟩ := exists_harmonicEntropy_max E Z
  let f := fun i => harmonicUtility Z (E.utility i) (P.payment i)
  let g := fun i => 1 + harmonicTangent * (E.value i Z - 1)
  have hrow (i : Fin n) : f i ≤ harmonicExtension (E.value i Z) :=
    harmonicUtility_le (fun c _ => E.utility_nonneg i c) (fun c _ => P.payment_nonneg i c)
  have hle (i : Fin n) : f i ≤ g i :=
    (hrow i).trans (harmonicExtension_tangent (E.value_nonneg i Z)).1
  have hsum : (∑ i, g i) = n * (1 - harmonicTangent) +
      harmonicTangent * (∑ i, E.value i Z) := by
    simp_rw [show ∀ i, g i = (1 - harmonicTangent) + harmonicTangent * E.value i Z from
      fun i => by unfold g; ring, sum_add_distrib, ← mul_sum]
    simp
    ring
  rw [← hsum, ← hP]
  refine ⟨sum_le_sum (fun i _ => hle i), ?_⟩
  rintro ⟨i, hi⟩
  exact sum_lt_sum (fun i _ => hle i) ⟨i, mem_univ _, (hrow i).trans_lt
    ((harmonicExtension_tangent (E.value_nonneg i Z)).2 hi)⟩

private theorem sharp_has_improved_voter {n : ℕ} (hn : 2 ≤ n) (Z : Finset (Fin (n + 1)))
    (h0 : 0 ∈ Z) (hZ : Z ≠ {0}) :
    ∃ i, (entropySharpElection n hn).value i Z ≠ 1 := by
  let E := entropySharpElection n hn
  have hnot : ¬ Z ⊆ ({0} : Finset (Fin (n + 1))) :=
    fun h => hZ (Subset.antisymm h (singleton_subset_iff.mpr h0))
  obtain ⟨c, hc, hc'⟩ := not_subset.mp hnot
  cases c using Fin.cases with
  | zero => exact (hc' (mem_singleton_self _)).elim
  | succ j =>
    let : NeZero n := ⟨by omega⟩
    have hcheap : E.utility j j.succ = 1 / (n : ℝ) := by
      rw [sharp_cheap_utility hn]
      have hlt : (j - j).val < Nat.floor (entropyConstant * n) := by
        simpa using (sharp_k_range hn).1
      rw [ite_eq_left hlt]
    have hpair : ({0, j.succ} : Finset (Fin (n + 1))) ⊆ Z := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact h0
      · exact mem_singleton.mp hd ▸ hc
    have hbound := sum_le_sum_of_subset_of_nonneg hpair (fun d _ _ => E.utility_nonneg j d)
    have hs : (∑ d ∈ ({0, j.succ} : Finset (Fin (n + 1))), E.utility j d) =
        1 + 1 / (n : ℝ) := by
      have hns : (0 : Fin (n + 1)) ∉ ({j.succ} : Finset (Fin (n + 1))) :=
        fun h => Fin.succ_ne_zero j (mem_singleton.mp h).symm
      rw [sum_insert hns, sum_singleton, sharp_expensive_utility, hcheap]
    rw [hs] at hbound
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact ⟨j, ne_of_gt ((lt_add_of_pos_right 1 (one_div_pos.mpr hpos)).trans_le hbound)⟩

/-- Every other committee has strictly smaller score, before any tie-breaking. -/
theorem entropySharpElection_strict_score (n : ℕ) (hn : 2 ≤ n)
    (Z : Finset (Fin (n + 1))) (hZ : Z ≠ {0}) :
    (entropySharpElection n hn).harmonicScore Z <
      (entropySharpElection n hn).harmonicScore {0} := by
  let E := entropySharpElection n hn
  let W : Finset (Fin (n + 1)) := {0}
  have hsingleton : E.harmonicScore W = (n : ℝ) / 2 := sharp_harmonicScore_singleton hn
  let k := Nat.floor (entropyConstant * n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : k ≤ n := (sharp_k_range hn).2
  have hkn : (k : ℝ) / n ≤ entropyConstant :=
    (div_le_iff₀ hnpos).mpr (Nat.floor_le (mul_nonneg entropyConstant_pos.le hnpos.le))
  have hcoef : harmonicTangent * ((k : ℝ) / n) ≤ 1 / 2 := by
    calc
      _ ≤ harmonicTangent * entropyConstant :=
        mul_le_mul_of_nonneg_left hkn ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans harmonicTangent_half_lt.le)
      _ = 1 / 2 := by rw [mul_comm, entropyConstant_mul_tangent]
  change E.harmonicScore Z < E.harmonicScore W
  rw [hsingleton, Election.harmonicScore, sharp_hare_rate hn]
  have hcst := sharp_costOf hn Z
  have hutil := sharp_total_value hn Z hk
  change E.costOf Z = _ at hcst
  change (∑ i, E.value i Z) = _ at hutil
  rw [hcst]
  have htan := harmonicEntropy_tangent_total E Z
  have hcheap := mul_nonneg (sub_nonneg.mpr hcoef) (Nat.cast_nonneg (α := ℝ) (Z.erase 0).card)
  by_cases h0 : 0 ∈ Z
  · have hstrict := htan.2 (sharp_has_improved_voter hn Z h0 hZ)
    rw [hutil, ite_eq_left h0] at hstrict
    rw [ite_eq_left h0]
    nlinarith only [hstrict, hcheap]
  · have hweak := htan.1
    rw [hutil, ite_eq_right h0, zero_add] at hweak
    rw [ite_eq_right h0, zero_add]
    have hbetter := mul_pos hnpos (sub_pos.mpr harmonicTangent_half_lt)
    nlinarith only [hweak, hcheap, hbetter]

theorem entropySharpElection_unique (n : ℕ) (hn : 2 ≤ n) :
    let E := entropySharpElection n hn
    let W : Finset (Fin (n + 1)) := {0}
    E.HarmonicWinner W ∧ ∀ Z, E.HarmonicWinner Z → Z = W := by
  let E := entropySharpElection n hn
  let W : Finset (Fin (n + 1)) := {0}
  have hstrict (Z : Finset (Fin (n + 1))) (hZ : Z ≠ W) :
      E.harmonicScore Z < E.harmonicScore W := entropySharpElection_strict_score n hn Z hZ
  refine ⟨fun Z => ?_, fun Z hZ => ?_⟩
  · by_cases heq : Z = W
    · subst Z
      exact ⟨le_rfl, fun _ => le_rfl⟩
    · exact ⟨(hstrict Z heq).le, fun hz => ((hstrict Z heq).ne hz).elim⟩
  · by_contra heq
    exact (not_lt_of_ge (hZ W).1) (hstrict Z heq)

/-- The floor loss can be absorbed by choosing the population large enough. -/
private theorem exists_sharp_population {α : ℝ} (hα : α < 1 + entropyConstant) :
    ∃ n : ℕ, 2 ≤ n ∧
      α * (1 + 1 / (n : ℝ)) ≤ 1 + (Nat.floor (entropyConstant * n) : ℝ) / n := by
  let δ := 1 + entropyConstant - α
  have hδ : 0 < δ := sub_pos.mpr hα
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 : ℝ) ((α + 1) / δ))
  have hcast : (2 : ℝ) < n := (le_max_left ..).trans_lt hn
  have hn' : 2 ≤ n := by exact_mod_cast hcast.le
  have hpos : (0 : ℝ) < n := by linarith
  let k := Nat.floor (entropyConstant * n)
  have hmul : α + 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hn)
  have hfloor : entropyConstant * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbound : α * ((n : ℝ) + 1) ≤ (n : ℝ) + k := by
    dsimp [δ] at hmul
    nlinarith only [hmul, hfloor]
  refine ⟨n, hn', ?_⟩
  calc
    α * (1 + 1 / (n : ℝ)) = (α * ((n : ℝ) + 1)) / n := by
      field_simp [hpos.ne']
    _ ≤ ((n : ℝ) + k) / n := div_le_div_of_nonneg_right hbound hpos.le
    _ = 1 + (k : ℝ) / n := by rw [add_div, div_self hpos.ne']

private theorem sharp_full_objection {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 ≤ α)
    (hkpos : 0 < Nat.floor (entropyConstant * n)) (hk : Nat.floor (entropyConstant * n) ≤ n)
    (hratio : α * (1 + 1 / (n : ℝ)) ≤ 1 + (Nat.floor (entropyConstant * n) : ℝ) / n) :
    let E := entropySharpElection n hn
    let W : Finset (Fin (n + 1)) := {0}
    E.affordableCommittee .hare univ univ ∧
      E.blocksCommittee W univ univ (fun i => E.favorite i W) α := by
  let E := entropySharpElection n hn
  let W : Finset (Fin (n + 1)) := {0}
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfull : E.costOf univ = 2 * n := by
    unfold Election.costOf
    rw [Fin.sum_univ_succ]
    have hcheap (j : Fin n) : E.cost j.succ = 1 := by
      simpa only [Fin.succ_ne_zero, ite_false] using sharp_cost hn j.succ
    have hcost : E.cost 0 = (n : ℝ) := by simpa using sharp_cost hn 0
    simp [hcheap, hcost]
    ring
  refine ⟨?_, ?_⟩
  · have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    refine ⟨hne, ?_⟩
    change E.rate .hare * E.costOf univ ≤ ((univ : Finset (Fin n)).card : ℝ)
    rw [hfull, sharp_hare_rate hn]
    simp
  · intro i _
    have hW : E.value i W = 1 := by
      simp [W, E, FairDivision.additiveValue, sharp_expensive_utility]
    have hfav : E.favorite i W ≤ 1 / (n : ℝ) := by
      apply E.favoriteIn_le_of_forall i (W := W) (X := univ) (one_div_pos.mpr hnpos).le
      intro d hd
      cases d using Fin.cases with
      | zero => exact ((mem_sdiff.mp hd).2 (mem_singleton_self _)).elim
      | succ d =>
        rw [sharp_cheap_utility hn]
        split
        · exact le_rfl
        · exact (one_div_pos.mpr hnpos).le
    have hT := sharp_row_value hn hk i
    change E.value i univ = _ at hT
    refine ⟨?_, ?_⟩
    · rw [hW, hT]
      exact lt_add_of_pos_right _ (div_pos (by exact_mod_cast hkpos) hnpos)
    · rw [hW, hT]
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfav) (zero_le_one.trans hα)).trans hratio

/-- In the sharpness family the grand coalition can afford the full candidate set and uses it
as an integral objection at every smaller admissible factor. -/
theorem entropySharpElection_grand_objection {α : ℝ} (h₁ : 1 ≤ α)
    (hα : α < 1 + entropyConstant) :
    ∃ (n : ℕ) (hn : 2 ≤ n),
      let E := entropySharpElection n hn
      let W : Finset (Fin (n + 1)) := {0}
      E.HarmonicWinner W ∧ E.affordableCommittee .hare univ univ ∧
        E.blocksCommittee W univ univ (fun i => E.favorite i W) α := by
  obtain ⟨n, hn, hratio⟩ := exists_sharp_population hα
  obtain ⟨hkpos, hk⟩ := sharp_k_range hn
  exact ⟨n, hn, (entropySharpElection_unique n hn).1,
    sharp_full_objection hn h₁ hkpos hk hratio⟩

theorem harmonicWinner_sharp {α : ℝ} (h₁ : 1 ≤ α) (hα : α < 1 + entropyConstant) :
    ∃ (n m : ℕ) (E : Election n m) (W : Finset (Fin m)),
      2 ≤ n ∧ (∀ i c, E.utility i c = 0 ∨ E.utility i c = 1 / (n : ℝ) ∨ E.utility i c = 1) ∧
      (∀ c, E.cost c = 1 ∨ E.cost c = (n : ℝ)) ∧ E.HarmonicWinner W ∧
      (∀ Z, E.HarmonicWinner Z → Z = W) ∧ ¬ E.additamentCore .hare α W := by
  obtain ⟨n, hn, hW, hD, hblocks⟩ := entropySharpElection_grand_objection h₁ hα
  let E := entropySharpElection n hn
  let W : Finset (Fin (n + 1)) := {0}
  refine ⟨n, n + 1, E, W, hn, ?_, ?_, hW, (entropySharpElection_unique n hn).2, fun h => ?_⟩
  · intro i c
    cases c using Fin.cases with
    | zero => exact Or.inr (Or.inr (sharp_expensive_utility hn i))
    | succ j =>
      rw [sharp_cheap_utility hn]
      split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  · intro c
    rw [sharp_cost hn]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact h.2 univ univ hD hblocks

end AdditamentPB
