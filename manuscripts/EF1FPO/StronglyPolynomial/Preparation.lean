import EF1FPO.Core.Preparation
import EF1FPO.Core.RationalBounds

/-! Arithmetic interface of the strongly polynomial preparation stage. -/

open scoped BigOperators

namespace EF1FPO.V5Preparation

abbrev Table (n m : ℕ) := Fin n → Fin m → ℕ

variable {n m : ℕ}

abbrev input (hn : 0 < n) (a b : Table n m) : Instance :=
  ⟨n, m, hn, fun i g => (a i g : ℚ) / (b i g : ℚ),
    fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

def rowDen (b : Table n m) (i : Fin n) : ℕ := ∏ g, b i g

def integerValue (a b : Table n m) (i : Fin n) (g : Fin m) : ℕ :=
  a i g * (rowDen b i / b i g)

abbrev integral (hn : 0 < n) (a b : Table n m) : Instance :=
  ⟨n, m, hn, fun i g => integerValue a b i g,
    fun _ _ => Nat.cast_nonneg _⟩

/-- Counts multiplications, not RAM instructions. Each loop starts with one. -/
def mulLoop (base : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => let s := mulLoop base k; (s.1 * base, s.2 + 1)

/-- A callback-free row product, with the multiplication count of the scan. -/
def rowLoop (b : Table n m) (i : Fin n) : List (Fin m) → ℕ × ℕ
  | [] => (1, 0)
  | g :: tail => let s := rowLoop b i tail; (b i g * s.1, s.2 + 1)

/-- One uniform exponent for the row factors and integral values. -/
def rowBits (m L : ℕ) : ℕ := L * (m + 1)

/-- One uniform exponent for the reciprocal perturbation denominator. -/
def deltaBits (n m L : ℕ) : ℕ :=
  4 + 2 * (n + m + 1) + rowBits m L * (n + 1) + 2 * (n * m)

/-- Bound for the numerator and denominator of the prepared table. -/
def preparedBits (n m L : ℕ) : ℕ := deltaBits n m L + rowBits m L + (n * m + 2)

variable {hn : 0 < n} {a b : Table n m}

theorem rowDen_pos (hb : ∀ i g, 0 < b i g) (i : Fin n) : 0 < rowDen b i :=
  Finset.prod_pos fun g _ => hb i g

theorem rowDen_div_cast (hb : ∀ i g, 0 < b i g) (i : Fin n) (g : Fin m) :
    ((rowDen b i / b i g : ℕ) : ℚ) = (rowDen b i : ℚ) / (b i g : ℚ) := by
  have hprod : (∏ j ∈ (Finset.univ : Finset (Fin m)).erase g, b i j) * b i g = rowDen b i :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  apply Nat.cast_div
  · rw [← hprod]
    exact Nat.dvd_mul_left _ _
  · exact_mod_cast (hb i g).ne'

theorem integral_eq (hb : ∀ i g, 0 < b i g) (i : Fin n) (g : Fin m) :
    (integral hn a b).v i g = (rowDen b i : ℚ) * (input hn a b).v i g := by
  change ((a i g * (rowDen b i / b i g) : ℕ) : ℚ) =
    (rowDen b i : ℚ) * ((a i g : ℚ) / (b i g : ℚ))
  rw [Nat.cast_mul, rowDen_div_cast hb, ← mul_div_assoc, ← mul_div_assoc, mul_comm (a i g : ℚ)]

theorem value_eq (hb : ∀ i g, 0 < b i g) (i : Fin n) (g : Fin m) :
    (integral hn a b).value i g = (rowDen b i : ℝ) * (input hn a b).value i g := by
  change ((integral hn a b).v i g : ℝ) = (rowDen b i : ℝ) * ((input hn a b).v i g : ℝ)
  rw [integral_eq hb i g, Rat.cast_mul, Rat.cast_natCast]

theorem utility_eq (hb : ∀ i g, 0 < b i g) (i : Fin n) (S : Finset (Fin m)) :
    (integral hn a b).utility i S = (rowDen b i : ℝ) * (input hn a b).utility i S := by
  simp only [FairDivision.additiveValue, value_eq (hn := hn) (a := a) hb, Finset.mul_sum]

theorem fractionalUtility_eq (hb : ∀ i g, 0 < b i g) (i : Fin n) (x : Fin n → Fin m → ℝ) :
    (integral hn a b).fractionalUtility x i =
      (rowDen b i : ℝ) * (input hn a b).fractionalUtility x i := by
  simp only [FairDivision.fractionalValue, value_eq (hn := hn) (a := a) hb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => mul_left_comm ..

theorem ef1_iff (hb : ∀ i g, 0 < b i g) (A : (input hn a b).Allocation) :
    (integral hn a b).IsEF1 A ↔ (input hn a b).IsEF1 A := by
  have hp (i : Fin n) : (0 : ℝ) < rowDen b i := by exact_mod_cast rowDen_pos hb i
  unfold Instance.IsEF1
  simp only [utility_eq (a := a) (hn := hn) hb, mul_le_mul_iff_of_pos_left (hp _)]

theorem fpo_iff (hb : ∀ i g, 0 < b i g) (A : (input hn a b).Allocation) :
    (integral hn a b).IsFPO A ↔ (input hn a b).IsFPO A := by
  have hp (i : Fin n) : (0 : ℝ) < rowDen b i := by exact_mod_cast rowDen_pos hb i
  unfold Instance.IsFPO
  simp only [utility_eq (a := a) (hn := hn) hb, fractionalUtility_eq (a := a) (hn := hn) hb,
    mul_le_mul_iff_of_pos_left (hp _), mul_lt_mul_iff_of_pos_left (hp _)] <;> rfl

theorem support_transfer (hb : ∀ i g, 0 < b i g) (A : (input hn a b).Allocation) (w : Fin n → ℝ)
    (hw : (integral hn a b).Positive w) (hs : (integral hn a b).IsSupported w A) :
    (input hn a b).Positive (fun i => (rowDen b i : ℝ) * w i) ∧
    (input hn a b).IsSupported (fun i => (rowDen b i : ℝ) * w i) A := by
  refine ⟨fun i => mul_pos (by exact_mod_cast rowDen_pos hb i) (hw i), ?_⟩
  intro g j
  have hi (i : Fin n) : (integral hn a b).bid w i g =
      (input hn a b).bid (fun i => (rowDen b i : ℝ) * w i) i g := by
    unfold Instance.bid
    rw [value_eq (hn := hn) (a := a) hb]
    ring
  rw [← hi j, ← hi (A g)]
  exact hs g j

variable (P : Preparation (integral hn a b) true)

theorem scaled_eq (i : Fin n) (g : Fin P.keptCount) :
    P.scaled i g = integerValue a b i (P.keptGood g) := by
  simp [Preparation.scaled, integral]

theorem preparedValue_eq (h : P.IsPreparation) (i : Fin n) (g : Fin P.keptCount) :
    P.v i (P.originalColumn g) = (integerValue a b i (P.keptGood g) : ℚ) *
      (((P.perturbationBound + 1 + 2 ^ P.entryIndex i g : ℕ) : ℚ) /
        ((P.perturbationBound + 1 : ℕ) : ℚ)) := by
  rw [h.2.2.1, scaled_eq, Preparation.perturbation_reciprocal]
  push_cast
  have hB : (P.perturbationBound : ℚ) + 1 ≠ 0 := by positivity
  congr 1
  field_simp

theorem recover (hb : ∀ i g, 0 < b i g) (h : P.IsPreparation) (A : P.prepared.Allocation)
    (hEF1 : P.prepared.IsEF1 A) (w : P.prepared.Weights) (hw : P.prepared.Positive w)
    (hs : P.prepared.IsSupported w A) :
    ∃ (B : (input hn a b).Allocation) (q : Fin n → ℚ),
      P.IsRecoveredAllocation A B ∧ (input hn a b).IsEF1 B ∧ (input hn a b).IsFPO B ∧
      (input hn a b).Positive (fun i => (q i : ℝ)) ∧
      (input hn a b).IsSupported (fun i => (q i : ℝ)) B := by
  obtain ⟨B, r, hB, hFair, hPos, hBid⟩ := P.recover_allocation h A hEF1 w hw hs
  obtain ⟨hp, hs'⟩ := support_transfer (a := a) (hn := hn) hb B (fun i => (r i : ℝ)) hPos hBid
  refine ⟨B, fun i => (rowDen b i : ℚ) * r i, hB, (ef1_iff hb B).mp hFair,
    (input hn a b).fpo_of_supported _ B hp hs', ?_, ?_⟩ <;> simpa only [Rat.cast_mul, Rat.cast_natCast]

theorem mulLoop_spec (base k : ℕ) : mulLoop base k = (base ^ k, k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mulLoop, ih, pow_succ]

theorem rowLoop_spec (b : Table n m) (i : Fin n) :
    rowLoop b i (List.ofFn fun g : Fin m => g) = (rowDen b i, m) := by
  have aux (l : List (Fin m)) : rowLoop b i l = ((l.map (b i)).prod, l.length) := by
    induction l with
    | nil => rfl
    | cons g tl ih => simp [rowLoop, ih]
  rw [aux, List.map_ofFn, List.prod_ofFn, List.length_ofFn]
  rfl

theorem keptCount_le (h : P.IsPreparation) : P.keptCount ≤ m := by
  simpa using Fintype.card_le_of_injective P.keptGood h.1.injective

theorem positiveEntries_le (h : P.IsPreparation) : P.positiveEntries.card ≤ n * m := by
  have hc : P.positiveEntries.card ≤ n * P.keptCount := by
    simpa [Preparation.positiveEntries] using (Finset.card_filter_le (s := (Finset.univ : Finset P.Cell))
      (p := fun e : P.Cell => 0 < (integral hn a b).v e.1 (P.keptGood e.2)))
  exact hc.trans (Nat.mul_le_mul_left n (keptCount_le P h))

theorem row_height (L : ℕ) (ha : ∀ i g, a i g ≤ 2 ^ L) (hd : ∀ i g, b i g ≤ 2 ^ L) :
    (∀ i, rowDen b i ≤ 2 ^ (L * m)) ∧
    (∀ i g, integerValue a b i g ≤ 2 ^ rowBits m L) := by
  have hD (i : Fin n) : rowDen b i ≤ 2 ^ (L * m) := by
    calc
      _ ≤ ∏ _ : Fin m, 2 ^ L := Finset.prod_le_prod' (fun g _ => hd i g)
      _ = _ := by simp [pow_mul]
  refine ⟨hD, fun i g => ?_⟩
  unfold integerValue rowBits
  rw [Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (L * m))]
  exact Nat.mul_le_mul (ha i g) ((Nat.div_le_self ..).trans (hD i))

private theorem pow_height {x H k : ℕ} (h : x ≤ 2 ^ H) : x ^ k ≤ 2 ^ (H * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left h k

private theorem mul_height {x y H K : ℕ} (hx : x ≤ 2 ^ H) (hy : y ≤ 2 ^ K) :
    x * y ≤ 2 ^ (H + K) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem pow2_mono {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ i ≤ 2 ^ j :=
  Nat.pow_le_pow_right (by decide) h

private theorem le_pow2 (i : ℕ) : i ≤ 2 ^ i := i.lt_two_pow_self.le

private theorem maxValue_height (L : ℕ) (ha : ∀ i g, a i g ≤ 2 ^ L)
    (hd : ∀ i g, b i g ≤ 2 ^ L) : P.maxValue ≤ 2 ^ rowBits m L := by
  apply max_le (Nat.one_le_pow _ _ (by decide))
  apply Finset.sup_le
  intro e _
  rw [scaled_eq]
  exact (row_height L ha hd).2 _ _

theorem delta_height (h : P.IsPreparation) (L : ℕ)
    (ha : ∀ i g, a i g ≤ 2 ^ L) (hd : ∀ i g, b i g ≤ 2 ^ L) :
    P.perturbationBound + 1 ≤ 2 ^ deltaBits n m L := by
  let K := n + m + 1
  let H := rowBits m L
  let M := n * m
  let T := 3 + 2 * K + H * (n + 1) + 2 * M
  let D := 2 ^ P.positiveEntries.card
  have hD : D ≤ 2 ^ M := pow2_mono (positiveEntries_le P h)
  have hV : P.maxValue ≤ 2 ^ H := maxValue_height P L ha hd
  have hkept := keptCount_le P h
  have hk : P.keptCount + 1 ≤ 2 ^ K := (le_pow2 _).trans (pow2_mono (by dsimp [K]; omega))
  have hn' : n ≤ 2 ^ K := (le_pow2 _).trans (pow2_mono (by dsimp [K]; omega))
  have h8 : 8 ≤ (2 : ℕ) ^ 3 := by decide
  have hA := mul_height (mul_height (mul_height h8 hk) hV) hD
  have hB := mul_height (mul_height (mul_height h8 hn') (pow_height (k := n) hV)) hD
  have hC := mul_height (mul_height h8 (pow_height (k := 2) hn')) (pow_height (k := 2) hD)
  have htH : H * n ≤ H * (n + 1) := Nat.mul_le_mul_left H (by omega)
  have htH' : H ≤ H * (n + 1) := by simpa using Nat.mul_le_mul_left H (show 1 ≤ n + 1 by omega)
  have hBnd : P.perturbationBound ≤ 2 ^ T := by
    change max (8 * (P.keptCount + 1) * P.maxValue * D)
      (max (8 * n * P.maxValue ^ n * D) (8 * n ^ 2 * D ^ 2)) ≤ 2 ^ T
    refine max_le (hA.trans (pow2_mono ?_)) (max_le (hB.trans (pow2_mono ?_))
      (hC.trans (pow2_mono ?_))) <;> dsimp only [T] <;> omega
  calc
    _ ≤ 2 ^ T + 2 ^ T := Nat.add_le_add hBnd (Nat.one_le_pow _ _ (by decide))
    _ = _ := by
      have he : deltaBits n m L = T + 1 := by simp only [deltaBits, T, K, H, M]; omega
      rw [he, pow_succ, Nat.mul_two]

private theorem bound_fraction {v : ℚ} {u d B : ℕ} (hd : 0 < d)
    (hv : v = (u : ℚ) / (d : ℚ)) (hu : u ≤ B) (hdB : d ≤ B) :
    v.num.natAbs ≤ B ∧ v.den ≤ B := by
  by_cases hz : u = 0
  · have hB : 1 ≤ B := hd.trans_le hdB
    simpa [hv, hz] using hB
  · have hp : 0 < u := Nat.pos_of_ne_zero hz
    have hx : RationalBounds.PositiveRatio B (v : ℝ) :=
      ⟨u, d, hp, hd, hu, hdB, by rw [hv, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]⟩
    obtain ⟨q, hq, _, hu', hd'⟩ := RationalBounds.to_rat B (v : ℝ) hx
    have heq : v = q := by exact_mod_cast hq
    exact heq ▸ ⟨hu', hd'⟩

theorem prepared_height (h : P.IsPreparation) (L : ℕ)
    (ha : ∀ i g, a i g ≤ 2 ^ L) (hd : ∀ i g, b i g ≤ 2 ^ L) (i : Fin n) (g : P.prepared.Good) :
    (P.v i g).num.natAbs ≤ 2 ^ preparedBits n m L ∧
    (P.v i g).den ≤ 2 ^ preparedBits n m L := by
  refine Fin.addCases ?_ ?_ g
  · intro k
    let d := P.perturbationBound + 1
    let H := rowBits m L
    let T := deltaBits n m L
    let M := n * m
    let e := P.entryIndex i k
    let U := integerValue a b i (P.keptGood k)
    have he' : e ≤ P.positiveEntries.card + 1 := by
      unfold e Preparation.entryIndex
      have := Finset.card_filter_le (s := P.positiveEntries)
        (p := fun c => c.1 < i ∨ (c.1 = i ∧ c.2 < k))
      omega
    have he : e ≤ M + 1 := Nat.add_le_add_right (positiveEntries_le P h) 1 |>.trans' he'
    have hdT : d ≤ 2 ^ T := delta_height P h L ha hd
    have hU : U ≤ 2 ^ H := (row_height L ha hd).2 _ _
    have hsum : d + 2 ^ e ≤ 2 ^ (T + M + 2) := by
      calc
        _ ≤ 2 ^ (T + M + 1) + 2 ^ (T + M + 1) := Nat.add_le_add
          (hdT.trans (pow2_mono (by omega))) (pow2_mono (by omega))
        _ = _ := by rw [← Nat.mul_two, ← pow_succ]
    have hv : P.v i (P.originalColumn k) = (↑(U * (d + 2 ^ e)) : ℚ) / (d : ℚ) := by
      rw [preparedValue_eq P h, Nat.cast_mul, mul_div_assoc]
    refine bound_fraction (show 0 < d from Nat.succ_pos _) hv ?_ ?_
    · exact (mul_height hU hsum).trans (pow2_mono (by unfold preparedBits; dsimp [H, T, M]; omega))
    · exact hdT.trans (pow2_mono (by unfold preparedBits; dsimp [T]; omega))
  · intro j
    change (P.v i (P.auxiliaryColumn j)).num.natAbs ≤ _ ∧
      (P.v i (P.auxiliaryColumn j)).den ≤ _
    have hB : 4 ≤ (2 : ℕ) ^ preparedBits n m L :=
      pow2_mono (show 2 ≤ preparedBits n m L by unfold preparedBits; omega)
    rw [h.2.2.2]
    split
    · exact bound_fraction (u := 1) (d := 4) (by decide) rfl (by omega) hB
    · exact bound_fraction (u := 0) (d := 1) (by decide) (by norm_num) (by omega) (by omega)

theorem keptGood_iff (hb : ∀ i g, 0 < b i g) (h : P.IsPreparation) (g : Fin m) :
    (∃ k, P.keptGood k = g) ↔ ∃ i, 0 < a i g := by
  rw [h.2.1 g]
  apply exists_congr
  intro i
  rw [integral_eq (hn := hn) (a := a) hb]
  have hden : (0 : ℚ) < b i g := by exact_mod_cast hb i g
  have hrow : (0 : ℚ) < rowDen b i := by exact_mod_cast rowDen_pos hb i
  change 0 < (rowDen b i : ℚ) * ((a i g : ℚ) / (b i g : ℚ)) ↔ _
  rw [mul_pos_iff_of_pos_left hrow, div_pos_iff_of_pos_right hden]
  exact_mod_cast (Iff.rfl : 0 < a i g ↔ 0 < a i g)

theorem exists_preparation (hn : 0 < n) (a b : Table n m) :
    ∃ P : Preparation (integral hn a b) true, P.IsPreparation :=
  Preparation.exists_preparation_with (integral hn a b) true

theorem power_counts (h : P.IsPreparation) :
    (mulLoop 2 P.positiveEntries.card).2 + (mulLoop P.maxValue n).2 ≤ n * m + n := by
  simpa only [mulLoop_spec] using Nat.add_le_add_right (positiveEntries_le P h) n

end EF1FPO.V5Preparation
