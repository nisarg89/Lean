import Analysis.RationalAffineBounds
import AdditamentCore.Proofs.Computation.Search

/-! Coefficients and scalar sizes in the executable rational search of Appendix D. -/

namespace AdditamentPB

open Finset
open OAI.Optimization.LinearProgramming
open EF1FPO.V5RamSize
open scoped BigOperators

variable {n m : ℕ}

/-- Exponents for the inverse of a reserve size plus a selected utility sum. -/
def clippingCoefficientHeight (m L : ℕ) : ℕ :=
  L + (L * (m + 1) + m) + 1

/-- A common denominator and magnitude envelope for one rational scalar. -/
def RationalEnvelope (D A : ℕ) (x : ℚ) : Prop :=
  x.den ∣ D ∧ |x| ≤ (2 : ℚ) ^ A

def RationalSearchState.amountEnvelope (S : RationalSearchState n m) (D A : ℕ) : Prop :=
  ∀ i c, RationalEnvelope D A (S.amount i c)

theorem RationalEnvelope.mono {D A D' A' : ℕ} {x : ℚ}
    (h : RationalEnvelope D A x) (hD : D ∣ D') (hA : A ≤ A') :
    RationalEnvelope D' A' x := by
  exact ⟨h.1.trans hD, h.2.trans (pow_le_pow_right₀ (by norm_num) hA)⟩

theorem RationalEnvelope.zero (D A : ℕ) : RationalEnvelope D A 0 := by
  simp [RationalEnvelope]

theorem RationalEnvelope.add {D A : ℕ} {x y : ℚ}
    (hx : RationalEnvelope D A x) (hy : RationalEnvelope D A y) :
    RationalEnvelope D (A + 1) (x + y) := by
  refine ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hx.1 hy.1), ?_⟩
  have hB := (abs_add_le x y).trans (add_le_add hx.2 hy.2)
  simpa only [pow_succ, mul_two] using hB

theorem RationalEnvelope.sub {D A : ℕ} {x y : ℚ}
    (hx : RationalEnvelope D A x) (hy : RationalEnvelope D A y) :
    RationalEnvelope D (A + 1) (x - y) := by
  have hn : (-y).den ∣ D := by simpa only [Rat.neg_den] using hy.1
  refine ⟨?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hx.1 hn)
  · rw [sub_eq_add_neg]
    have hB := (abs_add_le x (-y)).trans
      (add_le_add hx.2 (by simpa only [abs_neg] using hy.2))
    simpa only [pow_succ, mul_two] using hB

theorem RationalEnvelope.min {D A : ℕ} {x y : ℚ}
    (hx : RationalEnvelope D A x) (hy : RationalEnvelope D A y) :
    RationalEnvelope D A (min x y) := by
  have h := rational_min_max_envelope hx.1 hy.1 hx.2 hy.2
  exact ⟨h.1, h.2.1⟩

theorem RationalEnvelope.max {D A : ℕ} {x y : ℚ}
    (hx : RationalEnvelope D A x) (hy : RationalEnvelope D A y) :
    RationalEnvelope D A (max x y) := by
  have h := rational_min_max_envelope hx.1 hy.1 hx.2 hy.2
  exact h.2.2

theorem RationalEnvelope.sum {ι : Type*} (I : Finset ι) (x : ι → ℚ) {D A : ℕ}
    (hx : ∀ i ∈ I, RationalEnvelope D A (x i)) :
    RationalEnvelope D (A + I.card) (∑ i ∈ I, x i) := by
  refine ⟨?_, ?_⟩
  · have h := affine_denominator_dvd I x (fun _ => 1) 0 D 1
      (fun i hi => (hx i hi).1) (fun _ _ => by simp) (by simp)
    simpa using h
  · have h := (abs_sum_le_sum_abs x I).trans
      (sum_le_sum (fun i hi => (hx i hi).2))
    have hcard : (I.card : ℚ) ≤ (2 : ℚ) ^ I.card := by
      exact_mod_cast (Nat.lt_two_pow_self (n := I.card)).le
    calc
      _ ≤ (I.card : ℚ) * (2 : ℚ) ^ A := by simpa using h
      _ ≤ (2 : ℚ) ^ I.card * (2 : ℚ) ^ A :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [← pow_add, add_comm]

theorem absolute_bound_of_height {x : ℚ} {A : ℕ} (hx : Height A x) :
    |x| ≤ (2 : ℚ) ^ A := by
  have hcast : (x.num.natAbs : ℚ) = |(x.num : ℚ)| := by
    calc
      (x.num.natAbs : ℚ) = ((x.num.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
      _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]
  have hden : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have ht : |(x.num : ℚ)| ≤ (2 : ℚ) ^ A := by
    rw [← hcast]
    exact_mod_cast hx.1
  calc
    |x| = |(x.num : ℚ) / (x.den : ℚ)| := congrArg abs x.num_div_den.symm
    _ = |(x.num : ℚ)| / (x.den : ℚ) := by
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (x.den : ℚ))]
    _ ≤ |(x.num : ℚ)| / 1 :=
      div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
    _ ≤ _ := by simpa only [div_one] using ht

theorem RationalEnvelope.mul_fixed {D A C : ℕ} {x c : ℚ} (h : RationalEnvelope D A x)
    (hc : Height C c) :
    RationalEnvelope (c.den * D) (A + C) (c * x) := by
  refine ⟨(Rat.mul_den_dvd c x).trans (Nat.mul_dvd_mul (dvd_refl _) h.1), ?_⟩
  rw [abs_mul]
  calc
    |c| * |x| ≤ (2 : ℚ) ^ C * (2 : ℚ) ^ A :=
      mul_le_mul (absolute_bound_of_height hc) h.2 (abs_nonneg _) (by positivity)
    _ = _ := by rw [← pow_add, add_comm]

theorem RationalEnvelope.mul_fixed_unit {D A : ℕ} {x c : ℚ} (h : RationalEnvelope D A x)
    (hc : |c| ≤ 1) :
    RationalEnvelope (c.den * D) A (c * x) := by
  refine ⟨(Rat.mul_den_dvd c x).trans (Nat.mul_dvd_mul (dvd_refl _) h.1), ?_⟩
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul hc h.2 (abs_nonneg _) zero_le_one

theorem common_factor_of_finite {ι : Type*} [Fintype ι] (f : ι → ℕ) {L : ℕ}
    (hf : ∀ i, 0 < f i ∧ f i ≤ 2 ^ L) :
    ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ (Fintype.card ι * L) ∧ ∀ i, f i ∣ K := by
  classical
  let K := ∏ i, f i
  have hpos : 0 < K := prod_pos (fun i _ => (hf i).1)
  have hle : K ≤ ∏ _ : ι, 2 ^ L := prod_le_prod' (fun i _ => (hf i).2)
  refine ⟨K, hpos, ?_, fun i => dvd_prod_of_mem f (mem_univ i)⟩
  simpa only [prod_const, card_univ, ← pow_mul, mul_comm L] using hle

theorem RationalElection.input_height (E : RationalElection n m) {v : ℚ}
    (hv : v ∈ E.ramInput) : Height E.inputBits v := by
  apply height_of_ratBits
  have h := ratBits_le_totalBits hv
  unfold RationalElection.inputBits
  omega

theorem RationalElection.utility_height (E : RationalElection n m) (i : Fin n) (c : Fin m) :
    Height E.inputBits (E.utility i c) := by
  apply E.input_height
  unfold RationalElection.ramInput
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨c, by simp, rfl⟩⟩

theorem RationalElection.cost_height (E : RationalElection n m) (c : Fin m) :
    Height E.inputBits (E.cost c : ℚ) := by
  apply E.input_height
  unfold RationalElection.ramInput RationalElection.costList
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hc : E.cost c ∈ (List.finRange m).map E.cost :=
    List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
  have h' : (E.cost c : ℚ) ∈ (((List.finRange m).map E.cost).flatMap
      (fun a : ℕ => [(a : ℚ)])) :=
    List.mem_flatMap.mpr ⟨E.cost c, hc, List.mem_singleton_self _⟩
  exact List.mem_map_of_mem (f := fun z : ℚ => z) h'

theorem RationalElection.budget_height (E : RationalElection n m) :
    Height E.inputBits (E.budget : ℚ) := by
  apply E.input_height
  exact List.mem_cons_self ..

theorem RationalElection.counts_le_inputBits (E : RationalElection n m) :
    n + m ≤ E.inputBits := by
  have hlist (xs : List ℚ) : xs.length ≤ RAM.totalBits xs := by
    induction xs with
    | nil => simp [RAM.totalBits]
    | cons head tail ih =>
      unfold RAM.totalBits at ih ⊢
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hhead : 1 ≤ RAM.ratBits head := by
        unfold RAM.ratBits
        omega
      omega
  have hrows : ((List.finRange n).flatMap fun i => (List.finRange m).map (E.utility i)).length =
      n * m := by
    simp [List.length_flatMap, Function.comp_def, List.map_const', List.sum_replicate]
  have hcost : (((List.finRange m).map E.cost).flatMap (fun a : ℕ => [(a : ℚ)])).length = m := by
    simp [List.length_flatMap, Function.comp_def, List.map_const', List.sum_replicate]
  have hlen : E.ramInput.length = 1 + m + n * m := by
    unfold RationalElection.ramInput RationalElection.costList
    simp only [List.length_cons, List.length_append, List.length_map, hrows]
    change (((List.finRange m).map E.cost).flatMap (fun a : ℕ => [(a : ℚ)])).length + 1 + n * m =
      1 + m + n * m
    rw [hcost]
    omega
  have hnm : n ≤ n * m := by
    simpa only [mul_one] using Nat.mul_le_mul_left n (Nat.one_le_of_lt E.candidates_pos)
  have hi := hlist E.ramInput
  unfold RationalElection.inputBits
  omega

theorem RationalElection.phantom_height (E : RationalElection n m) :
    Height (E.inputBits + 1) E.phantom := by
  let L := E.inputBits
  have hU (i : Fin n) (c : Fin m) : Height L (E.utility i c) := by
    apply E.input_height
    unfold RationalElection.ramInput
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, List.mem_map_of_mem (f := E.utility i) (List.mem_finRange c)⟩))
  have hRow (i : Fin n) (cs : List (Fin m)) (a : ℚ) (ha : Height L a) :
      Height L (cs.foldl (fun s c => if 0 < E.utility i c then min s (E.utility i c) else s) a) := by
    induction cs generalizing a with
    | nil => exact ha
    | cons c cs ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · rcases le_total a (E.utility i c) with h | h
        · rwa [min_eq_left h]
        · rw [min_eq_right h]
          exact hU i c
      · exact ha
  have hRows (is : List (Fin n)) (a : ℚ) (ha : Height L a) :
      Height L (is.foldl (fun t i => (List.finRange m).foldl (fun s c =>
        if 0 < E.utility i c then min s (E.utility i c) else s) t) a) := by
    induction is generalizing a with
    | nil => exact ha
    | cons i is ih =>
      rw [List.foldl_cons]
      exact ih _ (hRow i _ a ha)
  have hone : Height L (1 : ℚ) := by
    simp [Height, Nat.one_le_pow]
  have htwo : Height 1 (2 : ℚ) := by norm_num [Height]
  exact (hRows _ 1 hone).div htwo

theorem RationalElection.reserveSize_height (E : RationalElection n m) (W : Finset (Fin m))
    (i : Fin n) : Height (E.inputBits + 1) (E.reserveSize W i) := by
  let L := E.inputBits + 1
  have hFold (cs : List (Fin m)) (a : ℚ) (ha : Height L a) :
      Height L (cs.foldl (fun s c => if c ∈ W then s else max s (E.utility i c)) a) := by
    induction cs generalizing a with
    | nil => exact ha
    | cons c cs ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · exact ha
      · rcases le_total a (E.utility i c) with hh | hh
        · rw [max_eq_right hh]
          exact (E.utility_height i c).mono (Nat.le_succ _)
        · rwa [max_eq_left hh]
  exact hFold _ _ E.phantom_height

theorem gridTime_height {j J : ℕ} (hj : j ≤ J) :
    Height (2 * (J + 1)) ((j : ℚ) / J) := by
  have hNat (a : ℕ) (ha : a ≤ J) : Height (J + 1) (a : ℚ) := by
    simp only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨ha.trans ((Nat.lt_two_pow_self (n := J)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ J))), Nat.one_le_pow _ _ (by decide)⟩
  simpa only [two_mul] using (hNat j hj).div (hNat J le_rfl)

theorem rationalMovingReserve_height (E : RationalElection n m) (W : Finset (Fin m))
    (i : Fin n) (d : Fin m) {time : ℚ} {T : ℕ} (hh : Height T time) :
    Height ((E.inputBits + 1) + (T + E.inputBits) + 1 + E.inputBits + 1)
      (max 0 (E.reserveSize (insert d W) i - time * E.utility i d) + E.utility i d) := by
  let Δ := E.reserveSize (insert d W) i - time * E.utility i d
  have hΔ : Height ((E.inputBits + 1) + (T + E.inputBits) + 1) Δ :=
    (E.reserveSize_height _ _).sub (hh.mul (E.utility_height i d))
  have hMax : Height ((E.inputBits + 1) + (T + E.inputBits) + 1) (max 0 Δ) := by
    rcases le_total 0 Δ with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h]
      simp [Height, Nat.one_le_pow]
  exact hMax.add (E.utility_height i d)

/-- The executed clipping branch is determined by its saturated candidates. -/
theorem rationalClipScanRate_affine (W : Finset (Fin m)) (u p : Fin m → ℚ) (t : ℚ) :
    ∃ A ⊆ W, rationalClipScanRate W u p t =
      (t + ∑ c ∈ W \ A, u c)⁻¹ +
        ∑ c ∈ A, (-(t + ∑ c ∈ W \ A, u c)⁻¹) * p c := by
  let A := W.filter fun c =>
    0 < u c ∧ rationalClipMass W u p t (p c / u c) ≤ 1
  refine ⟨A, filter_subset _ _, ?_⟩
  let divisor := t + ∑ c ∈ W \ A, u c
  change (1 - ∑ c ∈ A, p c) / divisor =
    divisor⁻¹ + ∑ c ∈ A, (-(divisor⁻¹)) * p c
  simpa only [one_div] using fixed_divisor_affine_form A p 1 divisor

theorem rationalClipScanRate_envelope (W : Finset (Fin m)) (u p : Fin m → ℚ)
    (t : ℚ) {L D A : ℕ} (ht : Height L t)
    (hu : ∀ c ∈ W, 0 ≤ u c ∧ Height L (u c))
    (hp : ∀ c ∈ W, RationalEnvelope D A (p c)) :
    ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ clippingCoefficientHeight m L ∧
      RationalEnvelope (K * D) (A + clippingCoefficientHeight m L + m + 1)
        (rationalClipScanRate W u p t) := by
  obtain ⟨S, hS, hform⟩ := rationalClipScanRate_affine W u p t
  let C := clippingCoefficientHeight m L
  let coeff := (t + ∑ c ∈ W \ S, u c)⁻¹
  have hcount : (W \ S).card ≤ m := by
    simpa using Finset.card_le_univ (W \ S)
  have hsmall :
      L * ((W \ S).card + 1) + (W \ S).card ≤ L * (m + 1) + m :=
    add_le_add (Nat.mul_le_mul_left L (Nat.add_le_add_right hcount 1)) hcount
  have hc : Height C coeff :=
    (inverse_utility_sum_height (W \ S) u t ht (fun c hc => hu c (mem_sdiff.mp hc).1)).mono
      (Nat.add_le_add_right (Nat.add_le_add_left hsmall L) 1)
  refine ⟨coeff.den, coeff.den_pos, hc.2, ?_⟩
  rw [hform]
  change RationalEnvelope (coeff.den * D) (A + C + m + 1) (coeff + ∑ c ∈ S, (-coeff) * p c)
  constructor
  · apply affine_denominator_dvd S p (fun _ => -coeff) coeff D coeff.den
    · exact fun i hi => (hp _ (hS hi)).1
    · exact fun _ _ => by simp
    · exact dvd_refl _
  · have hCoeff := absolute_bound_of_height hc
    have h := affine_abs_bound S p (fun _ => -coeff) coeff ((2 : ℚ) ^ C) ((2 : ℚ) ^ A)
      (by positivity) (one_le_pow₀ (by norm_num)) (fun i hi => (hp i (hS hi)).2)
      (fun _ _ => by simpa only [abs_neg] using hCoeff) hCoeff
    have hsize : S.card ≤ m := by simpa using Finset.card_le_univ S
    have hCard : (S.card + 1 : ℚ) ≤ (2 : ℚ) ^ (m + 1) := by
      exact_mod_cast (Nat.add_le_add_right hsize 1).trans (Nat.lt_two_pow_self (n := m + 1)).le
    calc
      _ ≤ (S.card + 1 : ℚ) * (2 : ℚ) ^ C * (2 : ℚ) ^ A := h
      _ ≤ (2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ C * (2 : ℚ) ^ A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (by positivity)) (by positivity)
      _ = _ := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega

/-- Widths of the ratio, products, clips, and every prefix mass evaluated in
the inner scan at a candidate breakpoint. -/
theorem rationalClipBreakpoint_envelope (u p : Fin m → ℚ) (t : ℚ) (c : Fin m)
    {D A U L : ℕ} (ht : Height L t) (hc : Height L (u c))
    (hu : ∀ e, (u e).den ∣ U ∧ |u e| ≤ 1) (hp : ∀ e, RationalEnvelope D A (p e)) :
    let v := p c / u c
    let F := t.den * U * ((u c)⁻¹).den * D
    let B := A + L + L + m + 1
    RationalEnvelope F B v ∧
    (∀ e, RationalEnvelope F B (u e * v) ∧ RationalEnvelope F B (min (p e) (u e * v))) ∧
    (∀ W : Finset (Fin m), RationalEnvelope F B (rationalClipMass W u p t v)) := by
  let v := p c / u c
  let F := t.den * U * ((u c)⁻¹).den * D
  let B := A + L + L + m + 1
  have hInv : RationalEnvelope (((u c)⁻¹).den * D) (A + L) v := by
    unfold v
    rw [div_eq_mul_inv, mul_comm (p c)]
    exact (hp c).mul_fixed hc.inv
  have hInvD : ((u c)⁻¹).den * D ∣ F := ⟨t.den * U, by dsimp [F]; ac_rfl⟩
  have hD : D ∣ F := ⟨t.den * U * ((u c)⁻¹).den, by dsimp [F]; ac_rfl⟩
  have hProd (e : Fin m) : RationalEnvelope F (A + L) (u e * v) := by
    have hDen : (u e).den * (((u c)⁻¹).den * D) ∣ F := by
      have hd := Nat.mul_dvd_mul (hu e).1 (dvd_refl (((u c)⁻¹).den * D))
      exact hd.trans ⟨t.den, by dsimp [F]; ac_rfl⟩
    exact (hInv.mul_fixed_unit (hu e).2).mono hDen le_rfl
  have hMin (e : Fin m) : RationalEnvelope F (A + L) (min (p e) (u e * v)) :=
    ((hp e).mono hD (by omega)).min (hProd e)
  have hB : A + L ≤ B := by dsimp [B]; omega
  refine ⟨hInv.mono hInvD hB, fun e => ⟨
    (hProd e).mono (dvd_refl _) hB, (hMin e).mono (dvd_refl _) hB⟩, ?_⟩
  intro W
  have hCard : W.card ≤ m := by simpa using card_le_univ W
  have hP : RationalEnvelope F (A + L + L + m) (t * v) := by
    have hd : t.den * (((u c)⁻¹).den * D) ∣ F := ⟨U, by dsimp [F]; ac_rfl⟩
    exact (hInv.mul_fixed ht).mono hd (by omega)
  have hSum : RationalEnvelope F (A + L + L + m)
      (∑ e ∈ W, min (p e) (u e * v)) :=
    (RationalEnvelope.sum W (fun e => min (p e) (u e * v)) (fun e _ => hMin e)).mono
      (dvd_refl _) (by omega)
  exact hP.add hSum

theorem rationalMovingOffer_envelope (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (i : Fin n) {time : ℚ} {T D A : ℕ}
    (hTime : Height T time) (hS : S.amountEnvelope D A) :
    let L := (E.inputBits + 1) + (T + E.inputBits) + 1 + E.inputBits + 1
    ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ (clippingCoefficientHeight m L + E.inputBits) ∧
      RationalEnvelope (K * D) (A + clippingCoefficientHeight m L + m + 1)
        (rationalMovingOffer E d time S i c) := by
  classical
  let L := (E.inputBits + 1) + (T + E.inputBits) + 1 + E.inputBits + 1
  let t := max 0 (E.reserveSize (insert d S.selected) i - time * E.utility i d) + E.utility i d
  have ht : Height L t := rationalMovingReserve_height E S.selected i d hTime
  have hE : E.inputBits ≤ L := by dsimp [L]; omega
  obtain ⟨K, hK, hKB, hRate⟩ := rationalClipScanRate_envelope S.selected (E.utility i)
    (S.amount i) t ht (fun x _ => ⟨E.utility_nonneg i x, (E.utility_height i x).mono hE⟩)
    (fun x _ => hS i x)
  have hu : |E.utility i c| ≤ 1 := by
    rw [abs_of_nonneg (E.utility_nonneg i c)]
    exact E.utility_le_one i c
  let F := (E.utility i c).den * K
  refine ⟨F, Nat.mul_pos (Rat.den_pos _) hK, ?_, ?_⟩
  · change (E.utility i c).den * K ≤ 2 ^ (clippingCoefficientHeight m L + E.inputBits)
    rw [Nat.add_comm (clippingCoefficientHeight m L), pow_add]
    exact Nat.mul_le_mul (E.utility_height i c).2 hKB
  · change RationalEnvelope (((E.utility i c).den * K) * D)
      (A + clippingCoefficientHeight m L + m + 1)
      (E.utility i c * rationalClipScanRate S.selected (E.utility i) (S.amount i) t)
    rw [Nat.mul_assoc]
    exact hRate.mul_fixed_unit hu

theorem rationalClip_amount_envelope (E : RationalElection n m) (S : RationalSearchState n m)
    {D A : ℕ} (hS : S.amountEnvelope D A) :
    let L := E.inputBits + 1
    let C := clippingCoefficientHeight m L
    ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ (n * m * (C + L)) ∧
      (rationalClip E S).amountEnvelope (K * D) (A + C + m + 1) := by
  classical
  let L := E.inputBits + 1
  let C := clippingCoefficientHeight m L
  have hDual (i : Fin n) : ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ C ∧
      RationalEnvelope (K * D) (A + C + m + 1)
        (rationalClipScanRate S.selected (E.utility i) (S.amount i) (E.reserveSize S.selected i)) :=
    rationalClipScanRate_envelope S.selected (E.utility i) (S.amount i)
      (E.reserveSize S.selected i) (E.reserveSize_height _ _)
      (fun c _ => ⟨E.utility_nonneg i c, (E.utility_height i c).mono (Nat.le_succ _)⟩)
      (fun c _ => hS i c)
  choose K hK hBound hRate using hDual
  let factor := fun x : Fin n × Fin m => (E.utility x.1 x.2).den * K x.1
  have hFactor (x : Fin n × Fin m) : 0 < factor x ∧ factor x ≤ 2 ^ (C + L) := by
    refine ⟨Nat.mul_pos (Rat.den_pos _) (hK x.1), ?_⟩
    change (E.utility x.1 x.2).den * K x.1 ≤ 2 ^ (C + L)
    rw [Nat.add_comm C, pow_add]
    exact Nat.mul_le_mul ((E.utility_height x.1 x.2).mono (Nat.le_succ _)).2 (hBound x.1)
  obtain ⟨F, hF, hFBound, hDvd⟩ := common_factor_of_finite factor hFactor
  refine ⟨F, hF, by simpa only [Fintype.card_prod, Fintype.card_fin] using hFBound, ?_⟩
  intro i c
  unfold rationalClip
  dsimp only
  split
  · have hSD : RationalEnvelope (F * D) (A + C + m + 1) (S.amount i c) :=
      (hS i c).mono ⟨F, Nat.mul_comm _ _⟩ (by omega)
    have hu : |E.utility i c| ≤ 1 := by
      rw [abs_of_nonneg (E.utility_nonneg i c)]
      exact E.utility_le_one i c
    have hProd := (hRate i).mul_fixed_unit hu
    have hDF : (E.utility i c).den * (K i * D) ∣ F * D := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_dvd_mul (hDvd (i, c)) (dvd_refl _)
    exact hSD.min (hProd.mono hDF le_rfl)
  · exact RationalEnvelope.zero _ _

theorem rationalOrdinaryOffer_envelope (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (c : Fin m) {D A : ℕ} (hS : S.amountEnvelope D A) :
    ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ (2 * E.inputBits + 1) ∧
      RationalEnvelope (K * D) (A + 2 * E.inputBits + m + 2)
        (rationalOffer E S i c) := by
  let L := E.inputBits
  let coeff := E.utility i c / E.reserveSize S.selected i
  have hCoeff : Height (2 * L + 1) coeff := by
    simpa only [two_mul, Nat.add_assoc] using (E.utility_height i c).div (E.reserveSize_height _ _)
  have hCard : S.selected.card ≤ m := by simpa using card_le_univ S.selected
  have hPaid : RationalEnvelope D (A + m) (∑ d ∈ S.selected, S.amount i d) :=
    (RationalEnvelope.sum S.selected (S.amount i) (fun d _ => hS i d)).mono
      (dvd_refl _) (by omega)
  have hOne : RationalEnvelope D (A + m) 1 := by
    exact ⟨by simp, by simpa only [abs_one] using
      (one_le_pow₀ (show (1 : ℚ) ≤ 2 by norm_num) (n := A + m))⟩
  have hUnspent : RationalEnvelope D (A + m + 1) (rationalUnspent S i) :=
    hOne.sub hPaid
  have hEnvelope := hUnspent.mul_fixed hCoeff
  have hOffer : rationalOffer E S i c = coeff * rationalUnspent S i := by
    unfold rationalOffer coeff
    rw [div_mul_eq_mul_div]
  refine ⟨coeff.den, coeff.den_pos, hCoeff.2, ?_⟩
  rw [hOffer]
  exact hEnvelope.mono (dvd_refl _) (by dsimp [L]; omega)

/-- Scalar values used by one sequential transfer, including the source prefixes. -/
theorem rationalVoterTransfer_intermediate_envelope (E : RationalElection n m) (q : ℚ)
    (d : Fin m) (target : ℚ) (S : RationalSearchState n m) (i : Fin n)
    {D A U P : ℕ} (hS : S.amountEnvelope D A) (hTarget : RationalEnvelope D A target)
    (hUtility : ∀ j c, (E.utility j c).den ∣ U) (hPrice : Height P (q * E.cost d)) :
    let price := q * E.cost d
    let D' := price.den * U * D
    let B := A + P + n + m + 4
    let row := S.amount i
    let paid := ∑ j, S.amount j d
    let deficit := price - paid
    let increase := E.utility i d * target - row d
    let raise := min (max 0 deficit) (max 0 increase)
    let unspent := rationalUnspent S i
    let left := max 0 (raise - unspent)
    let source := fun c => if c ∈ S.selected.erase d then
      max 0 (row c - E.utility i c * target) else 0
    let used := fun c => ∑ e ∈ Finset.univ.filter (fun e : Fin m => e < c), source e
    let take := fun c => min (source c) (max 0 (left - used c))
    (∀ x ∈ [price, paid, deficit, max 0 deficit, increase, max 0 increase, raise,
        unspent, raise - unspent, left, paid + raise, row d + raise], RationalEnvelope D' B x) ∧
      ∀ c x, x ∈ [E.utility i c * target, row c - E.utility i c * target, source c,
        used c, left - used c, max 0 (left - used c), take c, row c - take c] →
        RationalEnvelope D' B x := by
  classical
  let price : ℚ := q * E.cost d
  let D' : ℕ := price.den * U * D
  let B := A + P
  let row := S.amount i
  let paid := ∑ j, S.amount j d
  let raise := min (max 0 (price - paid)) (max 0 (E.utility i d * target - row d))
  let left := max 0 (raise - rationalUnspent S i)
  let source := fun c => if c ∈ S.selected.erase d then
    max 0 (row c - E.utility i c * target) else 0
  let take := fun c => min (source c)
    (max 0 (left - ∑ e ∈ Finset.univ.filter (fun e : Fin m => e < c), source e))
  have hD : D ∣ D' := ⟨price.den * U, by dsimp [D']; ac_rfl⟩
  have hpriceD : price.den ∣ D' := ⟨U * D, by dsimp [D']; ac_rfl⟩
  have hStored (j : Fin n) (c : Fin m) : RationalEnvelope D' B (S.amount j c) :=
    (hS j c).mono hD (by dsimp [B]; omega)
  have hPrice' : RationalEnvelope D' B price :=
    (show RationalEnvelope D' P price from ⟨hpriceD, absolute_bound_of_height hPrice⟩).mono
      (dvd_refl _) (by dsimp [B]; omega)
  have hTarget' (c : Fin m) : RationalEnvelope D' B (E.utility i c * target) := by
    have hu : |E.utility i c| ≤ 1 := by
      rw [abs_of_nonneg (E.utility_nonneg i c)]
      exact E.utility_le_one i c
    have hkey : (E.utility i c).den * D ∣ D' := by
      have hm : (E.utility i c).den * D ∣ U * D :=
        Nat.mul_dvd_mul (hUtility i c) (dvd_refl _)
      exact hm.trans ⟨price.den, by dsimp [D']; ac_rfl⟩
    exact (hTarget.mul_fixed_unit hu).mono hkey (by dsimp [B]; omega)
  have hPaid : RationalEnvelope D' (B + n) paid := by
    simpa only [card_univ, Fintype.card_fin] using
      RationalEnvelope.sum univ (fun j => S.amount j d) (fun j _ => hStored j d)
  have hRaise₁ : RationalEnvelope D' (B + n + 1) (price - paid) :=
    (hPrice'.mono (dvd_refl _) (by omega)).sub hPaid
  have hRaise₂ : RationalEnvelope D' (B + n + 1) (E.utility i d * target - row d) :=
    (((hTarget' d).sub (hStored i d)).mono (dvd_refl _) (by omega))
  have hRaise : RationalEnvelope D' (B + n + 1) raise :=
    ((RationalEnvelope.zero _ _).max hRaise₁).min ((RationalEnvelope.zero _ _).max hRaise₂)
  have hsumCard : S.selected.card ≤ m := by simpa using Finset.card_le_univ S.selected
  have hUnspent : RationalEnvelope D' (B + m + 1) (rationalUnspent S i) := by
    have hOne : RationalEnvelope D' (B + m) 1 := by
      exact ⟨by simp, by simpa only [abs_one] using
        (one_le_pow₀ (show (1 : ℚ) ≤ 2 by norm_num) (n := B + m))⟩
    exact hOne.sub ((RationalEnvelope.sum S.selected row (fun c _ => hStored i c)).mono
      (dvd_refl _) (by omega))
  have hLeft : RationalEnvelope D' (B + n + m + 2) left := by
    have hh :=
      (hRaise.mono (dvd_refl _) (show B + n + 1 ≤ B + n + m + 1 by omega)).sub
        (hUnspent.mono (dvd_refl _) (show B + m + 1 ≤ B + n + m + 1 by omega))
    exact (RationalEnvelope.zero _ _).max hh
  have hSource (c : Fin m) : RationalEnvelope D' (B + 1) (source c) := by
    unfold source
    split
    · exact (RationalEnvelope.zero _ _).max ((hStored i c).sub (hTarget' c))
    · exact RationalEnvelope.zero _ _
  let used := fun c => ∑ e ∈ Finset.univ.filter (fun e : Fin m => e < c), source e
  have hUsed (c : Fin m) : RationalEnvelope D' (B + n + m + 2) (used c) := by
    let earlier := (univ : Finset (Fin m)).filter (fun e => e < c)
    have hc : earlier.card ≤ m := by simpa using Finset.card_le_univ earlier
    exact (RationalEnvelope.sum earlier source (fun e _ => hSource e)).mono
      (dvd_refl _) (by omega)
  have remainingNeed : RationalEnvelope D' (B + n + m + 2)
      (raise - rationalUnspent S i) :=
    (hRaise.mono (dvd_refl _) (show B + n + 1 ≤ B + n + m + 1 by omega)).sub
      (hUnspent.mono (dvd_refl _) (show B + m + 1 ≤ B + n + m + 1 by omega))
  have hTake (c : Fin m) : RationalEnvelope D' (B + n + m + 3) (take c) := by
    exact ((hSource c).mono (dvd_refl _) (by omega)).min
      ((RationalEnvelope.zero _ _).max (hLeft.sub (hUsed c)))
  have hUpdated (c : Fin m) : RationalEnvelope D' (B + n + m + 4) (row c - take c) :=
    ((hStored i c).mono (dvd_refl _) (show B ≤ B + n + m + 3 by omega)).sub (hTake c)
  have hNewColumn : RationalEnvelope D' (B + n + 2) (paid + raise) :=
    (hPaid.mono (dvd_refl _) (Nat.le_succ _)).add hRaise
  have hNewTarget : RationalEnvelope D' (B + n + 2) (row d + raise) :=
    ((hStored i d).mono (dvd_refl _) (by omega)).add hRaise
  have up {a : ℕ} {x : ℚ} (hx : RationalEnvelope D' a x) (ha : a ≤ B + n + m + 4) :
      RationalEnvelope D' (B + n + m + 4) x :=
    hx.mono (dvd_refl _) ha
  dsimp only
  constructor
  · simp only [List.forall_mem_cons]
    exact ⟨up hPrice' (by omega), up hPaid (by omega), up hRaise₁ (by omega),
      up ((RationalEnvelope.zero _ _).max hRaise₁) (by omega), up hRaise₂ (by omega),
      up ((RationalEnvelope.zero _ _).max hRaise₂) (by omega), up hRaise (by omega),
      up hUnspent (by omega), up remainingNeed (by omega), up hLeft (by omega),
      up hNewColumn (by omega), up hNewTarget (by omega), List.forall_mem_nil _⟩
  · intro c
    simp only [List.forall_mem_cons]
    have hNeed := hLeft.sub (hUsed c)
    exact ⟨up (hTarget' c) (by omega), up ((hStored i c).sub (hTarget' c)) (by omega),
      up (hSource c) (by omega), up (hUsed c) (by omega), up hNeed (by omega),
      up ((RationalEnvelope.zero _ _).max hNeed) (by omega), up (hTake c) (by omega),
      hUpdated c, List.forall_mem_nil _⟩

/-- One executed transfer multiplies the common denominator only by the
utility and column-cap denominators. The target rate is part of the current envelope. -/
theorem rationalVoterTransfer_envelope (E : RationalElection n m) (q : ℚ)
    (d : Fin m) (target : ℚ) (S : RationalSearchState n m) (i : Fin n)
    {D A U P : ℕ} (hS : S.amountEnvelope D A) (hTarget : RationalEnvelope D A target)
    (hUtility : ∀ j c, (E.utility j c).den ∣ U) (hPrice : Height P (q * E.cost d)) :
    (rationalVoterTransfer E q d target S i).amountEnvelope
      ((q * E.cost d).den * U * D) (A + P + n + m + 4) := by
  classical
  let price : ℚ := q * E.cost d
  let D' : ℕ := price.den * U * D
  let B := A + P
  let row := S.amount i
  let paid := ∑ j, S.amount j d
  let raise := min (max 0 (price - paid)) (max 0 (E.utility i d * target - row d))
  let left := max 0 (raise - rationalUnspent S i)
  let source := fun c => if c ∈ S.selected.erase d then
    max 0 (row c - E.utility i c * target) else 0
  let take := fun c => min (source c)
    (max 0 (left - ∑ e ∈ Finset.univ.filter (fun e : Fin m => e < c), source e))
  have hArithmetic := rationalVoterTransfer_intermediate_envelope E q d target S i
    hS hTarget hUtility hPrice
  have hStored (j : Fin n) (c : Fin m) : RationalEnvelope D' (B + n + m + 4) (S.amount j c) :=
    (hS j c).mono ⟨price.den * U, by dsimp [D']; ac_rfl⟩ (by dsimp [B]; omega)
  have hUpdated (c : Fin m) : RationalEnvelope D' (B + n + m + 4)
      (if c = d then row d + raise else row c - take c) := by
    split
    · exact hArithmetic.1 (row d + raise) (by simp [row, raise, price, paid])
    · exact hArithmetic.2 c (row c - take c) (by simp [row, take, source, left, raise, price, paid])
  intro j c
  change RationalEnvelope D' (B + n + m + 4) ((rationalVoterTransfer E q d target S i).amount j c)
  by_cases he : 0 < E.utility i d
  · rw [rationalVoterTransfer, if_pos he]
    change RationalEnvelope D' (B + n + m + 4)
      (Function.update S.amount i (fun c => if c = d then row d + raise else row c - take c) j c)
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hUpdated c
    · rw [Function.update_of_ne hj]
      exact hStored j c
  · rw [rationalVoterTransfer, if_neg he]
    exact hStored j c

theorem RationalElection.threshold_height (E : RationalElection n m) {b' : ℕ}
    (hb' : b' ≤ E.costList.sum) : Height (E.inputBits + m) (b' : ℚ) := by
  let L := E.inputBits
  have hcost (c : Fin m) : E.cost c ≤ 2 ^ L := by
    simpa only [Rat.num_natCast, Int.natAbs_natCast] using (E.cost_height c).1
  have hsum (cs : List (Fin m)) : (cs.map E.cost).sum ≤ cs.length * 2 ^ L := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      simpa only [Nat.add_comm (E.cost c)] using Nat.add_le_add ih (hcost c)
  have hlist : E.costList.sum ≤ m * 2 ^ L := by
    simpa only [RationalElection.costList, List.length_finRange] using hsum (List.finRange m)
  have hp : m * 2 ^ L ≤ 2 ^ (L + m) := by
    calc
      _ ≤ 2 ^ m * 2 ^ L := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)).le
      _ = _ := by rw [← pow_add, Nat.add_comm m]
  simp only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  exact ⟨hb'.trans (hlist.trans hp), Nat.one_le_pow _ _ (by decide)⟩

/-- Geometry for the shifted rate actually used by the rational search. -/
theorem RationalElection.shiftedRate_height (E : RationalElection n m) {b' : ℕ}
    (hb' : b' ≤ E.costList.sum) :
    Height (4 * E.inputBits + 2 * m + 1)
      ((n : ℚ) / b' + 1 / ((E.budget : ℚ) * b')) := by
  let L := E.inputBits
  have hn : Height L (n : ℚ) := by
    have hc := E.counts_le_inputBits
    simp only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨(Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)), Nat.one_le_pow _ _ (by decide)⟩
  have hThreshold := E.threshold_height hb'
  have hOne : Height 0 (1 : ℚ) := by norm_num [Height]
  have hw := (hn.div hThreshold).add (hOne.div (E.budget_height.mul hThreshold))
  exact hw.mono (by dsimp [L]; omega)

theorem RationalElection.margin_height (E : RationalElection n m) :
    Height (2 * E.inputBits) (1 / ((E.budget : ℚ) * m)) := by
  have hm : Height E.inputBits (m : ℚ) := by
    have hc := E.counts_le_inputBits
    simp only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨(Nat.lt_two_pow_self (n := m)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)), Nat.one_le_pow _ _ (by decide)⟩
  have hOne : Height 0 (1 : ℚ) := by norm_num [Height]
  simpa only [Nat.zero_add, two_mul] using hOne.div (E.budget_height.mul hm)

theorem RationalElection.unitCosts_costList_sum (E : RationalElection n m)
    (h : E.unitCosts) : E.costList.sum = m := by
  change ((List.finRange m).map E.cost).sum = m
  rw [show E.cost = fun _ => 1 from funext h]
  simp [List.map_const', List.sum_replicate]

/-- Partial separated sums in the second clipping scan. -/
theorem rationalClipSums_envelope (u p : Fin m → ℚ) (t : ℚ)
    (paid free : Finset (Fin m)) {D A U L : ℕ}
    (ht : Height L t)
    (hu : ∀ c, (u c).den ∣ U ∧ |u c| ≤ 1)
    (hp : ∀ c, RationalEnvelope D A (p c)) :
    let F := t.den * U * D
    let B := A + L + m + 1
    RationalEnvelope F B (∑ c ∈ paid, p c) ∧
      RationalEnvelope F B (1 - ∑ c ∈ paid, p c) ∧
      RationalEnvelope F B (∑ c ∈ free, u c) ∧
      RationalEnvelope F B (t + ∑ c ∈ free, u c) := by
  classical
  let F := t.den * U * D
  let B := A + L + m
  have hD : D ∣ F := ⟨t.den * U, by dsimp [F]; ac_rfl⟩
  have hU : U ∣ F := ⟨t.den * D, by dsimp [F]; ac_rfl⟩
  have hT : t.den ∣ F := ⟨U * D, by dsimp [F]; ac_rfl⟩
  have hPc : paid.card ≤ m := by simpa using card_le_univ paid
  have hFc : free.card ≤ m := by simpa using card_le_univ free
  have hP : RationalEnvelope F B (∑ c ∈ paid, p c) :=
    (RationalEnvelope.sum paid p (fun c _ => hp c)).mono hD (by dsimp [B]; omega)
  have hU0 (c : Fin m) : RationalEnvelope U 0 (u c) :=
    ⟨(hu c).1, by simpa only [pow_zero] using (hu c).2⟩
  have hFree : RationalEnvelope F B (∑ c ∈ free, u c) :=
    (RationalEnvelope.sum free u (fun c _ => hU0 c)).mono hU (by dsimp [B]; omega)
  have hOne : RationalEnvelope F B 1 := by
    exact ⟨by simp, by simpa only [abs_one] using
      (one_le_pow₀ (show (1 : ℚ) ≤ 2 by norm_num) (n := B))⟩
  have hReserve : RationalEnvelope F B t :=
    (show RationalEnvelope F L t from ⟨hT, absolute_bound_of_height ht⟩).mono
      (dvd_refl _) (by dsimp [B]; omega)
  have hB : B ≤ B + 1 := Nat.le_succ _
  exact ⟨hP.mono (dvd_refl _) hB, hOne.sub hP, hFree.mono (dvd_refl _) hB,
    hReserve.add hFree⟩

end AdditamentPB

