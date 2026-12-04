import AdditamentCore.Proofs.Prices.FractionalPhase
import Voting.ParticipatoryBudgeting.Core
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! The ordinary and strict weighted completion constructions, their individual
demand estimates, and the factor-four endpoint. -/

open scoped BigOperators Topology

namespace AdditamentPB

noncomputable section

variable {n m : ℕ}

def completionConstant : ℝ := 197 / 40

def completionGain (U t : ℝ) : ℝ :=
  if 0 < t then min 1 (2 * t / (U + t)) else 0

def phaseSequenceCharge : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (ℓ, q) :: rest =>
    (1 - Real.exp (-q)) + Real.exp (-(ℓ * q)) * phaseSequenceCharge rest

private def sequenceBound (y : ℝ) : ℝ := min 1 (2 / (1 + y))

private theorem sequenceBound_anti {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    sequenceBound z ≤ sequenceBound y :=
  min_le_min_left _ (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

private theorem rpow_tangent_le {x a ell : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hell : 1 ≤ ell) :
    a ^ ell + (ell * a ^ (ell - 1)) * (x - a) ≤ x ^ ell := by
  have ha' : a ∈ Set.Ici (0 : ℝ) := ha.le
  have hx' : x ∈ Set.Ici (0 : ℝ) := hx
  have hderiv : HasDerivAt (fun r : ℝ => r ^ ell) (ell * a ^ (ell - 1)) a := by
    simpa [mul_comm] using Real.hasDerivAt_rpow_const (p := ell) (x := a) (Or.inl ha.ne')
  have hconv := convexOn_rpow hell
  rcases lt_trichotomy a x with h | rfl | h
  · have h' := hconv.le_slope_of_hasDerivAt ha' hx' h hderiv
    rw [slope_def_field] at h'
    have h' := (le_div_iff₀ (sub_pos.mpr h)).1 h'
    linarith
  · simp
  · have h' := hconv.slope_le_of_hasDerivAt hx' ha' h hderiv
    rw [slope_def_field] at h'
    have h' := (div_le_iff₀ (sub_pos.mpr h)).1 h'
    nlinarith only [h']

private theorem sequenceBound_step {ell y x : ℝ} (hell : 0 ≤ ell) (hy : 0 ≤ y)
    (hx : 0 < x) (hx₁ : x ≤ 1) :
    sequenceBound (ell + y) ≤ 1 - x + sequenceBound y * x ^ ell := by
  let p := sequenceBound y
  have hy₁ : 0 < 1 + y := by positivity
  have hp : 0 < p := lt_min zero_lt_one (div_pos (by norm_num) hy₁)
  have hp₁ : p ≤ 1 := min_le_left _ _
  have hanti : sequenceBound (ell + y) ≤ p := sequenceBound_anti hy (by linarith)
  change sequenceBound (ell + y) ≤ 1 - x + p * x ^ ell
  by_cases hsmall : ell ≤ 1
  · refine hanti.trans ?_
    have hxp : x ≤ x ^ ell := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hx hx₁ hsmall
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxp) hp.le,
      mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hx₁)]
  · have hell' : 1 < ell := lt_of_not_ge hsmall
    let t := p * ell
    by_cases hsmall_t : t ≤ 1
    · refine hanti.trans ?_
      have htan := rpow_tangent_le (a := 1) hx.le (by norm_num) hell'.le
      simp only [Real.one_rpow, mul_one] at htan
      nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr htan),
        mul_nonneg (sub_nonneg.mpr hsmall_t) (sub_nonneg.mpr hx₁)]
    have ht : 1 < t := lt_of_not_ge hsmall_t
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have hden : 0 < ell - 1 := sub_pos.mpr hell'
    have hel : 0 < ell := zero_lt_one.trans hell'
    have hlog : 0 < Real.log t := Real.log_pos ht
    let a := Real.exp (-Real.log t / (ell - 1))
    have ha : 0 < a := Real.exp_pos _
    have hpow : a ^ (ell - 1) = 1 / t := by
      rw [Real.rpow_def_of_pos ha]
      dsimp [a]
      rw [Real.log_exp, div_mul_cancel₀ _ hden.ne', Real.exp_neg, Real.exp_log ht₀, one_div]
    have hpell : p * (ell * a ^ (ell - 1)) = 1 := by
      rw [hpow, ← mul_assoc]
      change t * (1 / t) = 1
      exact mul_div_cancel₀ 1 ht₀.ne'
    have hepow : a ^ ell = a / t := by
      rw [show ell = 1 + (ell - 1) by ring, Real.rpow_add ha, Real.rpow_one]
      rw [hpow, mul_one_div]
    have haPay : p * a ^ ell = a / ell := by
      rw [hepow]
      dsimp [t]
      field_simp
    have hlb : 1 - (1 - 1 / ell) * a ≤ 1 - x + p * x ^ ell := by
      have hm := mul_le_mul_of_nonneg_left (rpow_tangent_le hx.le ha hell'.le) hp.le
      rw [mul_add, ← mul_assoc, hpell, one_mul, haPay] at hm
      rw [sub_mul, one_mul, one_div_mul_eq_div]
      linarith
    apply le_trans _ hlb
    by_cases hys : y ≤ 1
    · have hpEq : p = 1 := by
        apply min_eq_left
        exact (le_div_iff₀ hy₁).2 (by linarith)
      have htEq : t = ell := by simp [t, hpEq]
      have hlog₁ : 1 / ell ≤ Real.log ell / (ell - 1) := by
        apply (le_div_iff₀ hden).2
        calc
          1 / ell * (ell - 1) = 1 - ell⁻¹ := by field_simp
          _ ≤ Real.log ell := Real.one_sub_inv_le_log_of_pos hel
      have hlog₂ : Real.log (1 + 1 / ell) ≤ 1 / ell := by
        have hpos : 0 < 1 + 1 / ell := by positivity
        have h := Real.log_le_sub_one_of_pos hpos
        linarith
      have ha_le : a ≤ ell / (ell + 1) := by
        have hpos : 0 < 1 + 1 / ell := by positivity
        have h : a ≤ Real.exp (- Real.log (1 + 1 / ell)) := by
          dsimp [a]
          rw [Real.exp_le_exp, htEq, neg_div]
          exact neg_le_neg (hlog₂.trans hlog₁)
        rw [Real.exp_neg, Real.exp_log hpos] at h
        convert h using 1
        field_simp
      have hc : 0 ≤ 1 - 1 / ell :=
        sub_nonneg.mpr ((div_le_one₀ hel).2 hell'.le)
      calc
        sequenceBound (ell + y) ≤ 2 / (1 + (ell + y)) := min_le_right _ _
        _ ≤ 2 / (ell + 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = 1 - (1 - 1 / ell) * (ell / (ell + 1)) := by field_simp; ring
        _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left ha_le hc) _
    · have hy' : 1 < y := lt_of_not_ge hys
      have hpEq : p = 2 / (1 + y) := by
        apply min_eq_right
        exact (div_le_one₀ hy₁).2 (by linarith)
      have htell : t ≤ ell := by
        dsimp [t]
        simpa using mul_le_mul_of_nonneg_right hp₁ hel.le
      have htden : 0 < ell * t - 1 := by
        nlinarith only [mul_pos (sub_pos.mpr hell') ht₀, ht]
      have ha_le : a ≤ ((ell - 1) * t) / (ell * t - 1) := by
        have hdz : 0 < 1 + Real.log t / (ell - 1) := by positivity
        have hpz : 0 < 1 + (1 - t⁻¹) / (ell - 1) := by
          have h : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr
            (by simpa [one_div] using (div_le_one₀ ht₀).2 ht.le)
          positivity
        have hstep : a ≤ 1 / (1 + Real.log t / (ell - 1)) := by
          dsimp [a]
          rw [neg_div, Real.exp_neg, ← one_div]
          exact div_le_div_of_nonneg_left (by norm_num) hdz (by
            simpa [add_comm] using Real.add_one_le_exp (Real.log t / (ell - 1)))
        have hstep' :
            1 / (1 + Real.log t / (ell - 1)) ≤ 1 / (1 + (1 - t⁻¹) / (ell - 1)) :=
          div_le_div_of_nonneg_left (by norm_num) hpz (add_le_add_right
            (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos ht₀) hden.le) 1)
        convert hstep.trans hstep' using 1
        field_simp
        <;> ring
      have hmain : 2 * t / (ell * (t + 2)) ≤
          ((2 * ell - 1) * t - ell) / (ell * (ell * t - 1)) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h₁ := mul_nonneg (sub_nonneg.mpr htell) (by linarith : 0 ≤ 3 * t - 2)
        have h₂ := mul_nonneg ht₀.le (sub_nonneg.mpr ht.le)
        have hpoly : 0 ≤ ell * (3 * t - 2) - t ^ 2 := by nlinarith only [h₁, h₂]
        nlinarith only [mul_nonneg hel.le hpoly]
      have hc : 0 ≤ 1 - 1 / ell :=
        sub_nonneg.mpr ((div_le_one₀ hel).2 hell'.le)
      calc
        sequenceBound (ell + y) ≤ 2 / (1 + (ell + y)) := min_le_right _ _
        _ = 2 * t / (ell * (t + 2)) := by dsimp [t]; rw [hpEq]; field_simp; ring
        _ ≤ _ := hmain
        _ = 1 - (1 - 1 / ell) * (((ell - 1) * t) / (ell * t - 1)) := by field_simp; ring
        _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left ha_le hc) _

theorem phaseSequenceCharge_bound (l : List (ℝ × ℝ))
    (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    min 1 (2 / (1 + (l.map Prod.fst).sum)) ≤ phaseSequenceCharge l := by
  change sequenceBound (l.map Prod.fst).sum ≤ phaseSequenceCharge l
  induction l with
  | nil => norm_num [phaseSequenceCharge, sequenceBound]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have ih' := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have hsum : 0 ≤ (l.map Prod.fst).sum := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact (hl a (List.mem_cons_of_mem _ ha)).1
    have he := Real.exp_pos (-p.2)
    have he₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.2)
    have hstep := sequenceBound_step hp.1 hsum he he₁
    rw [Real.rpow_def_of_pos he, Real.log_exp, show -p.2 * p.1 = -(p.1 * p.2) by ring] at hstep
    change sequenceBound (p.1 + (l.map Prod.fst).sum) ≤
      1 - Real.exp (-p.2) + Real.exp (-(p.1 * p.2)) * phaseSequenceCharge l
    refine hstep.trans ?_
    rw [mul_comm (sequenceBound (l.map Prod.fst).sum)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ih' (Real.exp_nonneg _)) _

private theorem completionGain_nonneg {U t : ℝ} (hU : 0 ≤ U) :
    0 ≤ completionGain U t := by
  by_cases ht : 0 < t
  · unfold completionGain
    rw [if_pos ht]
    positivity
  · simp [completionGain, ht]

theorem completionGain_demand {C : Type*} [DecidableEq C] (T : Finset C)
    {u : C → ℝ} {U h : ℝ} {r : ℕ}
    (hU : 0 ≤ U) (hh : 0 ≤ h) (hu : ∀ c ∈ T, 0 ≤ u c ∧ u c ≤ h) (hr : 2 ≤ r)
    (hsum : (r : ℝ) / 2 * U + ((r : ℝ) - 1) * h < ∑ c ∈ T, u c) :
    (r : ℝ) ≤ ∑ c ∈ T, completionGain U (u c) := by
  classical
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hh' : 0 < h := by
    by_contra! hnp
    have hz : h = 0 := le_antisymm hnp hh
    have hs0 : (∑ c ∈ T, u c) = 0 := Finset.sum_eq_zero (fun c hc =>
      le_antisymm ((hu c hc).2.trans hz.le) (hu c hc).1)
    rw [hz, hs0, mul_zero, add_zero] at hsum
    exact (not_lt_of_ge (mul_nonneg (by linarith : 0 ≤ (r : ℝ) / 2) hU)) hsum
  by_cases hsmall : h ≤ U
  · have hden : 0 < U + h := add_pos_of_nonneg_of_pos hU hh'
    have hgain (c : C) (hc : c ∈ T) :
        2 * u c / (U + h) ≤ completionGain U (u c) := by
      have huc := hu c hc
      by_cases hc₀ : 0 < u c
      · rw [completionGain, if_pos hc₀]
        refine le_min ?_ ?_
        · apply (div_le_one₀ hden).2
          linarith only [huc.2, hsmall]
        · exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) huc.1)
            (add_pos_of_nonneg_of_pos hU hc₀) (add_le_add_right huc.2 U)
      · have hz : u c = 0 := le_antisymm (le_of_not_gt hc₀) huc.1
        simp [hz, completionGain]
    have hrle : (r : ℝ) ≤ 2 * (∑ c ∈ T, u c) / (U + h) := by
      apply (le_div_iff₀ hden).2
      nlinarith only [hsum, mul_nonneg (sub_nonneg.mpr hr') hh]
    have hle := Finset.sum_le_sum hgain
    rw [← Finset.sum_div, ← Finset.mul_sum] at hle
    exact hrle.trans hle
  · let A := T.filter (fun c => 0 < u c ∧ U ≤ u c)
    let B := T \ A
    have hAT : A ⊆ T := Finset.filter_subset _ _
    have hBT : B ⊆ T := Finset.sdiff_subset
    have hAB : (∑ c ∈ B, u c) + (∑ c ∈ A, u c) = ∑ c ∈ T, u c :=
      Finset.sum_sdiff hAT
    have hsumA : (∑ c ∈ A, u c) ≤ (A.card : ℝ) * h := by
      calc
        _ ≤ ∑ _c ∈ A, h := Finset.sum_le_sum (fun c hc => (hu c (hAT hc)).2)
        _ = _ := by simp
    have hgainA : (∑ c ∈ A, completionGain U (u c)) = (A.card : ℝ) := by
      calc
        _ = ∑ _c ∈ A, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro c hc
          have hc' := (Finset.mem_filter.mp hc).2
          rw [completionGain, if_pos hc'.1, min_eq_left]
          exact (le_div_iff₀ (add_pos_of_nonneg_of_pos hU hc'.1)).2 (by
            linarith only [hc'.2])
        _ = _ := by simp
    have hgainAB :
        (∑ c ∈ B, completionGain U (u c)) + A.card = ∑ c ∈ T, completionGain U (u c) := by
      rw [← hgainA]
      exact Finset.sum_sdiff hAT
    by_cases hcard : r ≤ A.card
    · have hcard' : (r : ℝ) ≤ A.card := by exact_mod_cast hcard
      rw [← hgainAB]
      have hnonneg : 0 ≤ ∑ c ∈ B, completionGain U (u c) :=
        Finset.sum_nonneg (fun _ _ => completionGain_nonneg hU)
      linarith
    · have hi : (A.card : ℝ) + 1 ≤ r := by
        have hi : A.card + 1 ≤ r := Nat.lt_of_not_ge hcard
        exact_mod_cast hi
      have hB (c : C) (hc : c ∈ B) : u c = 0 ∨ u c < U := by
        rcases eq_or_lt_of_le (hu c (hBT hc)).1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr (lt_of_not_ge (fun h' => (Finset.mem_sdiff.mp hc).2
            (Finset.mem_filter.mpr ⟨hBT hc, h, h'⟩)))
      by_cases hzero : U = 0
      · have hz : (∑ c ∈ B, u c) = 0 := Finset.sum_eq_zero (fun c hc =>
          (hB c hc).resolve_right (fun h => (not_lt_of_ge (hu c (hBT hc)).1) (hzero ▸ h)))
        rw [← hAB, hz, hzero] at hsum
        nlinarith only [hsum, hsumA, mul_nonneg (show 0 ≤ (r : ℝ) - 1 - A.card by linarith) hh]
      · have hU' : 0 < U := lt_of_le_of_ne hU (Ne.symm hzero)
        have hlower : (∑ c ∈ B, u c) / U ≤ ∑ c ∈ B, completionGain U (u c) := by
          rw [Finset.sum_div]
          apply Finset.sum_le_sum
          intro c hc
          rcases hB c hc with h | h
          · simp [h, completionGain]
          have hc₀ := (hu c (hBT hc)).1
          rcases eq_or_lt_of_le hc₀ with he | hp
          · simp [← he, completionGain]
          · rw [completionGain, if_pos hp]
            refine le_min ((div_le_one₀ hU').2 h.le) ?_
            apply (div_le_div_iff₀ hU' (add_pos hU' hp)).2
            nlinarith only [mul_nonneg hc₀ (sub_nonneg.mpr h.le)]
        have hpos : (r : ℝ) - 1 - A.card ≥ 0 := by linarith
        have hhu : 0 ≤ h - U := by linarith only [lt_of_not_ge hsmall]
        have hneed : ((r : ℝ) - A.card) ≤ (∑ c ∈ B, u c) / U := by
          apply (le_div_iff₀ hU').2
          rw [← hAB] at hsum
          nlinarith only [hsum, hsumA, mul_nonneg hpos hhu,
            mul_nonneg (sub_nonneg.mpr hr') hU]
        rw [← hgainAB]
        linarith only [hneed, hlower]

structure WeightedCompletion (E : Election n m) (D : Finset (Fin m)) (K : ℝ)
    (ω : Fin n → ℝ) where
  selected : Finset (Fin m)
  price : Fin n → Fin m → ℝ
  subset : selected ⊆ D
  cost_le : E.costOf selected ≤ K
  price_nonneg : ∀ i c, 0 ≤ price i c
  price_support : ∀ i c, c ∉ D \ selected → price i c = 0
  price_ge : ∀ i, ∀ c ∈ D \ selected, ω i * completionGain (E.value i selected)
    (E.utility i c) ≤ price i c
  price_cap : ∀ c ∈ D \ selected, 0 < (∑ i, ω i) →
    (∑ i, price i c) < completionConstant * (∑ i, ω i) / K * E.cost c
  zero_weight : (∑ i, ω i) = 0 → selected = ∅ ∧ ∀ i c, price i c = 0

def WeightedCompletion.Strict {E : Election n m} {D : Finset (Fin m)} {K : ℝ}
    {ω : Fin n → ℝ} (R : WeightedCompletion E D K ω) : Prop :=
  ∀ i, ∀ c ∈ D \ R.selected, E.value i R.selected = 0 → 0 < E.utility i c →
    phaseLambda * ω i ≤ R.price i c

private structure CompletionState (n m : ℕ) where
  available : Finset (Fin m)
  budget : ℝ
  weight : Fin n → ℝ
  budget_pos : 0 < budget
  weight_nonneg : ∀ i, 0 ≤ weight i

private def CompletionState.total (S : CompletionState n m) : ℝ :=
  ∑ i, S.weight i

private structure CompletionStep (E : Election n m) (S : CompletionState n m) where
  selected : Finset (Fin m)
  scale : Fin n → ℝ
  subset : selected ⊆ S.available
  cost_lt : E.costOf selected < S.budget
  scale_lower : ∀ i, -1 ≤ scale i
  next_nonneg : ∀ i, 0 ≤ phaseWeight true (S.weight i) (E.value i selected) (scale i)
  ratio_le :
    (∑ i, phaseWeight true (S.weight i) (E.value i selected) (scale i)) /
      (S.budget - E.costOf selected) ≤ phaseRho * S.total / S.budget
  ratio_lt : 0 < S.total →
    (∑ i, phaseWeight true (S.weight i) (E.value i selected) (scale i)) /
      (S.budget - E.costOf selected) < phaseRho * S.total / S.budget
  column : ∀ c ∈ S.available \ selected,
    (∑ i, S.weight i * phaseUtility true (E.utility i c) (scale i)) ≤
      7 * S.total / (2 * S.budget) * E.cost c

private def CompletionStep.next {E : Election n m} {S : CompletionState n m}
    (P : CompletionStep E S) : CompletionState n m where
  available := S.available \ P.selected
  budget := S.budget - E.costOf P.selected
  budget_pos := sub_pos.mpr P.cost_lt
  weight i := phaseWeight true (S.weight i) (E.value i P.selected) (P.scale i)
  weight_nonneg := P.next_nonneg

private def CompletionStep.charge {E : Election n m} {S : CompletionState n m}
    (P : CompletionStep E S) (i : Fin n) (c : Fin m) : ℝ :=
  S.weight i * phaseUtility true (E.utility i c) (P.scale i)

private theorem CompletionStep.charge_nonneg {E : Election n m} {S : CompletionState n m}
    (P : CompletionStep E S) (i : Fin n) (c : Fin m) : 0 ≤ P.charge i c := by
  apply mul_nonneg (S.weight_nonneg i)
  by_cases hs : 0 < P.scale i
  · simp only [phaseUtility, if_pos hs]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (E.utility_nonneg i c)) hs.le))
  · by_cases hu : 0 < E.utility i c
    · simp [phaseUtility, hs, hu, scaleMultiplier, phaseLambda]
      have h := le_of_not_gt hs
      linarith
    · simp [phaseUtility, hs, hu]

private theorem phaseWeight_negOne (ω U : ℝ) : phaseWeight true ω U (-1) = 0 := by
  by_cases hU : U = 0 <;> norm_num [phaseWeight, scaleMultiplier, phaseLambda, hU]

private theorem completionStep_exists (E : Election n m) (S : CompletionState n m) :
    Nonempty (CompletionStep E S) := by
  have hν : 0 ≤ S.total := Finset.sum_nonneg (fun i _ => S.weight_nonneg i)
  by_cases hz : S.total = 0
  · have hzero (i : Fin n) : S.weight i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => S.weight_nonneg i)).1 hz i (Finset.mem_univ i)
    refine ⟨{
      selected := ∅
      scale := fun _ => -1
      subset := Finset.empty_subset _
      cost_lt := by simpa [Election.costOf] using S.budget_pos
      scale_lower := fun _ => le_rfl
      next_nonneg := fun i => by simp [phaseWeight_negOne]
      ratio_le := by simp [hz, phaseWeight_negOne]
      ratio_lt := fun h => (h.ne' hz).elim
      column := fun c _ => by simp [hzero, hz] }⟩
  have hν' : 0 < S.total := lt_of_le_of_ne hν (Ne.symm hz)
  have hρ : 0 < phaseRho := by norm_num [phaseRho]
  by_cases hcost : E.costOf S.available ≤ 5 * S.budget / 7
  · have hlt : E.costOf S.available < S.budget := by linarith [S.budget_pos]
    have hr : 0 < phaseRho * S.total / S.budget := div_pos (mul_pos hρ hν') S.budget_pos
    refine ⟨{
      selected := S.available
      scale := fun _ => -1
      subset := Finset.Subset.refl _
      cost_lt := hlt
      scale_lower := fun _ => le_rfl
      next_nonneg := fun i => by simp [phaseWeight_negOne]
      ratio_le := by simpa [phaseWeight_negOne] using hr.le
      ratio_lt := fun _ => by simpa [phaseWeight_negOne] using hr
      column := fun c hc => by simp at hc }⟩
  have hA : 0 < 5 * S.budget / 7 := by have := S.budget_pos; positivity
  obtain ⟨F⟩ := exists_fractionalPhase E S.available hA (le_of_not_ge hcost)
    S.weight S.weight_nonneg true
  obtain ⟨O, hO, _, hcost, hwn, hrat, hcol⟩ :=
    phase_round E S.available S.budget_pos S.weight S.weight_nonneg hν' true F
  exact ⟨{
    selected := O
    scale := F.scale
    subset := hO
    cost_lt := hcost
    scale_lower := fun i => by simpa [phaseLowerBound] using F.scale_lower i
    next_nonneg := fun i => (hwn i).1
    ratio_le := hrat.le
    ratio_lt := fun _ => hrat
    column := hcol }⟩

private def completionStep (E : Election n m) (S : CompletionState n m) :
    CompletionStep E S :=
  Classical.choice (completionStep_exists E S)

private def completionState (E : Election n m) (initial : CompletionState n m) :
    ℕ → CompletionState n m
  | 0 => initial
  | t + 1 => (completionStep E (completionState E initial t)).next

private def phaseAt (E : Election n m) (initial : CompletionState n m) (t : ℕ) :
    CompletionStep E (completionState E initial t) :=
  completionStep E (completionState E initial t)

private theorem completionState_succ (E : Election n m) (initial : CompletionState n m) (t : ℕ) :
    completionState E initial (t + 1) = (phaseAt E initial t).next := rfl

private theorem completionState_avail_antitone (E : Election n m) (initial : CompletionState n m) :
    Antitone (fun t => (completionState E initial t).available) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [completionState_succ]
  exact Finset.sdiff_subset

private theorem completionState_avail_stabilizes (E : Election n m) (initial : CompletionState n m) :
    ∃ t, ∀ j, (completionState E initial (t + j)).available =
      (completionState E initial t).available := by
  classical
  let s := fun t => (completionState E initial t).available
  let k := Nat.find (show ∃ c : ℕ, ∃ t, (s t).card = c from ⟨(s 0).card, 0, rfl⟩)
  have hmin (c : ℕ) (hc : ∃ t, (s t).card = c) : k ≤ c := Nat.find_min' _ hc
  obtain ⟨t, ht⟩ := Nat.find_spec (show ∃ c : ℕ, ∃ t, (s t).card = c from ⟨(s 0).card, 0, rfl⟩)
  change (s t).card = k at ht
  refine ⟨t, fun j => Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · exact completionState_avail_antitone E initial (Nat.le_add_right t j)
  · rw [ht]
    exact hmin _ ⟨t + j, rfl⟩

private theorem completionBudget_identity (E : Election n m) (initial : CompletionState n m)
    (t : ℕ) :
    (completionState E initial t).budget =
      initial.budget - E.costOf (initial.available \ (completionState E initial t).available) := by
  induction t with
  | zero => simp [completionState, Election.costOf]
  | succ t ih =>
    let S := completionState E initial t
    let P := phaseAt E initial t
    have hS : S.available ⊆ initial.available := completionState_avail_antitone E initial (Nat.zero_le t)
    have he : (initial.available \ S.available) ∪ P.selected =
        initial.available \ (S.available \ P.selected) := by
      ext c
      simp
      grind [P.subset]
    have hd : Disjoint (initial.available \ S.available) P.selected :=
      Finset.disjoint_left.mpr (fun c hc hp => (Finset.mem_sdiff.mp hc).2 (P.subset hp))
    change S.budget - E.costOf P.selected =
      initial.budget - E.costOf (initial.available \ (S.available \ P.selected))
    rw [← he]
    have hcost : E.costOf ((initial.available \ S.available) ∪ P.selected) =
        E.costOf (initial.available \ S.available) + E.costOf P.selected :=
      Finset.sum_union hd
    rw [hcost]
    rw [show S.budget = initial.budget - E.costOf (initial.available \ S.available) from ih]
    ring

private theorem phaseRho_bounds : 0 < phaseRho ∧ phaseRho < 1 := by
  norm_num [phaseRho]

private theorem completionState_total_nonneg (S : CompletionState n m) : 0 ≤ S.total :=
  Finset.sum_nonneg (fun i _ => S.weight_nonneg i)

private theorem completionRatio (E : Election n m) (initial : CompletionState n m)
    (t : ℕ) :
    (completionState E initial t).total / (completionState E initial t).budget ≤
      phaseRho ^ t * (initial.total / initial.budget) := by
  induction t with
  | zero => simp [completionState]
  | succ t ih =>
    rw [completionState_succ]
    let S := completionState E initial t
    let P := phaseAt E initial t
    calc
      P.next.total / P.next.budget ≤ phaseRho * S.total / S.budget := P.ratio_le
      _ = phaseRho * (S.total / S.budget) := mul_div_assoc _ _ _
      _ ≤ phaseRho * (phaseRho ^ t * (initial.total / initial.budget)) :=
        mul_le_mul_of_nonneg_left ih phaseRho_bounds.1.le
      _ = _ := by rw [pow_succ]; ring

private theorem completionWeight_tendsto (E : Election n m) (initial : CompletionState n m)
    (i : Fin n) :
    Filter.Tendsto (fun t => (completionState E initial t).weight i)
      Filter.atTop (𝓝 0) := by
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one phaseRho_bounds.1.le
    phaseRho_bounds.2).mul_const initial.total
  simp only [zero_mul] at hpow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
  · exact fun t => (completionState E initial t).weight_nonneg i
  · intro t
    let S := completionState E initial t
    have hS : S.budget ≤ initial.budget := by
      rw [show S.budget = initial.budget - E.costOf (initial.available \ S.available) from
        completionBudget_identity E initial t]
      exact sub_le_self _ (E.costOf_nonneg _)
    calc
      S.weight i ≤ S.total :=
        Finset.single_le_sum (fun j _ => S.weight_nonneg j) (Finset.mem_univ i)
      _ ≤ (phaseRho ^ t * (initial.total / initial.budget)) * S.budget :=
        (div_le_iff₀ S.budget_pos).1 (completionRatio E initial t)
      _ ≤ (phaseRho ^ t * (initial.total / initial.budget)) * initial.budget :=
        mul_le_mul_of_nonneg_left hS (by
          have hh := completionState_total_nonneg initial
          have hb := initial.budget_pos
          have hp := phaseRho_bounds.1
          positivity)
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ initial.budget_pos.ne']

private theorem completionEarlyNonpos (E : Election n m) (initial : CompletionState n m)
    (i : Fin n) (hi : 0 < initial.weight i) : ∃ t, (phaseAt E initial t).scale i ≤ 0 := by
  by_contra! h
  have hpos (t : ℕ) : 0 < (completionState E initial t).weight i := by
    induction t with
    | zero => exact hi
    | succ t ih =>
      rw [completionState_succ]
      change 0 < phaseWeight true ((completionState E initial t).weight i)
        (E.value i (phaseAt E initial t).selected) ((phaseAt E initial t).scale i)
      rw [phaseWeight, if_pos (h t)]
      exact mul_pos ih (Real.exp_pos _)
  obtain ⟨s, hs⟩ := completionState_avail_stabilizes E initial
  have hempty (j : ℕ) : (phaseAt E initial (s + j)).selected = ∅ := by
    let S := completionState E initial (s + j)
    let P := phaseAt E initial (s + j)
    have he : S.available \ P.selected = S.available := by
      change (completionState E initial ((s + j) + 1)).available =
        (completionState E initial (s + j)).available
      rw [show s + j + 1 = s + (j + 1) by omega, hs (j + 1), hs j]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hmem : c ∈ S.available \ P.selected := by rw [he]; exact P.subset hc
    exact (Finset.mem_sdiff.mp hmem).2 hc
  have hconst (j : ℕ) :
      (completionState E initial (s + j)).weight i = (completionState E initial s).weight i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, completionState_succ]
      change phaseWeight true ((completionState E initial (s + j)).weight i)
        (E.value i (phaseAt E initial (s + j)).selected) ((phaseAt E initial (s + j)).scale i) = _
      rw [phaseWeight, if_pos (h (s + j)), hempty j]
      simpa [FairDivision.additiveValue] using ih
  have hlim := completionWeight_tendsto E initial i
  have hle : (completionState E initial s).weight i ≤ 0 := by
    apply ge_of_tendsto hlim
    exact Filter.eventually_atTop.2 ⟨s, fun t ht => by
      rw [← Nat.add_sub_of_le ht, hconst]⟩
  exact (not_lt_of_ge hle) (hpos s)

private theorem completionUtility_prefix (E : Election n m) (initial : CompletionState n m)
    (i : Fin n) (t : ℕ) :
    (∑ j ∈ Finset.range t, E.value i (phaseAt E initial j).selected) =
      E.value i (initial.available \ (completionState E initial t).available) := by
  induction t with
  | zero => simp [completionState, FairDivision.additiveValue]
  | succ t ih =>
    let S := completionState E initial t
    let P := phaseAt E initial t
    have hS : S.available ⊆ initial.available :=
      completionState_avail_antitone E initial (Nat.zero_le t)
    have he : (initial.available \ S.available) ∪ P.selected =
        initial.available \ (S.available \ P.selected) := by
      ext c
      simp
      grind [P.subset]
    have hd : Disjoint (initial.available \ S.available) P.selected :=
      Finset.disjoint_left.mpr (fun c hc hp => (Finset.mem_sdiff.mp hc).2 (P.subset hp))
    rw [Finset.sum_range_succ, ih]
    change E.value i (initial.available \ S.available) + E.value i P.selected =
      E.value i (initial.available \ (S.available \ P.selected))
    rw [← he]
    exact (Finset.sum_union hd).symm

private def phaseChargesList (E : Election n m) (initial : CompletionState n m)
    (i : Fin n) (c : Fin m) (start length : ℕ) : List (ℝ × ℝ) :=
  List.ofFn fun j : Fin length =>
    let P := phaseAt E initial (start + j.val)
    (E.value i P.selected / E.utility i c, E.utility i c / P.scale i)

private theorem phaseChargesList_eq (E : Election n m) (initial : CompletionState n m)
    (i : Fin n) (c : Fin m) (start length : ℕ) (hc : 0 < E.utility i c)
    (hscales : ∀ j < length, 0 < (phaseAt E initial (start + j)).scale i) :
    (∑ j ∈ Finset.range length, (phaseAt E initial (start + j)).charge i c) +
      (completionState E initial (start + length)).weight i =
    (completionState E initial start).weight i *
      phaseSequenceCharge (phaseChargesList E initial i c start length) := by
  induction length generalizing start with
  | zero => simp [phaseChargesList, phaseSequenceCharge]
  | succ length ih =>
    let P := phaseAt E initial start
    let w := (completionState E initial start).weight i
    have hp : 0 < P.scale i := by simpa [P] using hscales 0 (Nat.zero_lt_succ _)
    have htail := ih (start + 1) (fun j hj => by
      rw [show start + 1 + j = start + (j + 1) by omega]
      exact hscales (j + 1) (Nat.succ_lt_succ hj))
    have hnext : (completionState E initial (start + 1)).weight i =
        w * Real.exp (-E.value i P.selected / P.scale i) := by
      rw [completionState_succ]
      change phaseWeight true w (E.value i P.selected) (P.scale i) = _
      simp [phaseWeight, hp]
    have hstart : P.charge i c = w * (1 - Real.exp (-E.utility i c / P.scale i)) := by
      simp [P, CompletionStep.charge, w, phaseUtility, hp]
    have hhead :
        phaseChargesList E initial i c start (length + 1) =
          (E.value i P.selected / E.utility i c, E.utility i c / P.scale i) ::
            phaseChargesList E initial i c (start + 1) length := by
      unfold phaseChargesList
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ, P]
      congr 1
      apply congrArg List.ofFn
      funext j
      rw [show start + (j.val + 1) = start + 1 + j.val by omega]
    rw [Finset.sum_range_succ', hhead, phaseSequenceCharge]
    conv_lhs => enter [1, 1, 2, j]; rw [show start + (j + 1) = start + 1 + j by omega]
    rw [show start + (length + 1) = start + 1 + length by omega, Nat.add_zero]
    rw [add_right_comm, htail, hnext]
    change (w * Real.exp (-E.value i P.selected / P.scale i)) *
        phaseSequenceCharge (phaseChargesList E initial i c (start + 1) length) + P.charge i c =
      w * _
    rw [hstart]
    have he : E.value i P.selected / E.utility i c * (E.utility i c / P.scale i) =
        E.value i P.selected / P.scale i := by field_simp
    rw [he]
    simp only [neg_div]
    ring

private theorem completionChargeSum (E : Election n m) (initial : CompletionState n m)
    (c : Fin m) (hn : 0 < initial.total)
    (hc : ∀ t, c ∈ (completionState E initial t).available \ (phaseAt E initial t).selected) :
    (∀ i, Summable (fun t => (phaseAt E initial t).charge i c)) ∧
      (∑ i, ∑' t, (phaseAt E initial t).charge i c) <
        completionConstant * initial.total / initial.budget * E.cost c := by
  let f (t : ℕ) := ∑ i, (phaseAt E initial t).charge i c
  let A := (7 / 2 : ℝ) * (initial.total / initial.budget) * E.cost c
  let g (t : ℕ) := A * phaseRho ^ t
  have hA (t : ℕ) : let S := completionState E initial t
      7 * S.total / (2 * S.budget) * E.cost c =
        ((7 / 2 : ℝ) * E.cost c) * (S.total / S.budget) := by
    dsimp
    ring
  have hf (t : ℕ) : 0 ≤ f t :=
    Finset.sum_nonneg (fun i _ => (phaseAt E initial t).charge_nonneg i c)
  have hfg (t : ℕ) : f t ≤ g t := calc
    f t ≤ 7 * (completionState E initial t).total / (2 * (completionState E initial t).budget) *
        E.cost c := (phaseAt E initial t).column c (hc t)
    _ = ((7 / 2 : ℝ) * E.cost c) * ((completionState E initial t).total /
        (completionState E initial t).budget) := hA t
    _ ≤ ((7 / 2 : ℝ) * E.cost c) * (phaseRho ^ t * (initial.total / initial.budget)) :=
      mul_le_mul_of_nonneg_left (completionRatio E initial t) (by have := E.cost_pos c; positivity)
    _ = g t := by dsimp [g, A]; ring
  have hfgs : f 1 < g 1 := calc
    f 1 ≤ 7 * (completionState E initial 1).total / (2 * (completionState E initial 1).budget) *
        E.cost c := (phaseAt E initial 1).column c (hc 1)
    _ = ((7 / 2 : ℝ) * E.cost c) * ((completionState E initial 1).total /
        (completionState E initial 1).budget) := hA 1
    _ < ((7 / 2 : ℝ) * E.cost c) * (phaseRho * initial.total / initial.budget) :=
      mul_lt_mul_of_pos_left ((phaseAt E initial 0).ratio_lt hn) (by have := E.cost_pos c; positivity)
    _ = g 1 := by dsimp [g, A]; rw [pow_one]; ring
  have hg : Summable g :=
    (summable_geometric_of_lt_one phaseRho_bounds.1.le phaseRho_bounds.2).mul_left A
  have hs : ∀ i, Summable (fun t => (phaseAt E initial t).charge i c) := by
    intro i
    apply Summable.of_nonneg_of_le (fun t => (phaseAt E initial t).charge_nonneg i c) _ hg
    intro t
    exact (Finset.single_le_sum (fun j _ => (phaseAt E initial t).charge_nonneg j c)
      (Finset.mem_univ i)).trans (hfg t)
  refine ⟨hs, ?_⟩
  have hlt := Summable.tsum_lt_tsum_of_nonneg hf hfg hfgs hg
  have hsum : (∑ i, ∑' t, (phaseAt E initial t).charge i c) = ∑' t, f t :=
    (Summable.tsum_finsetSum (fun i _ => hs i)).symm
  have hgSum : (∑' t, g t) = completionConstant * initial.total / initial.budget * E.cost c := by
    dsimp only [g]
    rw [tsum_mul_left, tsum_geometric_of_lt_one phaseRho_bounds.1.le phaseRho_bounds.2]
    have hconst : (7 / 2 : ℝ) * (1 - phaseRho)⁻¹ = completionConstant := by
      norm_num [completionConstant, phaseRho]
    dsimp [A]
    linear_combination (initial.total / initial.budget * E.cost c) * hconst
  rwa [hsum, ← hgSum]

private theorem completionPrice_lower (E : Election n m) (initial : CompletionState n m)
    {Z : Finset (Fin m)}
    (hZ : ∀ j, initial.available \ (completionState E initial j).available ⊆ Z)
    (i : Fin n) (c : Fin m)
    (hs : Summable (fun t => (phaseAt E initial t).charge i c)) :
    initial.weight i * completionGain (E.value i Z) (E.utility i c) ≤
      ∑' t, (phaseAt E initial t).charge i c := by
  have hnon (t : ℕ) := (phaseAt E initial t).charge_nonneg i c
  by_cases hc : 0 < E.utility i c
  · by_cases hw : 0 < initial.weight i
    · let k := Nat.find (completionEarlyNonpos E initial i hw)
      have hk : (phaseAt E initial k).scale i ≤ 0 := Nat.find_spec (completionEarlyNonpos E initial i hw)
      have hbefore (t : ℕ) (ht : t < k) : 0 < (phaseAt E initial t).scale i := by
        by_contra! h
        exact (Nat.not_lt_of_ge (Nat.find_min' (completionEarlyNonpos E initial i hw) h)) ht
      let L := phaseChargesList E initial i c 0 k
      have hL (p : ℝ × ℝ) (hp : p ∈ L) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
        exact ⟨div_nonneg (E.value_nonneg i _) hc.le,
          div_nonneg hc.le (by rw [Nat.zero_add]; exact (hbefore _ j.isLt).le)⟩
      have hd : (L.map Prod.fst).sum = E.value i
          (initial.available \ (completionState E initial k).available) / E.utility i c := by
        rw [← completionUtility_prefix E initial i k, Finset.sum_div]
        simp only [L, phaseChargesList, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
        let f := fun j => E.value i (phaseAt E initial j).selected / E.utility i c
        calc
          (∑ j : Fin k, f (0 + j.val)) = ∑ j : Fin k, f j.val :=
            Finset.sum_congr rfl (fun j _ => by rw [Nat.zero_add])
          _ = _ := Fin.sum_univ_eq_sum_range f k
      have hd' : (L.map Prod.fst).sum ≤ E.value i Z / E.utility i c := by
        rw [hd]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (hZ k) (fun d _ _ => E.utility_nonneg i d)) hc.le
      have hsumL : 0 ≤ (L.map Prod.fst).sum := by
        rw [hd]
        exact div_nonneg (E.value_nonneg i _) hc.le
      have heq : sequenceBound (E.value i Z / E.utility i c) =
          completionGain (E.value i Z) (E.utility i c) := by
        rw [completionGain, if_pos hc, sequenceBound]
        congr 1
        field_simp
        ring
      have hcomp := (sequenceBound_anti hsumL hd').trans (phaseSequenceCharge_bound L hL)
      rw [heq] at hcomp
      have hsum := phaseChargesList_eq E initial i c 0 k hc (by intro j hj; rw [Nat.zero_add]; exact hbefore j hj)
      simp only [Nat.zero_add, completionState] at hsum
      have hrewrite :
          (∑ j ∈ Finset.range k, (phaseAt E initial (0 + j)).charge i c) =
            ∑ j ∈ Finset.range k, (phaseAt E initial j).charge i c :=
        Finset.sum_congr rfl (fun j _ => by rw [Nat.zero_add])
      rw [hrewrite] at hsum
      have hlast : (completionState E initial k).weight i ≤ (phaseAt E initial k).charge i c := by
        rw [CompletionStep.charge, phaseUtility, if_neg (not_lt_of_ge hk), if_pos hc]
        simp only [if_true]
        have hscale : 1 ≤ scaleMultiplier ((phaseAt E initial k).scale i) := by
          norm_num [scaleMultiplier, phaseLambda]
          linarith
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale
          ((completionState E initial k).weight_nonneg i)
      calc
        _ ≤ initial.weight i * phaseSequenceCharge L := mul_le_mul_of_nonneg_left hcomp hw.le
        _ = (∑ j ∈ Finset.range k, (phaseAt E initial j).charge i c) +
            (completionState E initial k).weight i := hsum.symm
        _ ≤ (∑ j ∈ Finset.range (k + 1), (phaseAt E initial j).charge i c) := by
          rw [Finset.sum_range_succ]
          exact add_le_add_right hlast _
        _ ≤ _ := hs.sum_le_tsum _ (fun t _ => hnon t)
    · have hzero : initial.weight i = 0 := le_antisymm (le_of_not_gt hw) (initial.weight_nonneg i)
      simp [hzero, tsum_nonneg hnon]
  · simp [completionGain, hc, tsum_nonneg hnon]

private theorem completionPrice_strict (E : Election n m) (initial : CompletionState n m)
    {Z : Finset (Fin m)}
    (hZ : ∀ j, (phaseAt E initial j).selected ⊆ Z)
    (i : Fin n) (c : Fin m)
    (hs : Summable (fun t => (phaseAt E initial t).charge i c))
    (h0 : E.value i Z = 0) (hc : 0 < E.utility i c) :
    phaseLambda * initial.weight i ≤ ∑' t, (phaseAt E initial t).charge i c := by
  let w := fun j => (completionState E initial j).weight i
  have hdiff (j : ℕ) :
      phaseLambda * (w j - w (j + 1)) ≤ (phaseAt E initial j).charge i c := by
    let P := phaseAt E initial j
    have hval : E.value i P.selected = 0 := by
      apply le_antisymm _ (E.value_nonneg i _)
      rw [← h0]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hZ j) (fun d _ _ => E.utility_nonneg i d)
    change phaseLambda * (w j - P.next.weight i) ≤ P.charge i c
    by_cases hsc : 0 < P.scale i
    · have hw : P.next.weight i = w j := by
        simp [CompletionStep.next, phaseWeight, hsc, hval, w]
      rw [hw, sub_self, mul_zero]
      exact P.charge_nonneg i c
    · have heq : P.charge i c = phaseLambda * (w j - P.next.weight i) := by
        simp [CompletionStep.charge, CompletionStep.next, phaseUtility, phaseWeight,
          hsc, hval, hc, w, P]
        norm_num [phaseLambda]
        ring
      exact heq.ge
  have hsum (j : ℕ) :
      phaseLambda * (initial.weight i - w j) ≤
        (∑ t ∈ Finset.range j, (phaseAt E initial t).charge i c) := by
    induction j with
    | zero => simp [w, completionState]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have h := add_le_add ih (hdiff j)
      linarith
  have hlim : Filter.Tendsto (fun j => phaseLambda * (initial.weight i - w j))
      Filter.atTop (𝓝 (phaseLambda * initial.weight i)) := by
    have h := completionWeight_tendsto E initial i
    simpa only [sub_zero] using Filter.Tendsto.const_mul phaseLambda
      (Filter.Tendsto.const_sub (initial.weight i) h)
  exact le_of_tendsto_of_tendsto' hlim hs.hasSum.tendsto_sum_nat hsum

theorem exists_strictWeightedCompletion (E : Election n m) (D : Finset (Fin m))
    {K : ℝ} (hK : 0 < K) (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) :
    ∃ R : WeightedCompletion E D K ω, R.Strict := by
  classical
  let initial : CompletionState n m := ⟨D, K, ω, hK, hω⟩
  by_cases h0 : initial.total = 0
  · have hw0 (i : Fin n) : ω i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hω i)).1 h0 i (Finset.mem_univ i)
    refine ⟨{
      selected := ∅
      price := fun _ _ => 0
      subset := Finset.empty_subset _
      cost_le := by simpa [Election.costOf] using hK.le
      price_nonneg := fun _ _ => le_rfl
      price_support := fun _ _ _ => rfl
      price_ge := fun i c _ => by simp [hw0 i]
      price_cap := fun _ _ hp => (hp.ne' h0).elim
      zero_weight := fun _ => ⟨rfl, fun _ _ => rfl⟩ }, ?_⟩
    intro i c hci hv hu
    simp [hw0 i]
  have hν : 0 < initial.total :=
    lt_of_le_of_ne (completionState_total_nonneg initial) (Ne.symm h0)
  obtain ⟨t, ht⟩ := completionState_avail_stabilizes E initial
  let Z := initial.available \ (completionState E initial t).available
  have hZsub : Z ⊆ D := Finset.sdiff_subset
  have hstable (j : ℕ) :
      (completionState E initial t).available ⊆ (completionState E initial j).available := by
    by_cases hj : j ≤ t
    · exact completionState_avail_antitone E initial hj
    · have hje : j = t + (j - t) := (Nat.add_sub_of_le (le_of_not_ge hj)).symm
      have he : (completionState E initial j).available =
          (completionState E initial t).available := by rw [hje, ht]
      exact he.symm.subset
  have hZ (j : ℕ) : initial.available \ (completionState E initial j).available ⊆ Z :=
    fun c hc => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hc).1,
      fun h => (Finset.mem_sdiff.mp hc).2 (hstable j h)⟩
  have hZphase (j : ℕ) : (phaseAt E initial j).selected ⊆ Z := by
    intro c hc
    have hmem : c ∈ (completionState E initial j).available := (phaseAt E initial j).subset hc
    have hsub : (completionState E initial j).available ⊆ initial.available :=
      completionState_avail_antitone E initial (Nat.zero_le j)
    refine Finset.mem_sdiff.mpr ⟨hsub hmem, fun h => ?_⟩
    have h' : c ∈ (completionState E initial (j + 1)).available := hstable (j + 1) h
    have hout : c ∈ (completionState E initial j).available \ (phaseAt E initial j).selected := h'
    exact (Finset.mem_sdiff.mp hout).2 hc
  have hcost : E.costOf Z ≤ K := by
    have h := completionBudget_identity E initial t
    change (completionState E initial t).budget = K - E.costOf Z at h
    linarith only [h, (completionState E initial t).budget_pos]
  let Q (i : Fin n) (c : Fin m) : ℝ :=
    if c ∈ D \ Z then ∑' j, (phaseAt E initial j).charge i c else 0
  have hQ (c : Fin m) (hc : c ∈ D \ Z) :
      (∀ i, Summable (fun j => (phaseAt E initial j).charge i c)) ∧
        (∑ i, Q i c) < completionConstant * initial.total / K * E.cost c := by
    have hc' : c ∈ (completionState E initial t).available := by
      by_contra h
      exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hc).1, h⟩)
    obtain ⟨hs, hlt⟩ := completionChargeSum E initial c hν (fun j => hstable (j + 1) hc')
    exact ⟨hs, by simpa only [Q, if_pos hc] using hlt⟩
  refine ⟨{
    selected := Z
    price := Q
    subset := hZsub
    cost_le := hcost
    price_nonneg := fun i c => by
      by_cases hc : c ∈ D \ Z
      · simpa only [Q, if_pos hc] using tsum_nonneg (fun j => (phaseAt E initial j).charge_nonneg i c)
      · simp only [Q, if_neg hc, le_rfl]
    price_support := fun i c hc => by simp only [Q, if_neg hc]
    price_ge := fun i c hc => by
      simpa only [Q, if_pos hc] using completionPrice_lower E initial hZ i c ((hQ c hc).1 i)
    price_cap := fun c hc _ => (hQ c hc).2
    zero_weight := fun he => (h0 he).elim }, ?_⟩
  intro i c hc hv hu
  change c ∈ D \ Z at hc
  change phaseLambda * ω i ≤ Q i c
  simpa only [Q, if_pos hc] using completionPrice_strict E initial hZphase i c ((hQ c hc).1 i) hv hu

theorem exists_weightedCompletion (E : Election n m) (D : Finset (Fin m))
    {K : ℝ} (hK : 0 < K) (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) :
    Nonempty (WeightedCompletion E D K ω) := by
  obtain ⟨R, _⟩ := exists_strictWeightedCompletion E D hK ω hω
  exact ⟨R⟩

theorem univ_lindahl_of_feasible (E : Election n m) (α : ℝ) (h : E.feasible Finset.univ) :
    E.lindahl1 α Finset.univ := by
  have hrate : E.rate .droop = 0 := by
    simp [Election.rate, E.leastInfeasibleCost_eq_zero h]
  refine ⟨h, fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [hrate]
  · simp
  · intro i T hstrict _
    have hT : E.value i T ≤ E.value i Finset.univ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ =>
        E.utility_nonneg i c)
    exact ((not_lt_of_ge hT) hstrict).elim

private theorem four_lindahl_of_completion (E : Election n m)
    {B γ : ℝ} (hB : 0 < B) (hγ : 0 < γ)
    (hγ₅ : γ < 5) (hBcap : B < E.leastInfeasibleCost)
    (hslack : completionConstant / γ * E.leastInfeasibleCost < B)
    (R : WeightedCompletion E Finset.univ B (fun _ => 1)) (hR : R.Strict) :
    E.lindahl1 4 R.selected := by
  classical
  let W := R.selected
  let b := E.leastInfeasibleCost
  have hb : 0 < b := hB.trans hBcap
  have hn' : 0 < (n : ℝ) := by exact_mod_cast E.voters_pos
  let π (i : Fin n) (c : Fin m) : ℝ := if c ∈ W then E.cost c / b else R.price i c / γ
  have hπ (i : Fin n) (c : Fin m) : 0 ≤ π i c := by
    by_cases hc : c ∈ W
    · simp [π, hc, div_nonneg (E.cost_pos c).le hb.le]
    · simp [π, hc, div_nonneg (R.price_nonneg i c) hγ.le]
  have hrate : E.rate .droop = n / b := rfl
  refine ⟨E.feasible_of_costOf_lt_leastInfeasibleCost (R.cost_le.trans_lt hBcap), π, hπ,
    ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_congr rfl (show ∀ c ∈ W, π i c = E.cost c / b from fun c hc => by simp [π, hc]),
      ← Finset.sum_div]
    exact (div_le_one₀ hb).2 (R.cost_le.trans hBcap.le)
  · intro c hc
    change c ∈ W at hc
    rw [hrate]
    simp [π, hc, div_mul_eq_mul_div]
    ring
  · intro c hc
    change c ∉ W at hc
    rw [hrate]
    simp only [π, if_neg hc, ← Finset.sum_div]
    apply (div_le_iff₀ hγ).2
    have hν : (∑ i : Fin n, (1 : ℝ)) = n := by simp
    have hm := R.price_cap c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
      (by rwa [hν])
    rw [hν] at hm
    have hratio : completionConstant / B ≤ γ / b := by
      apply (div_le_div_iff₀ hB hb).2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hγ] at hslack
      nlinarith only [hslack]
    calc
      _ ≤ completionConstant * (n : ℝ) / B * E.cost c := hm.le
      _ = (completionConstant / B) * ((n : ℝ) * E.cost c) := by ring
      _ ≤ (γ / b) * ((n : ℝ) * E.cost c) :=
        mul_le_mul_of_nonneg_right hratio (mul_nonneg hn'.le (E.cost_pos c).le)
      _ = _ := by ring
  · intro i T hstrict himprove
    let A := T \ W
    let U := E.value i W
    let h := E.favoriteIn i W T
    have hU : 0 ≤ U := E.value_nonneg i W
    have hh : 0 ≤ h := E.favoriteIn_nonneg i W T
    have hA (c : Fin m) (hc : c ∈ A) : 0 ≤ E.utility i c ∧ E.utility i c ≤ h :=
      ⟨E.utility_nonneg i c, E.utility_le_favoriteIn i hc⟩
    have hAf (c : Fin m) (hc : c ∈ A) : c ∈ (Finset.univ : Finset (Fin m)) \ W :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, (Finset.mem_sdiff.mp hc).2⟩
    have hT : E.value i T = E.value i A + E.value i (T ∩ W) := by
      have hsub : T ∩ W ⊆ T := Finset.inter_subset_left
      have hs : T \ (T ∩ W) = A := by
        ext c
        simp [A]
      exact (show E.value i (T \ (T ∩ W)) + E.value i (T ∩ W) = E.value i T from
        Finset.sum_sdiff hsub).symm.trans (by rw [hs])
    have hTW : E.value i (T ∩ W) ≤ U :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun c _ _ =>
        E.utility_nonneg i c)
    have htotal : 3 * U + 4 * h ≤ E.value i A := by
      change 4 * (U + h) ≤ E.value i T at himprove
      linarith only [himprove, hT, hTW]
    have hQ : 5 ≤ ∑ c ∈ A, R.price i c := by
      by_cases hUp : 0 < U
      · have hsum : (5 : ℝ) / 2 * U + ((5 : ℝ) - 1) * h < ∑ c ∈ A, E.utility i c := by
          change _ < E.value i A
          linarith only [htotal, hUp]
        have hdem := completionGain_demand A hU hh hA (r := 5) (by decide) hsum
        refine hdem.trans (Finset.sum_le_sum (fun c hc => ?_))
        simpa only [one_mul] using R.price_ge i c (hAf c hc)
      · have hU0 : E.value i W = 0 := le_antisymm (le_of_not_gt hUp) hU
        have hApos : 0 < E.value i A := by
          rw [hU0] at hstrict
          linarith only [hstrict, hT, hTW, hU0]
        let S := A.filter fun c => 0 < E.utility i c
        have hS : S ⊆ A := Finset.filter_subset _ _
        have huS : E.value i S = E.value i A := by
          exact Finset.sum_subset hS (fun c hc hcn => le_antisymm
            (le_of_not_gt (fun hp => hcn (Finset.mem_filter.mpr ⟨hc, hp⟩)))
            (E.utility_nonneg i c))
        have hScap : E.value i S ≤ (S.card : ℝ) * h := by
          change (∑ c ∈ S, E.utility i c) ≤ _
          calc
            _ ≤ ∑ _c ∈ S, h := Finset.sum_le_sum (fun c hc => (hA c (hS hc)).2)
            _ = _ := by simp
        have hhpos : 0 < h := by
          by_contra! hz
          have h := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ S.card by positivity) hz
          linarith only [h, hScap, huS, hApos]
        have hcard : (4 : ℝ) ≤ S.card := by
          apply le_of_not_gt
          intro hh'
          have h := mul_lt_mul_of_pos_right hh' hhpos
          linarith only [huS, hScap, htotal, hU0, h]
        have hSprice : (∑ c ∈ S, (5 / 4 : ℝ)) ≤ ∑ c ∈ S, R.price i c := by
          apply Finset.sum_le_sum
          intro c hc
          have he := hR i c (hAf c (hS hc)) hU0 (Finset.mem_filter.mp hc).2
          simpa only [phaseLambda, mul_one] using he
        have hS5 : (5 : ℝ) ≤ ∑ c ∈ S, (5 / 4 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          linarith only [hcard]
        exact (hS5.trans hSprice).trans (Finset.sum_le_sum_of_subset_of_nonneg hS (fun c _ _ =>
          R.price_nonneg i c))
    have hhπ : (∑ c ∈ A, π i c) = (∑ c ∈ A, R.price i c) / γ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun c hc => by simp [π, (Finset.mem_sdiff.mp hc).2])
    calc
      1 < 5 / γ := (lt_div_iff₀ hγ).2 (by simpa using hγ₅)
      _ ≤ (∑ c ∈ A, R.price i c) / γ := div_le_div_of_nonneg_right hQ hγ.le
      _ = ∑ c ∈ A, π i c := hhπ.symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun c _ _ => hπ i c)

theorem exists_four_lindahl (E : Election n m) :
    ∃ W, E.lindahl1 4 W ∧ E.justifiedCore .droop 4 W := by
  by_cases hfull : E.feasible Finset.univ
  · have hL := univ_lindahl_of_feasible E (4 : ℝ) hfull
    exact ⟨Finset.univ, hL, E.justifiedCore_of_lindahl1 hL .droop⟩
  · let b := E.leastInfeasibleCost
    let γ : ℝ := (completionConstant + 5) / 2
    have hb₀ : 0 < E.budget := E.budget_pos
    have hb₁ : E.budget < b := E.budget_lt_leastInfeasibleCost hfull
    have hb : 0 < b := hb₀.trans hb₁
    have hγ : 0 < γ := by norm_num [γ, completionConstant]
    have hγ₅ : γ < 5 := by norm_num [γ, completionConstant]
    have hγ' : completionConstant / γ < 1 := (div_lt_one₀ hγ).2 (by
      norm_num [γ, completionConstant])
    have ha₀ : completionConstant / γ * b < b := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hγ' hb
    let a := max E.budget (completionConstant / γ * b)
    let B := (a + b) / 2
    have ha : a < b := max_lt hb₁ ha₀
    have ha' : 0 < a := hb₀.trans_le (le_max_left _ _)
    have hB : 0 < B := by dsimp [B]; positivity
    have hBcap : B < b := by dsimp [B]; linarith only [ha]
    have hslack : completionConstant / γ * b < B := by
      dsimp [B]
      linarith only [le_max_right E.budget (completionConstant / γ * b), ha]
    obtain ⟨R, hR⟩ := exists_strictWeightedCompletion E Finset.univ hB (fun _ => 1)
      (fun _ => zero_le_one)
    have hL := four_lindahl_of_completion E hB hγ hγ₅ hBcap hslack R hR
    exact ⟨R.selected, hL, E.justifiedCore_of_lindahl1 hL .droop⟩

end

end AdditamentPB
