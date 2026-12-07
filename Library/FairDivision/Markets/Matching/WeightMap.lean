import FairDivision.Markets.Matching.Cloning
import Mathlib.Analysis.Convex.Birkhoff

/-! The square case of the weighted swap argument and the envy-flow update. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open FairDivision.FE.Hardness

noncomputable def clip (lo hi x : ℝ) : ℝ := min hi (max lo x)

theorem clip_fixed_bounds {lo hi u d : ℝ} (hlo : lo ≤ hi)
    (h : clip lo hi (u + d) = u) : lo ≤ u ∧ u ≤ hi := by
  rw [← h]
  exact ⟨le_min hlo (le_max_left _ _), min_le_left _ _⟩

theorem clip_fixed_of_step_pos {lo hi u d : ℝ}
    (h : clip lo hi (u + d) = u) (hd : 0 < d) : u = hi := by
  have hu : u ≤ hi := h.ge.trans (min_le_left _ _)
  by_contra! hne
  have hc : u < clip lo hi (u + d) :=
    lt_min (lt_of_le_of_ne hu hne) ((lt_add_of_pos_right u hd).trans_le (le_max_right _ _))
  exact hc.ne h.symm

theorem clip_fixed_of_step_neg {lo hi u d : ℝ} (hlo : lo ≤ hi)
    (h : clip lo hi (u + d) = u) (hd : d < 0) : u = lo := by
  have hu : lo ≤ u := (clip_fixed_bounds hlo h).1
  by_contra! hne
  have hc : clip lo hi (u + d) < u :=
    (min_le_right _ _).trans_lt
      (max_lt (lt_of_le_of_ne hu hne.symm) (add_lt_of_neg_right u hd))
  exact hc.ne h

def WelfareOptimum {N : ℕ} (v z : Fin N → Fin N → ℝ) (w : Fin N → ℝ) : Prop :=
  IsMatchingFractional z ∧ ∀ y : Fin N → Fin N → ℝ, IsMatchingFractional y →
    Optimization.weightedWelfare v w y ≤ Optimization.weightedWelfare v w z

def TightMatchingDual {N : ℕ} (v z : Fin N → Fin N → ℝ)
    (w ξ p : Fin N → ℝ) : Prop :=
  Optimization.DualFeasible v w ξ p ∧
  ∀ i g, 0 < z i g → w i * v i g = ξ i + p g

def RatioSeparator {N : ℕ} (v : Fin N → Fin N → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ ∀ i j g h : Fin N,
    v i g < v i h → ρ * (v j h - v j g) < v i h - v i g

noncomputable def envyFlow {N : ℕ} (v z : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  max 0 (crossValue v z i j - crossValue v z i i)

noncomputable def envyUpdate {N : ℕ} (v z : Fin N → Fin N → ℝ) (δ : ℝ)
    (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  clip δ 1 (w i + (∑ j : Fin N, envyFlow v z i j) -
    ∑ j : Fin N, envyFlow v z j i)

def rationalRatioSeparator {N : ℕ} (v : Fin N → Fin N → ℚ) : ℚ :=
  let diff (e : Fin N × Fin N × Fin N) := v e.1 e.2.2 - v e.1 e.2.1
  let bound : ℚ := 2 + ∑ e, (|diff e| + (diff e).den)
  1 / (2 * bound ^ 2)

theorem exists_rational_ratio_separator {N : ℕ} (v : Fin N → Fin N → ℚ) :
    ∃ ρ : ℚ, RatioSeparator (fun i g => (v i g : ℝ)) (ρ : ℝ) := by
  let diff (e : Fin N × Fin N × Fin N) := v e.1 e.2.2 - v e.1 e.2.1
  let total : ℚ := ∑ e, (|diff e| + (diff e).den)
  let bound : ℚ := 2 + total
  have hterm (e : Fin N × Fin N × Fin N) : 0 ≤ |diff e| + ((diff e).den : ℚ) :=
    add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun e _ => hterm e)
  have hbound : 0 < bound := by dsimp [bound]; linarith
  have hlarge : 1 < 2 * bound ^ 2 := by
    dsimp [bound]
    nlinarith
  have hsingle (e : Fin N × Fin N × Fin N) :
      |diff e| + ((diff e).den : ℚ) ≤ bound := by
    have h := Finset.single_le_sum (s := Finset.univ) (fun a _ => hterm a) (Finset.mem_univ e)
    change _ ≤ total at h
    dsimp [bound]
    linarith
  let ρ : ℚ := rationalRatioSeparator v
  have hρ : ρ = 1 / (2 * bound ^ 2) := rfl
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  refine ⟨ρ, by exact_mod_cast hρpos, ?_, ?_⟩
  · have hρlt : ρ < 1 := by
      rw [hρ]
      exact (div_lt_iff₀ (by positivity)).mpr (by simpa using hlarge)
    exact_mod_cast hρlt
  · intro i j g h hgh
    change (v i g : ℝ) < (v i h : ℝ) at hgh
    have hi : 0 < diff (i, g, h) := by
      change 0 < v i h - v i g
      exact sub_pos.mpr (by exact_mod_cast hgh)
    have hnum : 0 < (diff (i, g, h)).num := Rat.num_pos.mpr hi
    have hnum1 : (1 : ℚ) ≤ (diff (i, g, h)).num := by exact_mod_cast (by omega : 1 ≤ (diff (i, g, h)).num)
    have hden : (0 : ℚ) < (diff (i, g, h)).den := by exact_mod_cast (diff (i, g, h)).pos
    have hdenB : ((diff (i, g, h)).den : ℚ) ≤ bound :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hsingle _)
    have hjB : diff (j, g, h) ≤ bound :=
      (le_abs_self _).trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hsingle _))
    have hhalf : ρ * bound = 1 / (2 * bound) := by rw [hρ]; field_simp
    have hdiff : ρ * diff (j, g, h) < diff (i, g, h) := calc
      _ ≤ ρ * bound := mul_le_mul_of_nonneg_left hjB hρpos.le
      _ = 1 / (2 * bound) := hhalf
      _ < 1 / bound := one_div_lt_one_div_of_lt hbound (by linarith)
      _ ≤ 1 / ((diff (i, g, h)).den : ℚ) := one_div_le_one_div_of_le hden hdenB
      _ ≤ ((diff (i, g, h)).num : ℚ) / (diff (i, g, h)).den :=
        div_le_div_of_nonneg_right hnum1 hden.le
      _ = diff (i, g, h) := Rat.num_div_den _
    change ρ * (v j h - v j g) < v i h - v i g at hdiff
    change (ρ : ℝ) * ((v j h : ℝ) - (v j g : ℝ)) < (v i h : ℝ) - (v i g : ℝ)
    exact_mod_cast hdiff

private theorem support_value_gt_of_average_gt {N : ℕ}
    (mass value : Fin N → ℝ) (hmass : ∀ g, 0 ≤ mass g)
    (hsum : ∑ g, mass g = 1) (t : ℝ) (ht : t < ∑ g, mass g * value g) :
    ∃ g, 0 < mass g ∧ t < value g := by
  by_contra! h
  have hle : (∑ g, mass g * value g) ≤ (∑ g, mass g) * t := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro g _
    rcases (hmass g).eq_or_lt with hg | hg
    · simp [← hg]
    · exact mul_le_mul_of_nonneg_left (h g hg) (hmass g)
  rw [hsum, one_mul] at hle
  exact (not_lt_of_ge hle) ht

theorem weight_ratio_of_envy {N : ℕ} (v z : Fin N → Fin N → ℝ) (ρ : ℝ)
    (w ξ p : Fin N → ℝ) (hw : ∀ i, 0 < w i) (hρ : RatioSeparator v ρ)
    (hz : IsMatchingFractional z) (hd : TightMatchingDual v z w ξ p)
    {i j : Fin N} (h : 0 < envyFlow v z i j) :
    ρ * w i < w j := by
  by_contra! hsmall
  have henvy : crossValue v z i i < crossValue v z i j := by
    simpa [envyFlow, lt_max_iff, sub_pos] using h
  obtain ⟨b, hb, hvb⟩ :=
    support_value_gt_of_average_gt (z j) (v i) (hz.1 j) (hz.2.1 j)
      (crossValue v z i i) henvy
  have hneg : -(v i b) < ∑ g, z i g * -(v i g) := by
    simpa [mul_neg, Finset.sum_neg_distrib, crossValue] using neg_lt_neg hvb
  obtain ⟨a, ha, hva⟩ :=
    support_value_gt_of_average_gt (z i) (fun g => -(v i g)) (hz.1 i) (hz.2.1 i)
      (-(v i b)) hneg
  have hdelta : v i a < v i b := by linarith
  have hswap : w i * (v i b - v i a) ≤ w j * (v j b - v j a) := by
    have hia := hd.2 i a ha
    have hjb := hd.2 j b hb
    have hib := hd.1 i b
    have hja := hd.1 j a
    linarith only [hia, hjb, hib, hja]
  have hjpos : 0 < v j b - v j a := by
    by_contra! hj
    exact (not_lt_of_ge
      (hswap.trans (mul_nonpos_of_nonneg_of_nonpos (hw j).le hj)))
      (mul_pos (hw i) (sub_pos.mpr hdelta))
  have hsep := hρ.2.2 i j a b hdelta
  have hcontr := mul_lt_mul_of_pos_left hsep (hw i)
  have hmul := mul_le_mul_of_nonneg_right hsmall hjpos.le
  linarith only [hswap, hcontr, hmul]

private theorem price_value_increases_of_envy {N : ℕ}
    (v z : Fin N → Fin N → ℝ) (w ξ p : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (hz : IsMatchingFractional z)
    (hd : TightMatchingDual v z w ξ p) {i j : Fin N} (h : 0 < envyFlow v z i j) :
    (∑ g, z i g * p g) < ∑ g, z j g * p g := by
  have henvy : crossValue v z i i < crossValue v z i j := by
    simpa [envyFlow, lt_max_iff, sub_pos] using h
  have cross (k : Fin N) :
      w i * crossValue v z i k = ∑ g, z k g * (w i * v i g) := by
    rw [crossValue, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  have price (k : Fin N) :
      (∑ g, z k g * (ξ i + p g)) = ξ i + ∑ g, z k g * p g := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hz.2.1, one_mul]
  have hj : w i * crossValue v z i j ≤ ξ i + ∑ g, z j g * p g := by
    rw [cross, ← price]
    exact Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hd.1 i g) (hz.1 j g))
  have hi : w i * crossValue v z i i = ξ i + ∑ g, z i g * p g := by
    rw [cross, ← price]
    apply Finset.sum_congr rfl
    intro g _
    rcases (hz.1 i g).eq_or_lt with h0 | hp
    · simp [← h0]
    · rw [hd.2 i g hp]
  linarith only [hi, hj, mul_lt_mul_of_pos_left henvy (hw i)]

theorem fair_and_optimal_of_envy_fixed {N : ℕ} (v z : Fin N → Fin N → ℝ)
    (ρ δ : ℝ) (w ξ p : Fin N → ℝ) (hρ : RatioSeparator v ρ)
    (hδ : 0 < δ) (hfloor : δ < ρ ^ N)
    (hz : IsMatchingFractional z) (hd : TightMatchingDual v z w ξ p)
    (hw : envyUpdate v z δ w = w) :
    IsDivisibleEF v z ∧ IsMatchingPO v z := by
  classical
  let f := envyFlow v z
  let out (i : Fin N) := ∑ j, f i j
  let into (i : Fin N) := ∑ j, f j i
  let pval (i : Fin N) := ∑ g, z i g * p g
  let below (i : Fin N) := Finset.univ.filter (fun j => pval j ≤ pval i)
  let rank (i : Fin N) := (below i).card
  have flow_nonneg (i j : Fin N) : 0 ≤ f i j := le_max_left _ _
  have pow_bound {a b : ℕ} (hab : a ≤ b) : ρ ^ b ≤ ρ ^ a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hρ.1.le _) (pow_le_one₀ hρ.1.le hρ.2.1.le)
  have hδ1 : δ ≤ 1 := hfloor.le.trans (pow_le_one₀ hρ.1.le hρ.2.1.le)
  have hfix (i : Fin N) : clip δ 1 (w i + (out i - into i)) = w i := by
    simpa only [envyUpdate, ← add_sub_assoc] using congrFun hw i
  have wpos (i : Fin N) : 0 < w i := hδ.trans_le (clip_fixed_bounds hδ1 (hfix i)).1
  have edge_price {i j : Fin N} (h : 0 < f i j) : pval i < pval j :=
    price_value_increases_of_envy v z w ξ p wpos hz hd h
  have edge_rank {i j : Fin N} (h : 0 < f i j) : rank i < rank j := by
    have hlt := edge_price h
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        ((Finset.mem_filter.mp hk).2).trans hlt.le⟩
    · intro heq
      have hj : j ∈ below j := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
      rw [← heq] at hj
      exact hlt.not_ge (Finset.mem_filter.mp hj).2
  have rank_le (i : Fin N) : rank i ≤ N := by
    simpa [rank] using Finset.card_le_card (Finset.filter_subset (fun j => pval j ≤ pval i) Finset.univ)
  have edge_ratio {i j : Fin N} (h : 0 < f i j) : ρ * w i < w j :=
    weight_ratio_of_envy v z ρ w ξ p wpos hρ hz hd h
  have lower (k : ℕ) :
      ∀ i : Fin N, rank i = k → (∃ j, 0 < f i j) → ρ ^ rank i ≤ w i := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi hout
      by_cases hin : ∃ j, 0 < f j i
      · obtain ⟨j, hji⟩ := hin
        have hrank := edge_rank hji
        have hj := ih (rank j) (hrank.trans_eq hi) j rfl ⟨i, hji⟩
        calc
          ρ ^ rank i ≤ ρ ^ (rank j + 1) := pow_bound (by omega)
          _ = ρ * ρ ^ rank j := by rw [pow_succ, mul_comm]
          _ ≤ ρ * w j := mul_le_mul_of_nonneg_left hj hρ.1.le
          _ ≤ w i := (edge_ratio hji).le
      · obtain ⟨j, hji⟩ := hout
        have hrow : 0 < out i :=
          Finset.sum_pos' (fun a _ => flow_nonneg i a) ⟨j, Finset.mem_univ j, hji⟩
        have hcol : into i = 0 := by
          have he (a : Fin N) : f a i = 0 :=
            le_antisymm (not_lt.mp (fun h => hin ⟨a, h⟩)) (flow_nonneg a i)
          simp [into, he]
        have hw1 : w i = 1 := clip_fixed_of_step_pos (hfix i) (by linarith)
        rw [hw1]
        exact pow_le_one₀ hρ.1.le hρ.2.1.le
  have noedge (i j : Fin N) : ¬ 0 < f i j := by
    intro hij
    let receiving : Finset (Fin N) := Finset.univ.filter (fun a => ∃ b, 0 < f b a)
    have hmem : j ∈ receiving := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hij⟩⟩
    obtain ⟨sink, hsink, hmax⟩ := Finset.exists_max_image receiving pval ⟨j, hmem⟩
    obtain ⟨pred, hedge⟩ := (Finset.mem_filter.mp hsink).2
    have hrow : out sink = 0 := by
      have he (a : Fin N) : f sink a = 0 := by
        apply le_antisymm _ (flow_nonneg _ _)
        by_contra! hh
        have hmem' : a ∈ receiving := Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, ⟨sink, hh⟩⟩
        exact (edge_price hh).not_ge (hmax a hmem')
      simp [out, he]
    have hcol : 0 < into sink :=
      Finset.sum_pos' (fun a _ => flow_nonneg a sink) ⟨pred, Finset.mem_univ pred, hedge⟩
    have hws : w sink = δ := clip_fixed_of_step_neg hδ1 (hfix sink) (by linarith)
    have hr := edge_rank hedge
    have hle : rank pred + 1 ≤ N := (Nat.succ_le_of_lt hr).trans (rank_le sink)
    have hw := lower (rank pred) pred rfl ⟨sink, hedge⟩
    have hgood : ρ ^ N < w sink := calc
      _ ≤ ρ ^ (rank pred + 1) := pow_bound hle
      _ = ρ * ρ ^ rank pred := by rw [pow_succ, mul_comm]
      _ ≤ ρ * w pred := mul_le_mul_of_nonneg_left hw hρ.1.le
      _ < w sink := edge_ratio hedge
    linarith
  constructor
  · intro i j
    by_contra! h
    exact noedge i j ((sub_pos.mpr h).trans_le (le_max_right _ _))
  · have hpo := divisiblePO_of_supported v w ξ p z ((matching_iff_equal_mass z).mp hz)
      wpos hd.1 (fun i g h => hd.2 i g (lt_of_le_of_ne (hz.1 i g) h.symm))
    refine ⟨hz, fun y hy h => ?_⟩
    exact hpo y ((matching_iff_equal_mass y).mp hy) h

end FairDivision.FE.MixedManna.DivisibleMembership
