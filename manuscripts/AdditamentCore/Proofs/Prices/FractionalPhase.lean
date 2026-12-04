import Analysis.CompactConvexProjection
import Voting.ParticipatoryBudgeting.Model
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Fractional calibration and multilinear rounding from Section 4.2, including the
extension to negative scales for the strict completion construction. -/

open scoped BigOperators Topology
open Filter Set

namespace AdditamentPB

noncomputable section

variable {n m : ℕ}

def phaseRho : ℝ := 57 / 197

def phaseTau : ℝ := 5 / 2

def phaseLambda : ℝ := 5 / 4

def scaleMultiplier (s : ℝ) : ℝ := 1 - (phaseLambda - 1) * s

def phaseUtility (strict : Bool) (u s : ℝ) : ℝ :=
  if 0 < s then 1 - Real.exp (-u / s)
  else if 0 < u then if strict then scaleMultiplier s else 1 else 0

def phaseLowerBound (strict : Bool) : ℝ := if strict then -1 else 0

def phaseWeight (strict : Bool) (ω U s : ℝ) : ℝ :=
  if 0 < s then ω * Real.exp (-U / s)
  else if strict && decide (U = 0) then ω * (1 - scaleMultiplier s / phaseLambda)
  else 0

structure FractionalPhase (E : Election n m) (D : Finset (Fin m)) (A : ℝ)
    (ω : Fin n → ℝ) (strict : Bool) where
  x : Fin m → ℝ
  scale : Fin n → ℝ
  x_bounds : ∀ c, 0 ≤ x c ∧ x c ≤ 1
  x_support : ∀ c ∉ D, x c = 0
  x_cost : ∑ c ∈ D, E.cost c * x c = A
  scale_lower : ∀ i, phaseLowerBound strict ≤ scale i
  calibrate : ∀ i, phaseLowerBound strict < scale i →
    (∑ c ∈ D, x c * phaseUtility strict (E.utility i c) (scale i)) = phaseTau
  calibration_upper : ∀ i,
    (∑ c ∈ D, x c * phaseUtility strict (E.utility i c) (scale i)) ≤ phaseTau
  load : ∀ c ∈ D, x c < 1 →
    (∑ i, ω i * phaseUtility strict (E.utility i c) (scale i)) ≤
      (∑ i, ω i) * phaseTau / A * E.cost c

private theorem continuous_phaseUtility (strict : Bool) {u : ℝ} (hu : 0 ≤ u) :
    Continuous (phaseUtility strict u) := by
  by_cases hu0 : u = 0
  · subst u
    have he : phaseUtility strict 0 = fun _ => 0 := by
      funext s
      by_cases hs : 0 < s <;> simp [phaseUtility, hs]
    rw [he]
    exact continuous_const
  have hu' := lt_of_le_of_ne hu (Ne.symm hu0)
  rw [continuous_iff_continuousAt]
  intro s
  let left (r : ℝ) : ℝ := if strict then scaleMultiplier r else 1
  have hc : Continuous left := by
    cases strict <;> simp only [left, Bool.false_eq_true, Bool.true_eq, if_false, if_true]
    · exact continuous_const
    · unfold scaleMultiplier
      fun_prop
  by_cases hs : s = 0
  · subst s
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · exact hc.continuousWithinAt.congr
        (fun r ht => by
          have hr : r < 0 := ht
          simp [left, phaseUtility, not_lt_of_ge hr.le, hu'])
        (by simp [left, phaseUtility, hu'])
    · have hdiv : Tendsto (fun r : ℝ => -(u / r)) (𝓝[>] 0) atBot := by
        simpa only [div_eq_mul_inv, Function.comp_def] using
          tendsto_neg_atTop_atBot.comp
            ((tendsto_const_mul_atTop_of_pos hu').mpr tendsto_inv_nhdsGT_zero)
      have hexp := Real.tendsto_exp_atBot.comp hdiv
      have hlim : Tendsto (fun r : ℝ => 1 - Real.exp (-(u / r))) (𝓝[>] 0) (𝓝 1) := by
        simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub hexp
      have heq : phaseUtility strict u 0 = 1 := by
        cases strict <;> simp [phaseUtility, hu', scaleMultiplier]
      rw [ContinuousWithinAt, heq]
      exact hlim.congr' (by
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
        simp [phaseUtility, (show 0 < r from hr), neg_div])
  · rcases lt_or_gt_of_ne hs with hn | hp
    · apply hc.continuousAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hn] with r hr
      simp [left, phaseUtility, hu', not_lt_of_ge (le_of_lt (show r < 0 from hr))]
    · have hcont : ContinuousAt (fun r : ℝ => 1 - Real.exp (-u / r)) s := by fun_prop
      apply hcont.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hp] with r hr
      simp [phaseUtility, (show 0 < r from hr)]

theorem exists_fractionalPhase (E : Election n m) (D : Finset (Fin m))
    {A : ℝ} (hA : 0 < A) (hAD : A ≤ E.costOf D)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (strict : Bool) :
    Nonempty (FractionalPhase E D A ω strict) := by
  classical
  let I := Fin m ⊕ Fin n
  let low := phaseLowerBound strict
  have hl : low ≤ 0 := by cases strict <;> norm_num [low, phaseLowerBound]
  let high (i : Fin n) := 1 + E.value i D / phaseTau
  have htau : 0 < phaseTau := by norm_num [phaseTau]
  have hhigh (i : Fin n) : 0 < high i := by
    dsimp [high]
    have hu := E.value_nonneg i D
    positivity
  let upper (c : Fin m) : ℝ := if c ∈ D then 1 else 0
  let box : I → Set ℝ := Sum.elim (fun c => Icc 0 (upper c)) (fun i => Icc low (high i))
  let costFn : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => ∑ c ∈ D, E.cost c * y (.inl c)
      map_add' := fun x y => by
        simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        change (∑ c ∈ D, E.cost c * (r * y (.inl c))) =
          r * ∑ c ∈ D, E.cost c * y (.inl c)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring }
  let K : Set (I → ℝ) := (Set.univ.pi box) ∩ costFn ⁻¹' {A}
  have hK_comp : IsCompact K := by
    have hb : IsCompact (Set.univ.pi box) := isCompact_univ_pi fun j => by
      cases j <;> exact isCompact_Icc
    have hcont : Continuous costFn := by
      change Continuous (fun y : I → ℝ => ∑ c ∈ D, E.cost c * y (.inl c))
      fun_prop
    exact hb.inter_right (isClosed_singleton.preimage hcont)
  have hK_conv : Convex ℝ K := by
    refine (convex_pi (fun j _ => ?_)).inter ((convex_singleton A).linear_preimage costFn)
    cases j <;> apply convex_Icc
  have hD : 0 < E.costOf D := hA.trans_le hAD
  have hK_ne : K.Nonempty := by
    let y : I → ℝ := Sum.elim (fun c => if c ∈ D then A / E.costOf D else 0) (fun _ => 0)
    refine ⟨y, ?_, ?_⟩
    · intro j _
      cases j with
      | inl c =>
        by_cases hc : c ∈ D
        · exact ⟨by simp [box, y, hc, div_nonneg hA.le hD.le],
            by simpa [box, y, upper, hc] using (div_le_one₀ hD).2 hAD⟩
        · simp [box, y, upper, hc]
      | inr i => exact ⟨hl, (hhigh i).le⟩
    · change (∑ c ∈ D, E.cost c * (if c ∈ D then A / E.costOf D else 0)) = A
      rw [show (∑ c ∈ D, E.cost c * (if c ∈ D then A / E.costOf D else 0)) =
        ∑ c ∈ D, E.cost c * (A / E.costOf D) by
          exact Finset.sum_congr rfl (fun c hc => by rw [if_pos hc])]
      rw [← Finset.sum_mul]
      change E.costOf D * (A / E.costOf D) = A
      field_simp
  let zi (y : I → ℝ) (i : Fin n) :=
    ∑ c ∈ D, y (.inl c) * phaseUtility strict (E.utility i c) (y (.inr i))
  let load (y : I → ℝ) (c : Fin m) :=
    ∑ i, ω i * phaseUtility strict (E.utility i c) (y (.inr i))
  let Γ (y : I → ℝ) : I → ℝ := Sum.elim (load y) (fun i => zi y i - phaseTau)
  have hΓ : Continuous Γ := by
    apply continuous_pi
    intro j
    cases j with
    | inl c =>
      change Continuous (fun y : I → ℝ => ∑ i, ω i *
        phaseUtility strict (E.utility i c) (y (.inr i)))
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_phaseUtility strict (E.utility_nonneg i c)).comp
          (continuous_apply (Sum.inr i : I)))
    | inr i =>
      change Continuous (fun y : I → ℝ => zi y i - phaseTau)
      apply Continuous.sub _ continuous_const
      exact continuous_finsetSum _ fun c _ => (continuous_apply (Sum.inl c : I)).mul
        ((continuous_phaseUtility strict (E.utility_nonneg i c)).comp (continuous_apply (Sum.inr i : I)))
  obtain ⟨y, hy, hopt⟩ :=
    CompactConvex.exists_sum_mul_sub_nonpos hK_comp hK_ne hK_conv hΓ.continuousOn
  let x (c : Fin m) := y (.inl c)
  let s (i : Fin n) := y (.inr i)
  have hx (c : Fin m) : 0 ≤ x c ∧ x c ≤ upper c := hy.1 (.inl c) (mem_univ _)
  have hs (i : Fin n) : low ≤ s i ∧ s i ≤ high i := hy.1 (.inr i) (mem_univ _)
  have hupper (c : Fin m) : upper c ≤ 1 := by
    dsimp [upper]
    split <;> norm_num
  have hx₁ (c : Fin m) : x c ≤ 1 := (hx c).2.trans (hupper c)
  have hscale (i : Fin n) (r : ℝ) (hr : r ∈ Icc low (high i)) :
      (zi y i - phaseTau) * (r - s i) ≤ 0 := by
    let y' := Function.update y (.inr i) r
    have hy' : y' ∈ K := by
      refine ⟨?_, ?_⟩
      · intro j _
        by_cases hj : j = .inr i
        · subst j
          simpa [y', box] using hr
        · simpa [y', Function.update_of_ne hj] using hy.1 j (mem_univ _)
      · simpa [costFn, y'] using hy.2
    have h := hopt y' hy'
    rw [Finset.sum_eq_single (.inr i)] at h
    · simpa [Γ, y', s] using h
    · intro j _ hj
      simp [y', Function.update_of_ne hj]
    · simp
  have hsat (i : Fin n) : s i < high i := by
    by_contra! h
    have he : s i = high i := le_antisymm (hs i).2 h
    have hz : zi y i ≤ E.value i D / high i := by
      have hp (c : Fin m) :
          phaseUtility strict (E.utility i c) (high i) ≤ E.utility i c / high i := by
        unfold phaseUtility
        rw [if_pos (hhigh i)]
        have h := Real.add_one_le_exp (- E.utility i c / high i)
        rw [neg_div] at h ⊢
        linarith
      have he₀ : 0 < high i := hhigh i
      change (∑ c ∈ D, x c * phaseUtility strict (E.utility i c) (s i)) ≤
        E.value i D / high i
      rw [he]
      change _ ≤ (∑ c ∈ D, E.utility i c) / high i
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro c hc
      have hu : 0 ≤ E.utility i c / high i := div_nonneg (E.utility_nonneg i c) he₀.le
      calc
        x c * phaseUtility strict (E.utility i c) (high i) ≤ x c * (E.utility i c / high i) :=
          mul_le_mul_of_nonneg_left (hp c) (hx c).1
        _ ≤ E.utility i c / high i := by simpa using mul_le_mul_of_nonneg_right (hx₁ c) hu
    have hstrict : E.value i D / high i < phaseTau := by
      apply (div_lt_iff₀ (hhigh i)).2
      dsimp only [high]
      rw [mul_add, mul_one, mul_div_cancel₀ _ htau.ne']
      linarith
    have hpos : 0 < (zi y i - phaseTau) * (low - s i) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr (hz.trans_lt hstrict))
        (sub_neg.mpr (hl.trans_lt (show 0 < s i by rw [he]; exact hhigh i)))
    exact (not_lt_of_ge (hscale i low ⟨le_rfl, hl.trans (hhigh i).le⟩)) hpos
  have hzle (i : Fin n) : zi y i ≤ phaseTau := by
    have h := hscale i (high i) ⟨hl.trans (hhigh i).le, le_rfl⟩
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h (sub_pos.mpr (hsat i)))
  have hzge (i : Fin n) (hi : low < s i) : phaseTau ≤ zi y i := by
    have h := hscale i low ⟨le_rfl, hl.trans (hhigh i).le⟩
    have hp := nonneg_of_mul_nonpos_left h (sub_neg.mpr hi)
    linarith
  refine ⟨{
    x := x
    scale := s
    x_bounds := fun c => ⟨(hx c).1, hx₁ c⟩
    x_support := fun c hc => le_antisymm (by simpa [upper, hc] using (hx c).2) (hx c).1
    x_cost := hy.2
    scale_lower := fun i => (hs i).1
    calibrate := fun i hi => le_antisymm (hzle i) (hzge i hi)
    calibration_upper := hzle
    load := ?_ }⟩
  intro c hc hxc
  have hdensity (d : Fin m) (hd : d ∈ D) (hxd : 0 < x d) :
      load y c / E.cost c ≤ load y d / E.cost d := by
    by_cases he : c = d
    · simp [he]
    let ε := min ((1 - x c) * E.cost c) (x d * E.cost d)
    have hε : 0 < ε := lt_min (mul_pos (sub_pos.mpr hxc) (E.cost_pos c))
      (mul_pos hxd (E.cost_pos d))
    have hcd : (Sum.inl c : I) ≠ .inl d := fun h => he (Sum.inl.inj h)
    let δ : I → ℝ := fun j => (if j = Sum.inl c then ε / E.cost c else 0) +
      (if j = Sum.inl d then -(ε / E.cost d) else 0)
    let y' := y + δ
    have hu' : (Set.univ.pi box) y' := by
      intro j _
      rcases j with j | j
      · by_cases hjc : j = c
        · subst j
          have hu : ε / E.cost c ≤ 1 - x c :=
            (div_le_iff₀ (E.cost_pos c)).2 (min_le_left _ _)
          change 0 ≤ x c + δ (.inl c) ∧ x c + δ (.inl c) ≤ upper c
          simp only [δ, if_pos rfl, if_neg hcd, add_zero, upper, if_pos hc, ite_true]
          exact ⟨add_nonneg (hx c).1 (div_nonneg hε.le (E.cost_pos c).le), by linarith⟩
        · by_cases hjd : j = d
          · subst j
            have hut : ε / E.cost d ≤ x d :=
              (div_le_iff₀ (E.cost_pos d)).2 (min_le_right _ _)
            change 0 ≤ x d + δ (.inl d) ∧ x d + δ (.inl d) ≤ upper d
            simp only [δ, if_neg hcd.symm, if_pos rfl, zero_add, ite_true]
            exact ⟨by linarith, by
              have hh := div_nonneg hε.le (E.cost_pos d).le
              linarith [(hx d).2]⟩
          · have h₁ : (Sum.inl j : I) ≠ .inl c := fun e => hjc (Sum.inl.inj e)
            have h₂ : (Sum.inl j : I) ≠ .inl d := fun e => hjd (Sum.inl.inj e)
            simpa [y', δ, h₁, h₂] using hy.1 (.inl j) (mem_univ _)
      · simpa [y', δ] using hy.1 (.inr j) (mem_univ _)
    have hδ : (∑ j ∈ D, E.cost j * δ (.inl j)) = 0 := by
      have hinj (a b : Fin m) : ((Sum.inl a : I) = Sum.inl b) ↔ a = b :=
        ⟨Sum.inl.inj, congrArg Sum.inl⟩
      simp only [δ, hinj, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq', if_pos hc, Finset.sum_ite_eq', if_pos hd]
      simp [mul_div_cancel₀ _ (E.cost_pos c).ne', mul_div_cancel₀ _ (E.cost_pos d).ne']
    have hcost : costFn y' = A := by
      rw [show y' = y + δ by rfl, map_add]
      change costFn y + (∑ j ∈ D, E.cost j * δ (.inl j)) = A
      have hvalue : costFn y = A := hy.2
      rw [hvalue, hδ, add_zero]
    have hop := hopt y' ⟨hu', hcost⟩
    simp only [y', Pi.add_apply, add_sub_cancel_left] at hop
    simp only [δ, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib] at hop
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hop
    change load y c * (ε / E.cost c) + load y d * -(ε / E.cost d) ≤ 0 at hop
    have hm : ε * (load y c / E.cost c - load y d / E.cost d) ≤ 0 := by
      convert hop using 1
      ring
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hm hε)
  have hweighted :
      (∑ d ∈ D, (E.cost d * x d) * (load y c / E.cost c)) ≤
        ∑ d ∈ D, x d * load y d := by
    apply Finset.sum_le_sum
    intro d hd
    by_cases hxd : 0 < x d
    · calc
        _ ≤ (E.cost d * x d) * (load y d / E.cost d) :=
          mul_le_mul_of_nonneg_left (hdensity d hd hxd) (mul_nonneg (E.cost_pos d).le (hx d).1)
        _ = x d * (E.cost d * (load y d / E.cost d)) := by ring
        _ = x d * load y d := by rw [mul_div_cancel₀ _ (E.cost_pos d).ne']
    · simp [show x d = 0 from le_antisymm (le_of_not_gt hxd) (hx d).1]
  have hxCost : (∑ d ∈ D, E.cost d * x d) = A := hy.2
  rw [← Finset.sum_mul, hxCost] at hweighted
  have hswap : (∑ d ∈ D, x d * load y d) = ∑ i, ω i * zi y i := by
    simp only [load, zi, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hswap] at hweighted
  have hload : A * (load y c / E.cost c) ≤ (∑ i, ω i) * phaseTau := by
    refine hweighted.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hzle i) (hω i))
  have hrate : load y c / E.cost c ≤ (∑ i, ω i) * phaseTau / A :=
    (le_div_iff₀ hA).2 (by simpa only [mul_comm] using hload)
  exact (div_le_iff₀ (E.cost_pos c)).1 hrate


theorem phaseRho_exp_bound : Real.exp (-phaseTau) < 2 * phaseRho / 7 := by
  have h := Real.sum_le_exp_of_nonneg (x := (5 / 2 : ℝ)) (by norm_num) 8
  have hsum : (∑ j ∈ Finset.range 8, (5 / 2 : ℝ) ^ j / j.factorial) =
      (1565159 / 129024 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  rw [phaseTau, phaseRho, Real.exp_neg]
  rw [← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  norm_num at h ⊢
  linarith

private theorem round_coordinates {ι : Type*} [DecidableEq ι] (D : Finset ι)
    (H : (ι → ℝ) → ℝ)
    (hlinear : ∀ y c, c ∈ D → H y =
      (1 - y c) * H (Function.update y c 0) + y c * H (Function.update y c 1))
    (y : ι → ℝ) (hy : ∀ c ∈ D, 0 ≤ y c ∧ y c ≤ 1) :
    ∃ z, (∀ c ∈ D, z c = 0 ∨ z c = 1) ∧ (∀ c ∈ D, y c = 1 → z c = 1) ∧
      (∀ c ∉ D, z c = y c) ∧ H z ≤ H y := by
  classical
  induction D using Finset.induction_on generalizing y with
  | empty => exact ⟨y, by simp, by simp, fun _ _ => rfl, le_rfl⟩
  | @insert c D hc ih =>
    have hcin : c ∈ insert c D := Finset.mem_insert_self c D
    have hstep : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ (y c = 1 → u = 1) ∧
        H (Function.update y c u) ≤ H y := by
      by_cases h1 : y c = 1
      · exact ⟨1, Or.inr rfl, fun _ => rfl, by simpa [← h1]⟩
      by_cases h0 : H (Function.update y c 0) ≤ H y
      · exact ⟨0, Or.inl rfl, fun e => (h1 e).elim, h0⟩
      · refine ⟨1, Or.inr rfl, fun _ => rfl, ?_⟩
        have he := hlinear y c hcin
        have hw := hy c hcin
        by_contra! h
        have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne hw.2 h1))
          (sub_pos.mpr (lt_of_not_ge h0))
        have hn := mul_nonneg hw.1 (sub_nonneg.mpr h.le)
        nlinarith only [he, hp, hn]
    obtain ⟨u, hu, hu1, huH⟩ := hstep
    let y' := Function.update y c u
    obtain ⟨z, hround, hkeep, hstay, hz⟩ := ih
      (fun x d hd => hlinear x d (Finset.mem_insert_of_mem hd)) y' (fun d hd => by
        have hdc : d ≠ c := fun e => hc (e ▸ hd)
        simpa [y', Function.update_of_ne hdc] using hy d (Finset.mem_insert_of_mem hd))
    have hzc : z c = u := by simpa [y'] using hstay c hc
    refine ⟨z, ?_, ?_, ?_, hz.trans huH⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · simpa only [hzc] using hu
      · exact hround d hd
    · intro d hd h
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hzc.trans (hu1 h)
      · have hdc : d ≠ c := fun e => hc (e ▸ hd)
        apply hkeep d hd
        simpa [y', Function.update_of_ne hdc] using h
    · intro d hd
      have hdc : d ≠ c := fun e => hd (e ▸ hcin)
      have hdD : d ∉ D := fun e => hd (Finset.mem_insert_of_mem e)
      exact (hstay d hdD).trans (Function.update_of_ne hdc u y)

private theorem weighted_product_affine {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (v y : ι → ℝ) {c : ι} (hc : c ∈ D) :
    (∏ d ∈ D, (1 - y d * v d)) =
      (1 - y c) * (∏ d ∈ D, (1 - Function.update y c 0 d * v d)) +
        y c * (∏ d ∈ D, (1 - Function.update y c 1 d * v d)) := by
  have herase (u : ℝ) : (∏ d ∈ D.erase c, (1 - Function.update y c u d * v d)) =
      ∏ d ∈ D.erase c, (1 - y d * v d) := by
    exact Finset.prod_congr rfl (fun d hd => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)])
  rw [← Finset.prod_erase_mul D (fun d => 1 - y d * v d) hc,
    ← Finset.prod_erase_mul D (fun d => 1 - Function.update y c 0 d * v d) hc,
    ← Finset.prod_erase_mul D (fun d => 1 - Function.update y c 1 d * v d) hc]
  rw [herase, herase]
  simp only [Function.update_self]
  ring

private theorem prod_one_sub_le_exp_sum {ι : Type*} (D : Finset ι) (f : ι → ℝ)
    (hf : ∀ c ∈ D, f c ≤ 1) :
    (∏ c ∈ D, (1 - f c)) ≤ Real.exp (-(∑ c ∈ D, f c)) := by
  classical
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro c hc
    exact sub_nonneg.mpr (hf c hc)
  · intro c _
    linarith [Real.add_one_le_exp (-f c)]

theorem phase_round (E : Election n m) (D : Finset (Fin m)) {K : ℝ}
    (hK : 0 < K) (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i)
    (hν : 0 < ∑ i, ω i) (strict : Bool)
    (F : FractionalPhase E D (5 * K / 7) ω strict) :
    ∃ O : Finset (Fin m),
      O ⊆ D ∧ (∀ c ∈ D, F.x c = 1 → c ∈ O) ∧ E.costOf O < K ∧
      (∀ i, 0 ≤ phaseWeight strict (ω i) (E.value i O) (F.scale i) ∧
        phaseWeight strict (ω i) (E.value i O) (F.scale i) ≤ ω i) ∧
      (∑ i, phaseWeight strict (ω i) (E.value i O) (F.scale i)) / (K - E.costOf O) <
        phaseRho * (∑ i, ω i) / K ∧
      ∀ c ∈ D \ O,
        (∑ i, ω i * phaseUtility strict (E.utility i c) (F.scale i)) ≤
          (7 * (∑ i, ω i) / (2 * K)) * E.cost c := by
  classical
  let ν : ℝ := ∑ i, ω i
  let a (i : Fin n) := scaleMultiplier (F.scale i)
  let α (i : Fin n) : ℝ :=
    if 0 < F.scale i then ω i
    else if strict then ω i * (1 - a i / phaseLambda) else 0
  let v (i : Fin n) (c : Fin m) : ℝ :=
    if 0 < F.scale i then phaseUtility strict (E.utility i c) (F.scale i)
    else if 0 < E.utility i c then 1 else 0
  have hLambda : 0 < phaseLambda := by norm_num [phaseLambda]
  have hτ : 0 < phaseTau := by norm_num [phaseTau]
  have hρ : 0 < phaseRho := by norm_num [phaseRho]
  have hν' : 0 < ν := hν
  have hscale (i : Fin n) (hs : F.scale i ≤ 0) (ht : strict = true) :
      1 ≤ a i ∧ a i ≤ phaseLambda := by
    have hlo := F.scale_lower i
    have hlo' : phaseLowerBound strict = -1 := by simp [ht, phaseLowerBound]
    rw [hlo'] at hlo
    norm_num [a, scaleMultiplier, phaseLambda] at hlo ⊢
    constructor <;> linarith
  have hα (i : Fin n) : 0 ≤ α i ∧ α i ≤ ω i := by
    by_cases h : 0 < F.scale i
    · simp [α, h, hω i]
    · by_cases ht : strict = true
      · have ha := hscale i (le_of_not_gt h) ht
        have hratio : 0 ≤ a i / phaseLambda ∧ a i / phaseLambda ≤ 1 :=
          ⟨div_nonneg (zero_le_one.trans ha.1) hLambda.le, (div_le_one₀ hLambda).2 ha.2⟩
        simp only [α, if_neg h, if_pos ht]
        exact ⟨mul_nonneg (hω i) (sub_nonneg.mpr hratio.2), by
          simpa using mul_le_mul_of_nonneg_left (show 1 - a i / phaseLambda ≤ 1 by
            linarith only [hratio.1]) (hω i)⟩
      · simp [α, h, ht, hω i]
  have hv (i : Fin n) (c : Fin m) : 0 ≤ v i c ∧ v i c ≤ 1 := by
    by_cases hs : 0 < F.scale i
    · simp only [v, phaseUtility, if_pos hs]
      have he : Real.exp (- E.utility i c / F.scale i) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (E.utility_nonneg i c)) hs.le)
      have hp := Real.exp_pos (- E.utility i c / F.scale i)
      constructor <;> linarith
    · by_cases hu : 0 < E.utility i c <;> simp [v, hs, hu]
  let term (y : Fin m → ℝ) (i : Fin n) : ℝ := α i * ∏ c ∈ D, (1 - y c * v i c)
  let H (y : Fin m → ℝ) : ℝ :=
    (∑ i, term y i) + phaseRho * ν / K * (∑ c ∈ D, E.cost c * y c)
  have hguess (i : Fin n) : term F.x i ≤ ω i * Real.exp (-phaseTau) := by
    have hprod := prod_one_sub_le_exp_sum D (fun c => F.x c * v i c)
      (fun c _ => calc
        F.x c * v i c ≤ (1 : ℝ) * 1 :=
          mul_le_mul (F.x_bounds c).2 (hv i c).2 (hv i c).1 (by norm_num)
        _ = 1 := one_mul _)
    by_cases hs : 0 < F.scale i
    · have hlo : phaseLowerBound strict ≤ 0 := by cases strict <;> norm_num [phaseLowerBound]
      have hsum := F.calibrate i (hlo.trans_lt hs)
      simp only [v, if_pos hs, hsum] at hprod
      simpa [term, α, v, hs] using mul_le_mul_of_nonneg_left hprod (hω i)
    · by_cases ht : strict = true
      · have ha := hscale i (le_of_not_gt hs) ht
        have hs₀ : -1 ≤ F.scale i := by simpa [ht, phaseLowerBound] using F.scale_lower i
        rcases eq_or_lt_of_le hs₀ with he | he
        · have ha' : a i = phaseLambda := by
            norm_num [a, ← he, scaleMultiplier, phaseLambda]
          simp [term, α, hs, ht, ha', hLambda.ne', mul_nonneg (hω i) (Real.exp_nonneg _)]
        · have hsLo : phaseLowerBound strict < F.scale i := by
            simpa [ht, phaseLowerBound] using he
          have hsum := F.calibrate i hsLo
          have hfactor (c : Fin m) :
              phaseUtility strict (E.utility i c) (F.scale i) = a i * v i c := by
            simp only [v, phaseUtility, if_neg hs, if_pos ht]
            split <;> simp [a]
          simp_rw [hfactor, mul_left_comm (F.x _) (a i), ← Finset.mul_sum] at hsum
          have hasum : (∑ c ∈ D, F.x c * v i c) = phaseTau / a i := by
            have ha' : 0 < a i := zero_lt_one.trans_le ha.1
            exact (eq_div_iff ha'.ne').2 (by rwa [mul_comm])
          have hdecay : Real.exp (-(∑ c ∈ D, F.x c * v i c)) ≤
              Real.exp (-phaseTau / phaseLambda) := by
            rw [hasum, neg_div, Real.exp_le_exp]
            exact neg_le_neg (div_le_div_of_nonneg_left hτ.le (zero_lt_one.trans_le ha.1) ha.2)
          have hcoeff : α i ≤ ω i * (1 - 1 / phaseLambda) := by
            simp only [α, if_neg hs, if_pos ht]
            exact mul_le_mul_of_nonneg_left
              (sub_le_sub_left (div_le_div_of_nonneg_right ha.1 hLambda.le) 1) (hω i)
          have hη : (1 - 1 / phaseLambda) * Real.exp (-phaseTau / phaseLambda) ≤
              Real.exp (-phaseTau) := by
            have hexp := Real.exp_bound_div_one_sub_of_interval (x := (1 / 2 : ℝ))
              (by norm_num) (by norm_num)
            norm_num at hexp
            rw [show -phaseTau / phaseLambda = (-2 : ℝ) by norm_num [phaseTau, phaseLambda]]
            have he : Real.exp (-2) = Real.exp (-phaseTau) * Real.exp (1 / 2 : ℝ) := by
              rw [← Real.exp_add]
              congr 1
              norm_num [phaseTau]
            rw [he]
            have hs := mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg (-phaseTau))
            norm_num [phaseLambda]
            nlinarith only [hs, Real.exp_nonneg (-phaseTau)]
          calc
            term F.x i ≤ α i * Real.exp (-(∑ c ∈ D, F.x c * v i c)) :=
              mul_le_mul_of_nonneg_left hprod (hα i).1
            _ ≤ (ω i * (1 - 1 / phaseLambda)) * Real.exp (-phaseTau / phaseLambda) :=
              mul_le_mul hcoeff hdecay (Real.exp_nonneg _) (by
                have h : 0 ≤ 1 - 1 / phaseLambda := by norm_num [phaseLambda]
                exact mul_nonneg (hω i) h)
            _ = ω i * ((1 - 1 / phaseLambda) * Real.exp (-phaseTau / phaseLambda)) := by ring
            _ ≤ ω i * Real.exp (-phaseTau) := mul_le_mul_of_nonneg_left hη (hω i)
      · simp [term, α, hs, ht, mul_nonneg (hω i) (Real.exp_nonneg _)]
  have hH : H F.x < phaseRho * ν := by
    have hsum : (∑ i, term F.x i) ≤ ν * Real.exp (-phaseTau) := by
      rw [show ν * Real.exp (-phaseTau) = ∑ i, ω i * Real.exp (-phaseTau) by
        rw [← Finset.sum_mul]]
      exact Finset.sum_le_sum (fun i _ => hguess i)
    have hcost := F.x_cost
    have hconv : phaseRho * ν / K * (5 * K / 7) = (5 * phaseRho / 7) * ν := by
      field_simp
      <;> ring
    have hm := mul_lt_mul_of_pos_right phaseRho_exp_bound hν'
    dsimp [H]
    rw [hcost, hconv]
    nlinarith only [hsum, hm]
  have hlinear (y : Fin m → ℝ) (c : Fin m) (hc : c ∈ D) :
      H y = (1 - y c) * H (Function.update y c 0) + y c * H (Function.update y c 1) := by
    have hterm (i : Fin n) :
        term y i = (1 - y c) * term (Function.update y c 0) i +
          y c * term (Function.update y c 1) i := by
      dsimp [term]
      rw [weighted_product_affine D (v i) y hc]
      ring
    have hcost (d : Fin m) :
        E.cost d * y d = (1 - y c) * (E.cost d * Function.update y c 0 d) +
          y c * (E.cost d * Function.update y c 1 d) := by
      by_cases hd : d = c
      · subst d
        simp
        ring
      · simp only [Function.update_of_ne hd]
        ring
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
      (fun i _ => hterm i)
    have hsumC := Finset.sum_congr (s₁ := D) rfl (fun d _ => hcost d)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum hsumC
    dsimp [H]
    rw [hsum, hsumC]
    ring
  obtain ⟨z, hz, hzkeep, _, hzH⟩ := round_coordinates D H hlinear F.x (fun c _ => F.x_bounds c)
  let O := D.filter (fun c => z c = 1)
  have hOD : O ⊆ D := Finset.filter_subset _ _
  have hzO (c : Fin m) (hc : c ∈ O) : z c = 1 := (Finset.mem_filter.mp hc).2
  have hzoff (c : Fin m) (hc : c ∈ D) (ho : c ∉ O) : z c = 0 :=
    (hz c hc).resolve_right (fun h => ho (Finset.mem_filter.mpr ⟨hc, h⟩))
  have hcostZ : (∑ c ∈ D, E.cost c * z c) = E.costOf O := by
    rw [← Finset.sum_subset hOD (f := fun c => E.cost c * z c)
      (fun c hc ho => by rw [hzoff c hc ho, mul_zero])]
    exact Finset.sum_congr rfl (fun c hc => by rw [hzO c hc, mul_one])
  have htermZ (i : Fin n) : term z i = phaseWeight strict (ω i) (E.value i O) (F.scale i) := by
    have hprod : (∏ c ∈ D, (1 - z c * v i c)) = ∏ c ∈ O, (1 - v i c) := by
      rw [← Finset.prod_subset hOD (f := fun c => 1 - z c * v i c)
        (fun c hc ho => by rw [hzoff c hc ho, zero_mul, sub_zero])]
      exact Finset.prod_congr rfl (fun c hc => by rw [hzO c hc, one_mul])
    dsimp only [term]
    rw [hprod]
    by_cases hs : 0 < F.scale i
    · simp only [α, v, phaseUtility, phaseWeight, if_pos hs, sub_sub_cancel, ← Real.exp_sum,
        Finset.sum_div, Finset.sum_neg_distrib]
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rfl
    · by_cases ht : strict = true
      · by_cases hu : E.value i O = 0
        · have hv0 (c : Fin m) (hc : c ∈ O) : E.utility i c = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => E.utility_nonneg i c)).1 hu c hc
          have he : (∏ c ∈ O, (1 - v i c)) = 1 := Finset.prod_eq_one (fun c hc => by
            simp [v, hs, hv0 c hc])
          simp [α, phaseWeight, hs, ht, hu, he, a]
        · have hex : ∃ c ∈ O, 0 < E.utility i c := by
            by_contra! hn
            exact hu ((Finset.sum_eq_zero_iff_of_nonneg (fun c _ => E.utility_nonneg i c)).2
              (fun c hc => le_antisymm (hn c hc) (E.utility_nonneg i c)))
          obtain ⟨c, hc, hvc⟩ := hex
          have he : (∏ c ∈ O, (1 - v i c)) = 0 :=
            Finset.prod_eq_zero hc (by simp [v, hs, hvc])
          simp [α, phaseWeight, hs, ht, hu, he, a]
      · simp [α, phaseWeight, hs, ht]
  have hweights (i : Fin n) :
      0 ≤ phaseWeight strict (ω i) (E.value i O) (F.scale i) ∧
        phaseWeight strict (ω i) (E.value i O) (F.scale i) ≤ ω i := by
    by_cases hs : 0 < F.scale i
    · have hp : 0 ≤ Real.exp (-E.value i O / F.scale i) := Real.exp_nonneg _
      have ht : Real.exp (-E.value i O / F.scale i) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (E.value_nonneg i O)) hs.le)
      simp only [phaseWeight, if_pos hs]
      exact ⟨mul_nonneg (hω i) hp, by
        simpa using mul_le_mul_of_nonneg_left ht (hω i)⟩
    · by_cases ht : strict = true
      · by_cases hu : E.value i O = 0
        · simpa [phaseWeight, hs, ht, hu, α, a] using hα i
        · simp [phaseWeight, hs, ht, hu, hω i]
      · simp [phaseWeight, hs, ht, hω i]
  have hH' := hzH.trans_lt hH
  dsimp only [H] at hH'
  simp only [hcostZ, htermZ] at hH'
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i, phaseWeight strict (ω i) (E.value i O) (F.scale i) :=
    Finset.sum_nonneg fun i _ => (hweights i).1
  have hr : 0 < phaseRho * ν / K := by positivity
  have hO : E.costOf O < K := by
    have hm : (phaseRho * ν / K) * E.costOf O < (phaseRho * ν / K) * K := by
      rw [div_mul_cancel₀ _ hK.ne']
      linarith
    exact lt_of_mul_lt_mul_left hm hr.le
  refine ⟨O, hOD, fun c hc h => Finset.mem_filter.mpr ⟨hc, hzkeep c hc h⟩, hO,
    hweights, ?_, ?_⟩
  · apply (div_lt_iff₀ (sub_pos.mpr hO)).2
    rw [mul_sub, div_mul_cancel₀ _ hK.ne']
    linarith
  · intro c hc
    have hcD := (Finset.mem_sdiff.mp hc).1
    have hl := F.load c hcD ((F.x_bounds c).2.lt_of_ne (fun h =>
      (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨hcD, hzkeep c hcD h⟩)))
    convert hl using 1
    dsimp [phaseTau]
    field_simp
    <;> ring

end

end AdditamentPB
