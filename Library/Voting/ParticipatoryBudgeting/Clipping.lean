import Voting.ParticipatoryBudgeting.Payments

/-! The weighted water-filling inverse and its induced payments. -/

namespace AdditamentPB

open Finset Set

variable {ι : Type*} [DecidableEq ι] {W : Finset ι} {u p p' : ι → ℝ} {t t' : ℝ}

/-- The weighted rate via a finite maximum over binding sets. -/
noncomputable def clipRate (W : Finset ι) (u p : ι → ℝ) (t : ℝ) : ℝ :=
  W.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset W)⟩
    (fun J => (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c))

noncomputable def clipPayment (W : Finset ι) (u p : ι → ℝ) (t : ℝ) (c : ι) : ℝ :=
  if c ∈ W then min (p c) (u c * clipRate W u p t) else 0

noncomputable def clipLoad (W : Finset ι) (u p : ι → ℝ) (t r : ℝ) : ℝ :=
  t * r + ∑ c ∈ W, min (p c) (u c * r)

theorem clipRate_pos (hu : ∀ c ∈ W, 0 ≤ u c) (ht : 0 < t) :
    0 < clipRate W u p t := by
  have hterm := le_sup' (s := W.powerset)
    (f := fun J : Finset ι => (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c))
    (Finset.mem_powerset.mpr (show W ⊆ W from Finset.Subset.rfl))
  have hden : 0 < t + ∑ c ∈ W, u c := add_pos_of_pos_of_nonneg ht (sum_nonneg hu)
  exact (one_div_pos.mpr hden).trans_le (by simpa [clipRate] using hterm)

omit [DecidableEq ι] in
theorem clipLoad_strictMono (hu : ∀ c ∈ W, 0 ≤ u c) (ht : 0 < t) :
    StrictMono (clipLoad W u p t) := by
  intro a b hab
  apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab ht)
  exact sum_le_sum (fun c hc => min_le_min le_rfl
    (mul_le_mul_of_nonneg_left hab.le (hu c hc)))

private theorem clipSum_split (J : Finset ι) (hJ : J ⊆ W) (r : ℝ) :
    (∑ c ∈ W, if c ∈ J then u c * r else p c) =
      (∑ c ∈ J, u c) * r + ∑ c ∈ W \ J, p c := by
  rw [← sum_sdiff hJ, add_comm, sum_mul]
  congr 1
  · apply sum_congr rfl
    intro c hc
    simp [hc]
  · apply sum_congr rfl
    intro c hc
    simp [(mem_sdiff.mp hc).2]

private theorem clipLoad_le_affine (J : Finset ι) (hJ : J ⊆ W) (r : ℝ) :
    clipLoad W u p t r ≤ (t + ∑ c ∈ J, u c) * r + ∑ c ∈ W \ J, p c := by
  have h := sum_le_sum (s := W) (fun c _ => show min (p c) (u c * r) ≤
    if c ∈ J then u c * r else p c from by
      split
      · exact min_le_right _ _
      · exact min_le_left _ _)
  rw [clipSum_split J hJ r] at h
  unfold clipLoad
  linarith [add_mul t (∑ c ∈ J, u c) r]

theorem clipRate_spec (hu : ∀ c ∈ W, 0 ≤ u c) (ht : 0 < t) :
    clipLoad W u p t (clipRate W u p t) = 1 := by
  classical
  let r := clipRate W u p t
  have hden (J : Finset ι) (hJ : J ⊆ W) : 0 < t + ∑ c ∈ J, u c :=
    add_pos_of_pos_of_nonneg ht (sum_nonneg (fun c hc => hu c (hJ hc)))
  have hlow (J : Finset ι) (hJ : J ⊆ W) :
      1 ≤ (t + ∑ c ∈ J, u c) * r + ∑ c ∈ W \ J, p c := by
    have h := le_sup'
      (f := fun J : Finset ι => (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c))
      (mem_powerset.mpr hJ)
    have h' := (div_le_iff₀ (hden J hJ)).mp (show
      (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c) ≤ r from h)
    linarith [mul_comm r (t + ∑ c ∈ J, u c)]
  refine le_antisymm ?_ ?_
  · obtain ⟨J, hJ, h⟩ := exists_mem_eq_sup'
      (s := W.powerset) ⟨∅, mem_powerset.mpr (empty_subset W)⟩
      (fun J => (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c))
    have hJ' := mem_powerset.mp hJ
    have heq := (eq_div_iff (hden J hJ').ne').mp (show
      r = (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c) from h)
    calc
      clipLoad W u p t r ≤ (t + ∑ c ∈ J, u c) * r + ∑ c ∈ W \ J, p c :=
        clipLoad_le_affine J hJ' r
      _ = 1 := by linarith [mul_comm r (t + ∑ c ∈ J, u c)]
  · let J := W.filter (fun c => u c * r ≤ p c)
    have hJ : J ⊆ W := filter_subset _ _
    have heq : (∑ c ∈ W, min (p c) (u c * r)) =
        ∑ c ∈ W, if c ∈ J then u c * r else p c := by
      apply sum_congr rfl
      intro c hc
      by_cases h : u c * r ≤ p c
      · simp [J, hc, h]
      · simp [J, hc, h, min_eq_left (le_of_not_ge h)]
    change 1 ≤ t * r + ∑ c ∈ W, min (p c) (u c * r)
    rw [heq, clipSum_split J hJ r]
    linarith [hlow J hJ, add_mul t (∑ c ∈ J, u c) r]

theorem clipRate_eq_of_load (hu : ∀ c ∈ W, 0 ≤ u c) (ht : 0 < t) {r : ℝ}
    (hr : clipLoad W u p t r = 1) : clipRate W u p t = r := by
  exact (clipLoad_strictMono hu ht).injective ((clipRate_spec hu ht).trans hr.symm)

theorem clipRate_le_of_one_le_load (hu : ∀ c ∈ W, 0 ≤ u c) (ht : 0 < t) {r : ℝ}
    (hr : 1 ≤ clipLoad W u p t r) : clipRate W u p t ≤ r := by
  exact (clipLoad_strictMono hu ht).le_iff_le.mp ((clipRate_spec hu ht).trans_le hr)

theorem clipRate_bounds (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    (ht : 0 < t) :
    1 / (t + ∑ c ∈ W, u c) ≤ clipRate W u p t ∧ clipRate W u p t ≤ 1 / t := by
  refine ⟨?_, ?_⟩
  · exact le_trans (by simp) (le_sup'
      (s := W.powerset)
      (f := fun J : Finset ι => (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c))
      (Finset.mem_powerset.mpr (show W ⊆ W from Finset.Subset.rfl)))
  · apply clipRate_le_of_one_le_load hu ht
    rw [clipLoad, mul_one_div_cancel (ne_of_gt ht)]
    exact le_add_of_nonneg_right (sum_nonneg (fun c hc => le_min (hp c hc)
      (mul_nonneg (hu c hc) (one_div_pos.mpr ht).le)))

theorem clipRate_strictAnti (hu : ∀ c ∈ W, 0 ≤ u c) :
    StrictAntiOn (clipRate W u p) (Ioi 0) := by
  intro x hx y hy hxy
  apply (clipLoad_strictMono hu hx).lt_iff_lt.mp
  rw [clipRate_spec hu hx]
  have hpos := clipRate_pos (p := p) hu hy
  have hlt := mul_lt_mul_of_pos_right hxy hpos
  have h := clipRate_spec (p := p) hu hy
  unfold clipLoad at h ⊢
  linarith

theorem clipRate_convex (hu : ∀ c ∈ W, 0 ≤ u c) :
    ConvexOn ℝ (Ioi 0) (clipRate W u p) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  let w := a • x + b • y
  have hw : 0 < w := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  let ratio := fun J : Finset ι => fun t : ℝ =>
    (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c)
  obtain ⟨J, hJ, hj⟩ := exists_mem_eq_sup'
    (s := W.powerset) ⟨∅, mem_powerset.mpr (empty_subset W)⟩ (fun J => ratio J w)
  have hj' : clipRate W u p w = ratio J w := hj
  let C := ∑ c ∈ J, u c
  let A := 1 - ∑ c ∈ W \ J, p c
  have hc : 0 ≤ C := sum_nonneg (fun c hc => hu c (mem_powerset.mp hJ hc))
  have hx' : 0 < x + C := add_pos_of_pos_of_nonneg hx hc
  have hy' : 0 < y + C := add_pos_of_pos_of_nonneg hy hc
  have hw' : 0 < w + C := add_pos_of_pos_of_nonneg hw hc
  have hnum : 0 ≤ A := by
    have hp := clipRate_pos (p := p) hu hw
    rw [hj'] at hp
    exact ((div_pos_iff_of_pos_right hw').mp hp).le
  have hcv := (strictConvexOn_zpow (m := -1) (by decide) (by decide)).convexOn.2
    (show x + C ∈ Ioi (0 : ℝ) from hx') (show y + C ∈ Ioi (0 : ℝ) from hy') ha hb hab
  simp only [zpow_neg_one, smul_eq_mul] at hcv
  have hshift : a * (x + C) + b * (y + C) = w + C := by
    change a * (x + C) + b * (y + C) = a * x + b * y + C
    linear_combination C * hab
  rw [hshift] at hcv
  change clipRate W u p w ≤ a • clipRate W u p x + b • clipRate W u p y
  rw [hj']
  calc
    ratio J w ≤ a * ratio J x + b * ratio J y := by
      change A / (w + C) ≤ a * (A / (x + C)) + b * (A / (y + C))
      simpa only [div_eq_mul_inv, mul_add, mul_left_comm A] using
        mul_le_mul_of_nonneg_left hcv hnum
    _ ≤ a • clipRate W u p x + b • clipRate W u p y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_sup' (fun J => ratio J x) hJ) ha)
        (mul_le_mul_of_nonneg_left (le_sup' (fun J => ratio J y) hJ) hb)

theorem clipRate_continuous (hu : ∀ c ∈ W, 0 ≤ u c) :
    ContinuousOn (clipRate W u p) (Ioi 0) := by
  let ratio := fun (J : Finset ι) (t : ℝ) =>
    (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c)
  let hne : W.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset W)⟩
  have heq : clipRate W u p = W.powerset.sup' hne ratio := by
    funext t
    rw [Finset.sup'_apply]
    rfl
  rw [heq]
  apply ContinuousOn.finset_sup' hne
  intro J hJ
  exact continuousOn_const.div (continuous_id.add continuous_const).continuousOn
    (fun t ht => (add_pos_of_pos_of_nonneg ht
      (sum_nonneg (fun c hc => hu c (mem_powerset.mp hJ hc)))).ne')

theorem clipRate_continuous_amounts (_hu : ∀ c ∈ W, 0 ≤ u c) (_ht : 0 < t) :
    Continuous (fun amounts : ι → ℝ => clipRate W u amounts t) := by
  let ratio := fun (J : Finset ι) (p : ι → ℝ) =>
    (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c)
  let hne : W.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset W)⟩
  have heq : (fun p => clipRate W u p t) = W.powerset.sup' hne ratio := by
    funext p
    rw [Finset.sup'_apply]
    rfl
  rw [heq]
  apply Continuous.finset_sup' hne
  intro J _
  apply Continuous.div_const
  apply continuous_const.sub
  exact continuous_finsetSum _ (fun c _ => continuous_apply c)

theorem clipRate_anti_amounts (hu : ∀ c ∈ W, 0 ≤ u c) (ht : 0 < t)
    (hpp' : ∀ c ∈ W, p c ≤ p' c) : clipRate W u p' t ≤ clipRate W u p t := by
  apply clipRate_le_of_one_le_load hu ht
  rw [← clipRate_spec (p := p) hu ht]
  unfold clipLoad
  exact add_le_add le_rfl (sum_le_sum (fun c hc => min_le_min (hpp' c hc) le_rfl))

theorem clipRate_clipPayment (hu : ∀ c ∈ W, 0 ≤ u c) (ht : 0 < t) (htt' : t ≤ t') :
    clipRate W u (clipPayment W u p t) t' = clipRate W u p t' := by
  have ht' := ht.trans_le htt'
  apply clipRate_eq_of_load hu ht'
  have hrate : clipRate W u p t' ≤ clipRate W u p t :=
    (clipRate_strictAnti (p := p) hu).antitoneOn ht ht' htt'
  unfold clipLoad
  rw [← clipRate_spec (p := p) hu ht']
  unfold clipLoad
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [clipPayment, ite_eq_left hc, min_assoc, min_eq_right
    (mul_le_mul_of_nonneg_left hrate (hu c hc))]

variable {n m : ℕ} {E : Election n m} {q : ℝ} {X : Finset (Fin m)} {s : Fin n → ℝ}

noncomputable def clipSystem (a : Fin n → Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (ha : ∀ i c, c ∈ X → 0 ≤ a i c) (hcap : ∀ c ∈ X, ∑ i, a i c ≤ q * E.cost c) :
    PaymentSystem E q X s where
  payment i := clipPayment X (E.utility i) (a i) (s i)
  reserve i := s i * clipRate X (E.utility i) (a i) (s i)
  reserveSize_pos := hs
  payment_nonneg i c := by
    by_cases hc : c ∈ X
    · rw [clipPayment, ite_eq_left hc]
      exact le_min (ha i c hc) (mul_nonneg (E.utility_nonneg i c)
        (clipRate_pos (fun c _ => E.utility_nonneg i c) (hs i)).le)
    · simp [clipPayment, hc]
  payment_outside i c hc := by simp [clipPayment, hc]
  reserve_nonneg i := mul_nonneg (hs i).le (clipRate_pos
    (fun c _ => E.utility_nonneg i c) (hs i)).le
  budget i := by
    have h := clipRate_spec (p := a i) (W := X) (fun c _ => E.utility_nonneg i c) (hs i)
    unfold clipLoad at h
    rw [← h]
    congr 1
    exact sum_congr rfl (fun c hc => by simp [clipPayment, hc])
  cap c hc := (sum_le_sum (fun i _ => by
    rw [clipPayment, ite_eq_left hc]
    exact min_le_left _ _)).trans (hcap c hc)
  payment_le i c hc := by
    rw [clipPayment, ite_eq_left hc]
    have h : s i * clipRate X (E.utility i) (a i) (s i) / s i =
        clipRate X (E.utility i) (a i) (s i) := mul_div_cancel_left₀ _ (hs i).ne'
    rw [h, mul_comm]
    exact min_le_right _ _

theorem clipRate_paymentSystem (P : PaymentSystem E q X s) (i : Fin n) :
    clipRate X (E.utility i) (P.payment i) (s i) = P.rate i := by
  apply clipRate_eq_of_load (fun c _ => E.utility_nonneg i c) (P.reserveSize_pos i)
  have h : s i * P.rate i = P.reserve i := mul_div_cancel₀ _ (P.reserveSize_pos i).ne'
  rw [clipLoad, h, ← P.budget i]
  congr 1
  exact sum_congr rfl (fun c hc => min_eq_left (by
    rw [mul_comm]
    exact P.payment_le i c hc))

/-- A payment below both the candidate and voter caps can be raised as a raw amount.
After clipping, no reserve rate rises and the affected voter's base rate strictly falls. -/
theorem clipping_unsaturated_payment (P : PaymentSystem E q X s) {i : Fin n} {c : Fin m}
    (hc : c ∈ X) (hcol : (∑ j, P.payment j c) < q * E.cost c)
    (hpay : P.payment i c < P.rate i * E.utility i c) :
    ∃ Q : PaymentSystem E q X s,
      (∀ j t, s j ≤ t →
        clipRate X (E.utility j) (Q.payment j) t ≤ clipRate X (E.utility j) (P.payment j) t) ∧
      Q.rate i < P.rate i := by
  let budgetSlack := q * E.cost c - ∑ j, P.payment j c
  let paymentSlack := P.rate i * E.utility i c - P.payment i c
  let δ := min budgetSlack paymentSlack
  have hδ : 0 < δ := lt_min (sub_pos.mpr hcol) (sub_pos.mpr hpay)
  let b := fun j d => P.payment j d + if j = i ∧ d = c then δ else 0
  have hb_le (j : Fin n) (d : Fin m) : P.payment j d ≤ b j d := by
    apply le_add_of_nonneg_right
    split <;> positivity
  have hb0 (j : Fin n) (d : Fin m) (_ : d ∈ X) : 0 ≤ b j d :=
    (P.payment_nonneg j d).trans (hb_le j d)
  have hbcap (d : Fin m) (hd : d ∈ X) : ∑ j, b j d ≤ q * E.cost d := by
    simp only [b, sum_add_distrib]
    by_cases hdc : d = c
    · subst d
      simp [sum_ite_eq']
      have hle : δ ≤ budgetSlack := min_le_left _ _
      unfold budgetSlack at hle
      linarith
    · simpa only [hdc, and_false, ite_false, sum_const_zero, add_zero] using P.cap d hd
  let Q : PaymentSystem E q X s := clipSystem b P.reserveSize_pos hb0 hbcap
  have hmono (j : Fin n) (t : ℝ) (ht : s j ≤ t) :
      clipRate X (E.utility j) (Q.payment j) t ≤ clipRate X (E.utility j) (P.payment j) t := by
    change clipRate X (E.utility j) (clipPayment X (E.utility j) (b j) (s j)) t ≤ _
    rw [clipRate_clipPayment (fun d _ => E.utility_nonneg j d) (P.reserveSize_pos j) ht]
    exact clipRate_anti_amounts (fun d _ => E.utility_nonneg j d)
      ((P.reserveSize_pos j).trans_le ht) (fun d _ => hb_le j d)
  refine ⟨Q, hmono, ?_⟩
  rw [← clipRate_paymentSystem Q i]
  change clipRate X (E.utility i) (clipPayment X (E.utility i) (b i) (s i)) (s i) < P.rate i
  rw [clipRate_clipPayment (fun d _ => E.utility_nonneg i d) (P.reserveSize_pos i) le_rfl]
  apply (clipLoad_strictMono (p := b i) (W := X) (fun d _ => E.utility_nonneg i d)
    (P.reserveSize_pos i)).lt_iff_lt.mp
  rw [clipRate_spec (fun d _ => E.utility_nonneg i d) (P.reserveSize_pos i),
    ← clipRate_spec (p := P.payment i) (fun d _ => E.utility_nonneg i d) (P.reserveSize_pos i),
    clipRate_paymentSystem P i, clipLoad, clipLoad]
  apply add_lt_add_of_le_of_lt le_rfl
  refine sum_lt_sum (fun d _ => min_le_min (hb_le i d) le_rfl) ⟨c, hc, ?_⟩
  have hδle : δ ≤ paymentSlack := min_le_right _ _
  unfold paymentSlack at hδle
  have hold : P.payment i c ≤ E.utility i c * P.rate i := by
    simpa only [mul_comm] using hpay.le
  have hnew : b i c ≤ E.utility i c * P.rate i := by
    simp only [b, ite_true, and_self]
    linarith [mul_comm (E.utility i c) (P.rate i)]
  rw [min_eq_left hold, min_eq_left hnew]
  simpa only [b, and_self, ite_true] using lt_add_of_pos_right (P.payment i c) hδ

private theorem clipRate_full_formula (htotal : ∑ c ∈ W, p c = 1) (t : ℝ) :
    clipRate W u p t = W.powerset.sup' ⟨∅, mem_powerset.mpr (empty_subset W)⟩
      (fun J => (∑ c ∈ J, p c) / (t + ∑ c ∈ J, u c)) := by
  unfold clipRate
  refine sup'_congr ⟨∅, mem_powerset.mpr (empty_subset W)⟩ rfl (fun J hJ => ?_)
  have hs := sum_sdiff (f := p) (mem_powerset.mp hJ)
  rw [htotal] at hs
  rw [show 1 - (∑ c ∈ W \ J, p c) = ∑ c ∈ J, p c by linarith]

/-- For fully allocated amounts supported on positive utilities, the finite maximum
extends convexly and antitonically to reserve size zero. -/
theorem clipRate_full_shape (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    (hzero : ∀ c ∈ W, u c = 0 → p c = 0) (htotal : ∑ c ∈ W, p c = 1) :
    ConvexOn ℝ (Ici 0) (clipRate W u p) ∧ AntitoneOn (clipRate W u p) (Ici 0) := by
  let ratio := fun J : Finset ι => fun t : ℝ =>
    (∑ c ∈ J, p c) / (t + ∑ c ∈ J, u c)
  have hformula (t : ℝ) : clipRate W u p t = W.powerset.sup'
      ⟨∅, mem_powerset.mpr (empty_subset W)⟩ (fun J => ratio J t) :=
    clipRate_full_formula htotal t
  have hratio (J : Finset ι) (hJ : J ∈ W.powerset) :
      ConvexOn ℝ (Ici 0) (ratio J) ∧ AntitoneOn (ratio J) (Ici 0) := by
    let C := ∑ c ∈ J, u c
    let A := ∑ c ∈ J, p c
    have hsub := mem_powerset.mp hJ
    have hc : 0 ≤ C := sum_nonneg (fun c hc => hu c (hsub hc))
    have ha : 0 ≤ A := sum_nonneg (fun c hc => hp c (hsub hc))
    rcases hc.eq_or_lt with hc | hc
    · have hn : A = 0 := sum_eq_zero (fun c hc' =>
        hzero c (hsub hc') ((sum_eq_zero_iff_of_nonneg (fun d hd => hu d (hsub hd))).mp
          hc.symm c hc'))
      have hconstant : ratio J = fun _ : ℝ => 0 := by
        funext t
        change A / (t + C) = 0
        rw [hn, zero_div]
      rw [hconstant]
      exact ⟨convexOn_const _ (convex_Ici 0), fun _ _ _ _ _ => le_rfl⟩
    · have hden (t : ℝ) (ht : t ∈ Set.Ici 0) : 0 < t + C :=
        add_pos_of_nonneg_of_pos (mem_Ici.mp ht) hc
      refine ⟨⟨convex_Ici 0, ?_⟩, ?_⟩
      · intro x hx y hy a b ha' hb' hab
        have hcv := (strictConvexOn_zpow (m := -1) (by decide) (by decide)).convexOn.2
          (show x + C ∈ Ioi (0 : ℝ) from hden x hx)
          (show y + C ∈ Ioi (0 : ℝ) from hden y hy) ha' hb' hab
        simp only [zpow_neg_one, smul_eq_mul] at hcv
        have hshift : a * (x + C) + b * (y + C) = a * x + b * y + C := by
          linear_combination C * hab
        rw [hshift] at hcv
        change A / (a * x + b * y + C) ≤ a * (A / (x + C)) + b * (A / (y + C))
        simpa only [div_eq_mul_inv, mul_add, mul_left_comm A] using
          mul_le_mul_of_nonneg_left hcv ha
      · intro x hx y hy hxy
        exact div_le_div_of_nonneg_left ha (hden x hx) (add_le_add hxy (le_refl C))
  refine ⟨⟨convex_Ici 0, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    let z := a • x + b • y
    obtain ⟨J, hJ, hmax⟩ := exists_mem_eq_sup' (s := W.powerset)
      ⟨∅, mem_powerset.mpr (empty_subset W)⟩ (fun J => ratio J z)
    change clipRate W u p z ≤ a • clipRate W u p x + b • clipRate W u p y
    rw [hformula z, hmax, hformula x, hformula y]
    exact ((hratio J hJ).1.2 hx hy ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_sup' (fun J => ratio J x) hJ) ha)
        (mul_le_mul_of_nonneg_left (le_sup' (fun J => ratio J y) hJ) hb))
  · intro x hx y hy hxy
    rw [hformula x, hformula y]
    obtain ⟨J, hJ, hmax⟩ := exists_mem_eq_sup' (s := W.powerset)
      ⟨∅, mem_powerset.mpr (empty_subset W)⟩ (fun J => ratio J y)
    exact hmax ▸ ((hratio J hJ).2 hx hy hxy).trans (le_sup' (fun J => ratio J x) hJ)

/-- At reserve size zero the full allocation's rate equals its largest positive-utility
amount-to-utility ratio. -/
theorem clipRate_full_zero (htotal : ∑ c ∈ W, p c = 1)
    (hu : ∀ c ∈ W, 0 ≤ u c) {d : ι} (hd : d ∈ W) (hdpos : 0 < u d)
    {H : ℝ} (hH : 0 ≤ H) (htop : ∀ c ∈ W, p c ≤ u c * H) (hpd : p d = u d * H) :
    clipRate W u p 0 = H := by
  rw [clipRate_full_formula htotal]
  refine le_antisymm ?_ ?_
  · apply sup'_le
    intro J hJ
    simp only [zero_add]
    have hs : 0 ≤ ∑ c ∈ J, u c := sum_nonneg (fun c hc => hu c (mem_powerset.mp hJ hc))
    rcases hs.eq_or_lt with he | hp
    · simp [← he, hH]
    · apply (div_le_iff₀ hp).mpr
      rw [mul_comm H, sum_mul]
      exact sum_le_sum (fun c hc => htop c (mem_powerset.mp hJ hc))
  · have h := le_sup'
      (f := fun J : Finset ι => (∑ c ∈ J, p c) / (0 + ∑ c ∈ J, u c))
      (mem_powerset.mpr (singleton_subset_iff.mpr hd))
    have hval : p d / u d = H := by
      rw [hpd, mul_comm, mul_div_cancel_right₀ _ hdpos.ne']
    simpa only [sum_singleton, zero_add, hval] using h

end AdditamentPB
