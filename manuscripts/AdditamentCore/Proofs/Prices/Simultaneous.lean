import AdditamentCore.Proofs.Prices.Completion
import AdditamentCore.Proofs.Ordered.Droop

/-! Joint prices for the ordered entropy winner and its completion, the funding
step, and the simultaneous factor-six endpoint. -/

open Filter
open scoped BigOperators

namespace AdditamentPB

noncomputable section

variable {n m : ℕ}

def orderedExpenditureWeight {E : Election n m} {q φ : ℝ} {W : Finset (Fin m)}
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (i : Fin n) : ℝ :=
  min 1 (2 * ∑ c ∈ W, P.payment i c)

private theorem rectangleScore_cons (g : ℝ → ℝ) (a : ℝ) (xs : List ℝ) :
    rectangleScore (a :: xs) g = -(a * g a) + rectangleScore xs (fun t => g (a + t)) := by
  simp [rectangleScore, Fin.sum_univ_succ, List.take_succ_cons]
  ring

private theorem rectangleScore_remove_head_kept {g : ℝ → ℝ} {x a : ℝ}
    {before after : List ℝ} (ha : 0 < a) (hx : 0 < x)
    (hs : (a :: (before ++ x :: after)).Pairwise (· ≥ ·))
    (hpos : ∀ v ∈ before ++ x :: after, 0 < v)
    (hg : AntitoneOn g (Set.Ioi 0)) (hconv : ConvexOn ℝ (Set.Ioi 0) g) :
    a * (g a - g (a + x)) + x * g (2 * a) ≤
      rectangleScore (a :: (before ++ after)) (fun t => g (t + x)) -
        rectangleScore (a :: (before ++ x :: after)) g := by
  let L := before ++ x :: after
  let b := L.headD 0
  have hne : L ≠ [] := by simp [L]
  have hmem : b ∈ L := by
    cases h : L with
    | nil => exact (hne h).elim
    | cons c cs => simp [b, h]
  have hb : 0 < b := hpos _ hmem
  have hb' : b ≤ a := (List.pairwise_cons.mp hs).1 b hmem
  let g' : ℝ → ℝ := fun t => g (a + t)
  have hdomain (s : ℝ) (hs : s ∈ Set.Ici b) : a + s ∈ Set.Ioi (0 : ℝ) := by
    change b ≤ s at hs
    exact add_pos ha (hb.trans_le hs)
  have hanti : AntitoneOn g' (Set.Ici b) := by
    intro s hs t ht hst
    exact hg (hdomain s hs) (hdomain t ht) (add_le_add_right hst a)
  have hconv' : ConvexOn ℝ (Set.Ici b) g' := by
    refine ⟨convex_Ici _, ?_⟩
    intro s hs t ht α β hα hβ hab
    have ht' := hconv.2 (hdomain s hs) (hdomain t ht) hα hβ hab
    simp only [g', smul_eq_mul] at ht' ⊢
    rw [show a + (α * s + β * t) = α * (a + s) + β * (a + t) by
      have h := congrArg (fun u : ℝ => a * u) hab
      nlinarith only [h]]
    exact ht'
  have htail := rectangleScore_remove_gain (List.pairwise_cons.mp hs).2 hpos hanti hconv'
  have hmono : g (2 * a) ≤ g' b :=
    hg (add_pos ha hb) (mul_pos (by norm_num) ha) (by linarith only [hb'])
  have htail' := (mul_le_mul_of_nonneg_left hmono hx.le).trans htail
  rw [rectangleScore_cons, rectangleScore_cons]
  have hfun : (fun t => g (a + t + x)) = fun t => g' (t + x) := by
    funext t
    dsimp [g']
    rw [add_assoc]
  rw [hfun]
  change _ ≤ -(a * g (a + x)) +
    rectangleScore (before ++ after) (fun t => g' (t + x)) -
      (-(a * g a) + rectangleScore (before ++ x :: after) g')
  linarith only [htail']

private theorem clipRate_relative_upper {ι : Type*} [DecidableEq ι] (W : Finset ι)
    (u p : ι → ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c) :
    clipRate W u p (a + v) ≤
      clipRate W u p a * ((a + ∑ c ∈ W, u c) / (a + (∑ c ∈ W, u c) + v)) := by
  let U := ∑ c ∈ W, u c
  let r := clipRate W u p a
  let k := (a + U) / (a + U + v)
  have hU : 0 ≤ U := Finset.sum_nonneg hu
  have haU : 0 < a + U := by positivity
  have haUv : 0 < a + U + v := by positivity
  have hk : 0 ≤ k := div_nonneg haU.le haUv.le
  have hk₁ : k ≤ 1 := (div_le_one₀ haUv).2 (by linarith only [hv])
  have hr : 0 < r := clipRate_pos hu ha
  have hclip := clipRate_spec (p := p) hu ha
  have hlower : 1 / (a + U) ≤ r := (clipRate_bounds hu hp ha).1
  have hval (c : ι) (hc : c ∈ W) :
      k * min (p c) (u c * r) ≤ min (p c) (u c * (r * k)) := by
    refine le_min ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hk).trans
        (by simpa using mul_le_mul_of_nonneg_right hk₁ (hp c hc))
    · calc
        _ ≤ k * (u c * r) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk
        _ = _ := by ring
  have hsum := Finset.sum_le_sum hval
  rw [← Finset.mul_sum] at hsum
  have hh : 1 ≤ k * (1 + v * r) := by
    have h := mul_le_mul_of_nonneg_left hlower hv
    have ht := mul_le_mul_of_nonneg_left (add_le_add_right h 1) hk
    have he : k * (1 + v * (1 / (a + U))) = 1 := by
      dsimp [k]
      field_simp
      <;> ring
    rw [he] at ht
    exact ht
  apply clipRate_le_of_one_le_load hu (add_pos_of_pos_of_nonneg ha hv)
  unfold clipLoad at hclip ⊢
  change 1 ≤ (a + v) * (r * k) + ∑ c ∈ W, min (p c) (u c * (r * k))
  change a * r + (∑ c ∈ W, min (p c) (u c * r)) = 1 at hclip
  nlinarith only [hh, hsum, congrArg (fun x => k * x) hclip]

theorem orderedAdd_second_gain {E : Election n m} {q φ : ℝ} {W : Finset (Fin m)}
    {c : Fin m} (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hc : c ∉ W)
    (hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c) (i : Fin n) :
    let a := E.phantomReserve φ W i
    let U := E.value i W
    let v := E.utility i c
    v * (P.reserve i / (a + U + v) + 1 / (2 * a + U)) ≤
      E.orderedUtility φ (insert c W) (orderedAdd hφ P hc hcap).payment i -
        E.orderedUtility φ W P.payment i := by
  let a := E.phantomReserve φ W i
  let U := E.value i W
  let v := E.utility i c
  let g := clipRate W (E.utility i) (P.payment i)
  have ha : 0 < a := P.reserveSize_pos i
  have hU : 0 ≤ U := E.value_nonneg i W
  have hu (d : Fin m) (_ : d ∈ W) := E.utility_nonneg i d
  have hp (d : Fin m) (_ : d ∈ W) := P.payment_nonneg i d
  change v * (P.reserve i / (a + U + v) + 1 / (2 * a + U)) ≤ _
  by_cases hv : 0 < v
  · have haG : a * g a = P.reserve i := by
      change a * clipRate W (E.utility i) (P.payment i) (E.phantomReserve φ W i) = _
      rw [clipRate_paymentSystem]
      exact mul_div_cancel₀ _ ha.ne'
    have hraw :
        a * (g a - g (a + v)) + v * g (2 * a) ≤
          E.orderedUtility φ (insert c W) (orderedAdd hφ P hc hcap).payment i -
            E.orderedUtility φ W P.payment i := by
      obtain ⟨before, after, hold, hnew⟩ := orderedList_split_insert (φ := φ) i hc hv
      have hhead : (before ++ v :: after).headD 0 = a := by
        rw [← hold]
        exact orderedList_head hφ i
      have hs : (before ++ v :: after).Pairwise (· ≥ ·) := hold ▸ orderedList_pairwise i
      have hpos (z : ℝ) (hz : z ∈ before ++ v :: after) : 0 < z :=
        orderedList_pos hφ (hold.symm ▸ hz)
      rw [orderedAdd_score_shift hφ P hc hcap i, hnew]
      unfold Election.orderedUtility
      rw [hold]
      change _ ≤ rectangleScore (before ++ after) (fun t => g (t + v)) -
        rectangleScore (before ++ v :: after) g
      cases before with
      | nil =>
        rw [rectangleScore_remove_formula]
        simp only [List.sum_nil, zero_add, List.length_nil, Finset.univ_eq_empty,
          Finset.sum_empty, add_zero]
        have hv' : v = a := hhead
        rw [hv', show 2 * a = a + a by ring]
        ring_nf
        <;> exact le_rfl
      | cons z before =>
        have hz : z = a := hhead
        subst z
        exact rectangleScore_remove_head_kept ha hv hs (fun t ht => hpos t (List.mem_cons_of_mem _ ht))
          (clipRate_strictAnti hu).antitoneOn (clipRate_convex hu)
    have hGup : g (a + v) ≤ g a * ((a + U) / (a + U + v)) :=
      clipRate_relative_upper W (E.utility i) (P.payment i) ha hv.le hu hp
    have hGlow : 1 / (2 * a + U) ≤ g (2 * a) := (clipRate_bounds hu hp (by positivity)).1
    have hden : 0 < a + U + v := by positivity
    have hfirst : v * (P.reserve i / (a + U + v)) ≤ a * (g a - g (a + v)) := calc
      _ = a * (g a - g a * ((a + U) / (a + U + v))) := by
        rw [← haG]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hGup _) ha.le
    rw [mul_add]
    exact (add_le_add hfirst (mul_le_mul_of_nonneg_left hGlow hv.le)).trans hraw
  · have hv0 : v = 0 := le_antisymm (le_of_not_gt hv) (E.utility_nonneg i c)
    rw [hv0, zero_mul]
    have hgain := orderedAdd_gain hφ P hc hcap i
    have hoff : P.offer (fun _ => 1) i c = 0 := by
      unfold PaymentSystem.offer
      change 1 * P.rate i * v = 0
      rw [hv0, mul_zero]
    exact hoff ▸ hgain

theorem joint_ratio_bound {t r U h : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hsum : t + r = 1) (hU : t ≤ r * U) (hh : 0 < h) :
    (27 / 8) * min 1 (2 * t) <
      t + (5 * U + 6 * h) * (r / (1 + U + h) + 1 / (2 + U + h)) := by
  let x := t / r
  have hx : 0 ≤ x := div_nonneg ht hr.le
  have hxU : x ≤ U := (div_le_iff₀ hr).2 (by simpa only [mul_comm] using hU)
  have hU' : 0 ≤ U := hx.trans hxU
  have hf (e : ℝ) (he : 0 < e) : 5 * x / (e + x) < (5 * U + 6 * h) / (e + U + h) := by
    have h₁ : 5 * x / (e + x) ≤ 5 * U / (e + U) := by
      apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg he hx) (add_pos_of_pos_of_nonneg he hU')).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxU) he.le]
    have h₂ : 5 * U / (e + U) < (5 * U + 6 * h) / (e + U + h) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_pos hh (show 0 < 6 * e + U by positivity)]
    exact h₁.trans_lt h₂
  have h₁ : 0 < 1 + r := by positivity
  have hformula :
      t + (5 * x) * (r / (1 + x) + 1 / (2 + x)) = t * (6 + 5 * r ^ 2 / (1 + r)) := by
    have hx1 : 1 + x = 1 / r := by
      dsimp [x]
      field_simp
      linarith only [hsum]
    have hx2 : 2 + x = (1 + r) / r := by
      dsimp [x]
      field_simp
      linarith only [hsum]
    rw [hx1, hx2]
    dsimp [x]
    field_simp
    <;> ring
  have hmid :
      t * (6 + 5 * r ^ 2 / (1 + r)) <
        t + (5 * U + 6 * h) * (r / (1 + U + h) + 1 / (2 + U + h)) := by
    rw [← hformula]
    have hdiff := add_lt_add (mul_lt_mul_of_pos_left (hf 1 zero_lt_one) hr)
      (hf 2 (by norm_num))
    convert add_lt_add_right hdiff t using 1 <;> ring
  have hβ : 0 ≤ min (1 : ℝ) (2 * t) := le_min zero_le_one (by positivity)
  refine (mul_le_mul_of_nonneg_right (show (27 / 8 : ℝ) ≤ 41 / 12 by norm_num) hβ).trans_lt ?_
  refine lt_of_le_of_lt ?_ hmid
  by_cases hsmall : t ≤ 1 / 2
  · rw [min_eq_right (by linarith only [hsmall])]
    have hr₂ : (1 / 2 : ℝ) ≤ r := by linarith only [hsum, hsmall]
    have hcoef : 5 / 6 ≤ 5 * r ^ 2 / (1 + r) := by
      apply (le_div_iff₀ h₁).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr₂) (show 0 ≤ 6 * r + 2 by positivity)]
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hcoef)]
  · rw [min_eq_left (by linarith only [lt_of_not_ge hsmall]), mul_one]
    have hr₂ : r ≤ (1 / 2 : ℝ) := by linarith only [lt_of_not_ge hsmall, hsum]
    have h : (41 / 12 : ℝ) ≤ ((1 - r) * (6 + 6 * r + 5 * r ^ 2)) / (1 + r) := by
      apply (le_div_iff₀ h₁).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr₂)
        (show 0 ≤ 60 * r ^ 2 + 42 * r + 62 by positivity)]
    convert h using 1
    rw [show t = 1 - r by linarith only [hsum]]
    field_simp
    <;> ring

private theorem joint_individual_price_bound {E : Election n m} {q φ : ℝ}
    {W₀ W : Finset (Fin m)} (P : PaymentSystem E q W₀ (E.phantomReserve φ W₀))
    (hsub : W₀ ⊆ W) (p : Fin m → ℝ) (i : Fin n)
    (hp : ∀ c, 0 ≤ p c) (hp₀ : ∀ c ∈ W₀, p c = P.payment i c)
    (hp₁ : ∀ c ∉ W,
      P.offer (fun _ => 1) i c ≤ p c ∧
      E.utility i c *
        (P.reserve i / (E.phantomReserve φ W₀ i + E.value i W₀ + E.utility i c) +
          1 / (2 * E.phantomReserve φ W₀ i + E.value i W₀)) ≤ p c)
    (T : Finset (Fin m)) (hstrict : E.value i W < E.value i T)
    (hweak : 6 * (E.value i W + E.favoriteIn i W T) ≤ E.value i T) :
    (27 / 8) * orderedExpenditureWeight P i < ∑ c ∈ T, p c := by
  classical
  let a := E.phantomReserve φ W₀ i
  let t := ∑ c ∈ W₀, P.payment i c
  let r := P.reserve i
  let u := fun c => E.utility i c / a
  let uVal := fun X => E.value i X / a
  let U := uVal W₀
  let Z := W \ W₀
  let V := uVal Z
  let A := T \ W
  let M := W₀ \ T
  let h := E.favoriteIn i W T / a
  have ha : 0 < a := P.reserveSize_pos i
  have hrate : P.rate i = r / a := rfl
  have hr : 0 < r := by
    have h' := (P.rate_lower i).1.trans_le (P.rate_lower i).2
    rw [hrate] at h'
    simpa only [div_mul_cancel₀ _ ha.ne'] using mul_pos h' ha
  have ht : 0 ≤ t := Finset.sum_nonneg (fun c _ => P.payment_nonneg i c)
  have htr : t + r = 1 := by rw [add_comm]; exact P.budget i
  have hu (X : Finset (Fin m)) : 0 ≤ uVal X := div_nonneg (E.value_nonneg i X) ha.le
  have huSum (X : Finset (Fin m)) : uVal X = ∑ c ∈ X, u c := by
    change (∑ c ∈ X, E.utility i c) / a = _
    rw [Finset.sum_div]
  have hboundOn (c : Fin m) (hc : c ∈ W₀) : P.payment i c ≤ r * u c := by
    have h := P.payment_le i c hc
    convert h using 1
    dsimp [u, r, a]
    ring
  have htU : t ≤ r * U := by
    rw [show U = ∑ c ∈ W₀, u c from huSum W₀, Finset.mul_sum]
    exact Finset.sum_le_sum hboundOn
  have hW : uVal W = U + V := by
    have hW' : E.value i Z + E.value i W₀ = E.value i W := Finset.sum_sdiff hsub
    change E.value i W / a = E.value i W₀ / a + E.value i Z / a
    rw [← hW', add_div, add_comm]
  have hTM : uVal W₀ = uVal (W₀ ∩ T) + uVal M := by
    have hT₀ : W₀ \ (W₀ ∩ T) = M := by ext c; simp [M]
    have hsplit : E.value i (W₀ \ (W₀ ∩ T)) + E.value i (W₀ ∩ T) = E.value i W₀ :=
      Finset.sum_sdiff Finset.inter_subset_left
    rw [hT₀] at hsplit
    change E.value i W₀ / a = E.value i (W₀ ∩ T) / a + E.value i M / a
    rw [← hsplit, add_div, add_comm]
  have hTsplit : uVal T = uVal A + uVal (W₀ ∩ T) + uVal (Z ∩ T) := by
    have hTA : T \ (W ∩ T) = A := by ext c; simp [A, and_comm]
    have hT' : E.value i (T \ (W ∩ T)) + E.value i (W ∩ T) = E.value i T :=
      Finset.sum_sdiff Finset.inter_subset_right
    rw [hTA] at hT'
    have hset : W ∩ T = (W₀ ∩ T) ∪ (Z ∩ T) := by
      ext c
      simp [Z]
      grind
    have hdisj : Disjoint (W₀ ∩ T) (Z ∩ T) := Finset.disjoint_left.mpr (fun c hc hd =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hd).1).2 (Finset.mem_inter.mp hc).1)
    have huv : E.value i (W ∩ T) = E.value i (W₀ ∩ T) + E.value i (Z ∩ T) := by
      rw [hset]
      exact Finset.sum_union hdisj
    change E.value i T / a =
      E.value i A / a + E.value i (W₀ ∩ T) / a + E.value i (Z ∩ T) / a
    rw [← hT', huv, add_div, add_div, add_assoc]
  have hZle : uVal (Z ∩ T) ≤ V :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      (fun c _ _ => E.utility_nonneg i c)) ha.le
  have hweak' : 6 * (uVal W + h) ≤ uVal T := by
    have hh := div_le_div_of_nonneg_right hweak ha.le
    change 6 * (E.value i W / a + E.favoriteIn i W T / a) ≤ _
    convert hh using 1
    ring
  have hsumA : 5 * (U + V) + 6 * h + uVal M ≤ uVal A := by
    change U = _ at hTM
    linarith only [hweak', hW, hTM, hTsplit, hZle]
  have huA (c : Fin m) (hc : c ∈ A) : 0 ≤ u c ∧ u c ≤ h :=
    ⟨div_nonneg (E.utility_nonneg i c) ha.le, div_le_div_of_nonneg_right
      (E.utility_le_favoriteIn i hc) ha.le⟩
  have hh : 0 < h := by
    by_contra! hnp
    have hs0 : uVal A = 0 := by
      rw [huSum]
      exact Finset.sum_eq_zero (fun c hc => le_antisymm ((huA c hc).2.trans hnp) (huA c hc).1)
    have horder : uVal W < uVal T := div_lt_div_of_pos_right hstrict ha
    change U = _ at hTM
    linarith only [horder, hW, hTM, hTsplit, hZle, hs0, hu M]
  let d := r / (1 + U + h) + 1 / (2 + U + h)
  let μ := max r d
  have hd : d ≤ μ := le_max_right _ _
  have hμ : r ≤ μ := le_max_left _ _
  have hμ0 : 0 ≤ μ := hr.le.trans hμ
  have hpA (c : Fin m) (hc : c ∈ A) : μ * u c ≤ p c := by
    have hc' := (Finset.mem_sdiff.mp hc).2
    have h₁ : r * u c ≤ p c := by
      convert (hp₁ c hc').1 using 1
      unfold PaymentSystem.offer
      rw [one_mul, hrate]
      dsimp [u]
      ring
    have h₂ : d * u c ≤ p c := by
      have hcU := hu W₀
      have hs := (hp₁ c hc').2
      have hre : u c * (r / (1 + U + u c) + 1 / (2 + U)) =
          E.utility i c * (r / (a + E.value i W₀ + E.utility i c) +
            1 / (2 * a + E.value i W₀)) := by
        dsimp [U, u, uVal]
        field_simp
        <;> ring
      rw [← hre] at hs
      have hu' := (huA c hc).1
      have huc := (huA c hc).2
      have hl : r / (1 + U + h) ≤ r / (1 + U + u c) :=
        div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
      have hR : 1 / (2 + U + h) ≤ 1 / (2 + U) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hcmp : d * u c ≤ u c * (r / (1 + U + u c) + 1 / (2 + U)) := by
        simpa only [d, mul_comm] using mul_le_mul_of_nonneg_right (add_le_add hl hR) hu'
      exact hcmp.trans hs
    rcases le_total r d with hrd | hdr
    · simpa only [μ, max_eq_right hrd] using h₂
    · simpa only [μ, max_eq_left hdr] using h₁
  have hTm : ∑ c ∈ W₀ ∩ T, p c ≥ t - r * uVal M := by
    have hMiss : (∑ c ∈ M, P.payment i c) ≤ r * uVal M := by
      rw [huSum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun c hc => hboundOn c (Finset.mem_sdiff.mp hc).1)
    have hs : (∑ c ∈ M, P.payment i c) + (∑ c ∈ W₀ ∩ T, P.payment i c) = t := by
      have he : W₀ \ (W₀ ∩ T) = M := by ext c; simp [M]
      rw [← he]
      exact Finset.sum_sdiff Finset.inter_subset_left
    rw [Finset.sum_congr rfl (fun c hc => hp₀ c (Finset.mem_inter.mp hc).1)]
    linarith only [hMiss, hs]
  have hTA : (∑ c ∈ A, p c) ≥ μ * uVal A := by
    rw [huSum, Finset.mul_sum]
    exact Finset.sum_le_sum hpA
  have hsumT : (∑ c ∈ W₀ ∩ T, p c) + (∑ c ∈ A, p c) ≤ ∑ c ∈ T, p c := by
    have hdisj : Disjoint (W₀ ∩ T) A := Finset.disjoint_left.mpr (fun c hc hA =>
      (Finset.mem_sdiff.mp hA).2 (hsub (Finset.mem_inter.mp hc).1))
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset Finset.inter_subset_right Finset.sdiff_subset) (fun c _ _ => hp c)
  have hkey : t + d * (5 * U + 6 * h) ≤ ∑ c ∈ T, p c := by
    have ht' := mul_le_mul_of_nonneg_left hsumA hμ0
    have h₀ := mul_nonneg (sub_nonneg.mpr hμ) (hu M)
    have h₁ := mul_nonneg hμ0 (hu Z)
    have h₂ := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 5 * U + 6 * h by
      have hU := hu W₀
      positivity)
    nlinarith only [ht', h₀, h₁, h₂, hTm, hTA, hsumT]
  unfold orderedExpenditureWeight
  change (27 / 8) * min 1 (2 * t) < _
  apply lt_of_lt_of_le _ hkey
  convert joint_ratio_bound ht hr htr htU hh using 1
  ring

theorem exists_joint_preliminary_prices {E : Election n m} {q φ : ℝ}
    {W₀ W : Finset (Fin m)} {P : PaymentSystem E q W₀ (E.phantomReserve φ W₀)}
    (hφ : E.IsPhantom φ) (hwin : E.OrderedWinner q φ W₀ P) (hsub : W₀ ⊆ W) :
    ∃ p : Fin n → Fin m → ℝ, (∀ i c, 0 ≤ p i c) ∧
      (∀ i, ∀ c ∈ W₀, p i c = P.payment i c) ∧
      (∀ i, ∀ c ∈ W \ W₀, p i c = 0) ∧ (∀ c, (∑ i, p i c) ≤ q * E.cost c) ∧
      ∀ (i : Fin n) (T : Finset (Fin m)), E.value i W < E.value i T →
        6 * (E.value i W + E.favoriteIn i W T) ≤ E.value i T →
        (27 / 8) * orderedExpenditureWeight P i < ∑ c ∈ T, p i c := by
  classical
  let cap (c : Fin m) (hc : c ∉ W) :
      (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c :=
    hwin.1 c (fun h => hc (hsub h))
  let gain (i : Fin n) (c : Fin m) (hc : c ∉ W) :=
    E.orderedUtility φ (insert c W₀)
      (orderedAdd hφ P (fun h => hc (hsub h)) (cap c hc)).payment i -
      E.orderedUtility φ W₀ P.payment i
  let p (i : Fin n) (c : Fin m) :=
    if c ∈ W₀ then P.payment i c else if hc : c ∉ W then gain i c hc else 0
  have hOffer (i : Fin n) (c : Fin m) : 0 ≤ P.offer (fun _ => 1) i c := by
    unfold PaymentSystem.offer
    rw [one_mul]
    exact mul_nonneg ((P.rate_lower i).1.le.trans (P.rate_lower i).2) (E.utility_nonneg i c)
  have hgain (i : Fin n) (c : Fin m) (hc : c ∉ W) : P.offer (fun _ => 1) i c ≤ gain i c hc :=
    orderedAdd_gain hφ P (fun h => hc (hsub h)) (cap c hc) i
  have hp (i : Fin n) (c : Fin m) : 0 ≤ p i c := by
    by_cases hc : c ∈ W₀
    · simpa only [p, if_pos hc] using P.payment_nonneg i c
    · by_cases hW : c ∉ W
      · simpa only [p, if_neg hc, dif_pos hW] using (hOffer i c).trans (hgain i c hW)
      · simp only [p, if_neg hc, dif_neg hW, le_rfl]
  have hp₀ (i : Fin n) (c : Fin m) (hc : c ∈ W₀) : p i c = P.payment i c :=
    if_pos hc
  have hpZ (i : Fin n) (c : Fin m) (hc : c ∈ W \ W₀) : p i c = 0 := by
    obtain ⟨hW, hW₀⟩ := Finset.mem_sdiff.mp hc
    simp only [p, if_neg hW₀, dif_neg (not_not_intro hW)]
  have hpOutside (i : Fin n) (c : Fin m) (hc : c ∉ W) : p i c = gain i c hc := by
    have hd : c ∉ W₀ := fun h => hc (hsub h)
    simp only [p, if_neg hd, dif_pos hc]
  have hpcap (c : Fin m) : (∑ i, p i c) ≤ q * E.cost c := by
    by_cases hc : c ∈ W₀
    · simp_rw [hp₀ _ _ hc]
      exact P.cap c hc
    · by_cases hW : c ∈ W
      · have h0 : 0 ≤ q * E.cost c := (Finset.sum_nonneg (fun i _ => hOffer i c)).trans (hwin.1 c hc)
        simp_rw [hpZ _ _ (Finset.mem_sdiff.mpr ⟨hW, hc⟩)]
        simpa using h0
      · let P' := orderedAdd hφ P hc (cap c hW)
        have hweak := orderedAdd_weaklyStable hφ P hc (cap c hW) hwin.1
        have hscore := (hwin.2 (insert c W₀) P' hweak).1
        have hcost : E.costOf (insert c W₀) = E.cost c + E.costOf W₀ := Finset.sum_insert hc
        unfold Election.orderedScore at hscore
        rw [hcost] at hscore
        simp_rw [hpOutside _ _ hW]
        dsimp only [gain]
        rw [Finset.sum_sub_distrib]
        nlinarith only [hscore]
  have hpStrong (i : Fin n) (c : Fin m) (hc : c ∉ W) :
      P.offer (fun _ => 1) i c ≤ p i c ∧
      E.utility i c *
        (P.reserve i / (E.phantomReserve φ W₀ i + E.value i W₀ + E.utility i c) +
          1 / (2 * E.phantomReserve φ W₀ i + E.value i W₀)) ≤ p i c := by
    rw [hpOutside i c hc]
    exact ⟨hgain i c hc, orderedAdd_second_gain hφ P (fun h => hc (hsub h)) (cap c hc) i⟩
  exact ⟨p, hp, hp₀, hpZ, hpcap, fun i T hs hw =>
    joint_individual_price_bound P hsub (p i) i (hp i) (hp₀ i) (hpStrong i) T hs hw⟩

theorem fund_committee {E : Election n m} {W : Finset (Fin m)} {q : ℝ}
    (p : Fin n → Fin m → ℝ) (hp : ∀ i c, 0 ≤ p i c)
    (hcap : ∀ c, (∑ i, p i c) ≤ q * E.cost c)
    (hrows : ∀ i, (∑ c ∈ W, p i c) ≤ 1) (htotal : q * E.costOf W ≤ n) :
    ∃ p' : Fin n → Fin m → ℝ,
      (∀ i c, p i c ≤ p' i c) ∧ (∀ i, ∀ c ∉ W, p' i c = p i c) ∧
      (∀ c ∈ W, (∑ i, p' i c) = q * E.cost c) ∧
      ∀ i, (∑ c ∈ W, p' i c) ≤ 1 := by
  classical
  let row (i : Fin n) := 1 - ∑ c ∈ W, p i c
  let debt (c : Fin m) := q * E.cost c - ∑ i, p i c
  let available := ∑ i, row i
  have hrow (i : Fin n) : 0 ≤ row i := sub_nonneg.mpr (hrows i)
  have hdebt (c : Fin m) : 0 ≤ debt c := sub_nonneg.mpr (hcap c)
  have havailable : 0 ≤ available := Finset.sum_nonneg fun i _ => hrow i
  have hsum : (∑ c ∈ W, debt c) ≤ available := by
    have h₁ : (∑ c ∈ W, debt c) =
        q * E.costOf W - ∑ i, ∑ c ∈ W, p i c := by
      simp only [debt, Finset.sum_sub_distrib, ← Finset.mul_sum, Election.costOf]
      rw [Finset.sum_comm]
    have h₂ : available = (n : ℝ) - ∑ i, ∑ c ∈ W, p i c := by
      simp [available, row, Finset.sum_sub_distrib]
    linarith
  let p' (i : Fin n) (c : Fin m) :=
    if c ∈ W then p i c + row i * debt c / available else p i c
  refine ⟨p', ?_, ?_, ?_, ?_⟩
  · intro i c
    by_cases hc : c ∈ W
    · simp only [p', if_pos hc, le_add_iff_nonneg_right]
      exact div_nonneg (mul_nonneg (hrow i) (hdebt c)) havailable
    · simp [p', hc]
  · intro i c hc
    simp [p', hc]
  · intro c hc
    have hs : (∑ i, p' i c) = (∑ i, p i c) + available * debt c / available := by
      simp only [p', if_pos hc, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        available]
    rw [hs]
    by_cases ha : available = 0
    · have hd : debt c = 0 := by
        apply le_antisymm _ (hdebt c)
        exact (Finset.single_le_sum (f := debt) (fun d _ => hdebt d) hc).trans
          (hsum.trans ha.le)
      simp [ha]
      dsimp [debt] at hd
      linarith
    · have hd : available * debt c / available = debt c := by field_simp
      simp only [hd, debt]
      ring
  · intro i
    have hs : (∑ c ∈ W, p' i c) = (∑ c ∈ W, p i c) +
        row i * (∑ c ∈ W, debt c) / available := by
      rw [Finset.sum_congr rfl (show ∀ c ∈ W,
          p' i c = p i c + row i * debt c / available from fun c hc => by simp [p', hc])]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hs]
    by_cases ha : available = 0
    · simpa [ha] using hrows i
    · have ha' : 0 < available := lt_of_le_of_ne havailable (Ne.symm ha)
      have hle : row i * (∑ c ∈ W, debt c) / available ≤ row i :=
        (div_le_iff₀ ha').2 (mul_le_mul_of_nonneg_left hsum (hrow i))
      calc
        _ ≤ (∑ c ∈ W, p i c) + row i := add_le_add_right hle _
        _ = 1 := by dsimp [row]; ring

private theorem strict_completion_price_six {E : Election n m} {Z W : Finset (Fin m)}
    (hZW : Z ⊆ W) {i : Fin n} {d : ℝ} (hd : 0 ≤ d) (Q : Fin m → ℝ)
    (hQ : ∀ c, 0 ≤ Q c)
    (hbound : ∀ c ∉ W, d * completionGain (E.value i Z) (E.utility i c) ≤ Q c)
    (hstrict : ∀ c ∉ W, E.value i Z = 0 → 0 < E.utility i c → phaseLambda * d ≤ Q c)
    (T : Finset (Fin m)) (hbetter : E.value i W < E.value i T)
    (hbetter₆ : 6 * (E.value i W + E.favoriteIn i W T) ≤ E.value i T) :
    7 * d ≤ ∑ c ∈ T, Q c := by
  classical
  let A := T \ W
  let h := E.favoriteIn i W T
  have hh : 0 ≤ h := E.favoriteIn_nonneg i W T
  have hA (c : Fin m) (hc : c ∈ A) : 0 ≤ E.utility i c ∧ E.utility i c ≤ h :=
    ⟨E.utility_nonneg i c, E.utility_le_favoriteIn i hc⟩
  have hAc (c : Fin m) (hc : c ∈ A) : c ∉ W := (Finset.mem_sdiff.mp hc).2
  have hZW' : E.value i Z ≤ E.value i W := Finset.sum_le_sum_of_subset_of_nonneg hZW
    (fun c _ _ => E.utility_nonneg i c)
  have hT : E.value i T = E.value i A + E.value i (T ∩ W) := by
    have h : T \ (T ∩ W) = A := by ext c; simp [A]
    rw [← h]
    exact (Finset.sum_sdiff Finset.inter_subset_left).symm
  have hTW : E.value i (T ∩ W) ≤ E.value i W :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun c _ _ => E.utility_nonneg i c)
  have htotal : 5 * E.value i W + 6 * h ≤ E.value i A := by
    change 6 * (E.value i W + h) ≤ E.value i T at hbetter₆
    linarith only [hbetter₆, hT, hTW]
  have hA_le : (∑ c ∈ A, Q c) ≤ ∑ c ∈ T, Q c :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun c _ _ => hQ c)
  refine le_trans ?_ hA_le
  by_cases hW : 0 < E.value i W
  · have hsum : (7 : ℝ) / 2 * E.value i Z + ((7 : ℝ) - 1) * h <
        ∑ c ∈ A, E.utility i c := by
      change _ < E.value i A
      linarith only [htotal, hZW', hW]
    have h := completionGain_demand A (E.value_nonneg i Z) hh hA (r := 7) (by decide) hsum
    calc
      7 * d = d * (7 : ℝ) := by ring
      _ ≤ d * (∑ c ∈ A, completionGain (E.value i Z) (E.utility i c)) :=
        mul_le_mul_of_nonneg_left h hd
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun c hc => hbound c (hAc c hc))
  · have hz : E.value i W = 0 :=
      le_antisymm (le_of_not_gt hW) (E.value_nonneg i W)
    have hzZ : E.value i Z = 0 := le_antisymm (hZW'.trans hz.le) (E.value_nonneg i Z)
    let S := A.filter fun c => 0 < E.utility i c
    have hS : S ⊆ A := Finset.filter_subset _ _
    have hS_eq : E.value i S = E.value i A := Finset.sum_subset hS (fun c hc hcn =>
      le_antisymm (le_of_not_gt (fun hp => hcn (Finset.mem_filter.mpr ⟨hc, hp⟩)))
        (E.utility_nonneg i c))
    have hScap : E.value i S ≤ (S.card : ℝ) * h := by
      change (∑ c ∈ S, E.utility i c) ≤ _
      calc
        _ ≤ ∑ _c ∈ S, h := Finset.sum_le_sum (fun c hc => (hA c (hS hc)).2)
        _ = _ := by simp
    have hpos : 0 < E.value i A := by linarith only [hz, hT, hTW, hbetter]
    have hhpos : 0 < h := by
      by_contra! hn
      have hc := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ S.card by positivity) hn
      linarith only [hc, hScap, hS_eq, hpos]
    have hcard : (6 : ℝ) ≤ S.card := by
      apply le_of_not_gt
      intro h
      have hm := mul_lt_mul_of_pos_right h hhpos
      linarith only [hm, hScap, hS_eq, htotal, hz]
    have hsd : (∑ c ∈ S, phaseLambda * d) ≤ ∑ c ∈ S, Q c :=
      Finset.sum_le_sum (fun c hc => hstrict c (hAc c (hS hc)) hzZ (Finset.mem_filter.mp hc).2)
    have hS₇ : 7 * d ≤ ∑ c ∈ S, phaseLambda * d := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hp : 0 ≤ phaseLambda * d := by norm_num [phaseLambda]; positivity
      have hc := mul_le_mul_of_nonneg_right hcard hp
      norm_num [phaseLambda] at hc ⊢
      nlinarith only [hc, hd]
    exact (hS₇.trans hsd).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS (fun c _ _ => hQ c))

private theorem completionGain_anti_left {U V t : ℝ} (hU : 0 ≤ U) (hUV : U ≤ V) :
    completionGain V t ≤ completionGain U t := by
  by_cases ht : 0 < t
  · simp only [completionGain, if_pos ht]
    exact min_le_min_left _ (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) ht.le) (add_pos_of_nonneg_of_pos hU ht) (add_le_add_left hUV t))
  · simp [completionGain, ht]

private theorem extend_for_exactSize (E : Election n m) {Y : Finset (Fin m)} (hY : E.feasible Y) :
    ∃ W, Y ⊆ W ∧ E.feasible W ∧
      ∀ k : ℕ, E.unitCosts → E.budget = k → k ≤ m → W.card = k := by
  by_cases hsize : ∃ k : ℕ, E.unitCosts ∧ E.budget = k ∧ k ≤ m
  · obtain ⟨k, hunit, hbudget, hkm⟩ := hsize
    have hcard : Y.card ≤ k := by
      have h : (Y.card : ℝ) ≤ (k : ℝ) := by
        rw [← E.costOf_eq_card hunit Y, ← hbudget]
        exact hY
      exact_mod_cast h
    obtain ⟨W, hsub, _, hW⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ Y) hcard (by simpa using hkm : k ≤ (Finset.univ : Finset (Fin m)).card)
    refine ⟨W, hsub, ?_, fun k' _ hb' _ => ?_⟩
    · change E.costOf W ≤ E.budget
      rw [E.costOf_eq_card hunit W, hW, hbudget]
    · rw [hW]
      exact_mod_cast hbudget.symm.trans hb'
  · exact ⟨Y, le_rfl, hY, fun k hunit hb hk => (hsize ⟨k, hunit, hb, hk⟩).elim⟩

private theorem exists_trial_completion (E : Election n m) {W₀ : Finset (Fin m)} {q B : ℝ}
    (hcost : E.costOf W₀ ≤ B) (hB : B < E.leastInfeasibleCost)
    (hq : 0 ≤ q) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hν : (∑ i, d i) ≤ q * (B - E.costOf W₀)) :
    ∃ (W : Finset (Fin m)) (Q : Fin n → Fin m → ℝ),
      W₀ ⊆ W ∧ E.feasible W ∧
      (∀ k : ℕ, E.unitCosts → E.budget = k → k ≤ m → W.card = k) ∧
      (∀ i c, 0 ≤ Q i c) ∧ (∀ i, ∀ c ∈ W, Q i c = 0) ∧
      (∀ c, (∑ i, Q i c) ≤ completionConstant * q * E.cost c) ∧
      (∀ i, ∀ c ∉ W, d i * completionGain (E.value i (W \ W₀)) (E.utility i c) ≤ Q i c) ∧
      (∀ i, ∀ c ∉ W, E.value i (W \ W₀) = 0 → 0 < E.utility i c → phaseLambda * d i ≤ Q i c) := by
  classical
  let ν := ∑ i, d i
  let K := B - E.costOf W₀
  let D := (Finset.univ : Finset (Fin m)) \ W₀
  have hK : 0 ≤ K := sub_nonneg.mpr hcost
  have hν₀ : 0 ≤ ν := Finset.sum_nonneg (fun i _ => hd i)
  have hR : ∃ R : WeightedCompletion E D K d, R.Strict := by
    by_cases hνp : 0 < ν
    · have hKp : 0 < K := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hq h)) (hνp.trans_le hν)
      exact exists_strictWeightedCompletion E D hKp d hd
    · have hzero : ν = 0 := le_antisymm (le_of_not_gt hνp) hν₀
      have hi (i : Fin n) : d i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).1 hzero i (Finset.mem_univ i)
      refine ⟨{
        selected := ∅, price := fun _ _ => 0, subset := Finset.empty_subset _
        cost_le := by simpa [Election.costOf] using hK
        price_nonneg := fun _ _ => le_rfl
        price_support := fun _ _ _ => rfl
        price_ge := fun i c _ => by simp [hi i]
        price_cap := fun _ _ hh => (hh.ne' hzero).elim
        zero_weight := fun _ => ⟨rfl, fun _ _ => rfl⟩ }, ?_⟩
      intro i c _ _ _
      simp [hi i]
  obtain ⟨R, hStrict⟩ := hR
  let Y := W₀ ∪ R.selected
  have hD : Disjoint W₀ R.selected := Finset.disjoint_left.mpr (fun c hW hR =>
    (Finset.mem_sdiff.mp (R.subset hR)).2 hW)
  have hY : E.costOf Y ≤ B := by
    have hy : E.costOf Y = E.costOf W₀ + E.costOf R.selected := Finset.sum_union hD
    have hle := R.cost_le
    change E.costOf R.selected ≤ B - E.costOf W₀ at hle
    linarith only [hy, hle]
  obtain ⟨W, hYW, hW, hSize⟩ := extend_for_exactSize E
    (E.feasible_of_costOf_lt_leastInfeasibleCost (hY.trans_lt hB))
  have hW₀ : W₀ ⊆ W := Finset.subset_union_left.trans hYW
  have hRsub : R.selected ⊆ W := Finset.subset_union_right.trans hYW
  have hZsub : R.selected ⊆ W \ W₀ := fun c hc =>
    Finset.mem_sdiff.mpr ⟨hRsub hc, (Finset.mem_sdiff.mp (R.subset hc)).2⟩
  have hZval (i : Fin n) : E.value i R.selected ≤ E.value i (W \ W₀) :=
    Finset.sum_le_sum_of_subset_of_nonneg hZsub (fun c _ _ => E.utility_nonneg i c)
  have hout (c : Fin m) (hc : c ∉ W) : c ∈ D \ R.selected :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun h => hc (hW₀ h)⟩,
      fun h => hc (hRsub h)⟩
  let Q (i : Fin n) (c : Fin m) := if c ∈ W then 0 else R.price i c
  refine ⟨W, Q, hW₀, hW, hSize, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c
    by_cases hc : c ∈ W
    · simp [Q, hc]
    · simpa [Q, hc] using R.price_nonneg i c
  · intro i c hc
    simp [Q, hc]
  · intro c
    have hc₀ : 0 ≤ completionConstant * q * E.cost c := by
      have h₁ : 0 ≤ completionConstant := by norm_num [completionConstant]
      have hcost := E.cost_pos c
      positivity
    by_cases hc : c ∈ W
    · simpa [Q, hc] using hc₀
    · by_cases hνp : 0 < ν
      · have hKp : 0 < K := by
          by_contra! hp
          exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hq hp)) (hνp.trans_le hν)
        have hdiv : ν / K ≤ q := (div_le_iff₀ hKp).2 hν
        have hmono : completionConstant * ν / K * E.cost c ≤ completionConstant * q * E.cost c := by
          have h₀ : 0 ≤ completionConstant := by norm_num [completionConstant]
          have h := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv h₀) (E.cost_pos c).le
          simpa only [mul_div_assoc] using h
        simpa [Q, hc] using ((R.price_cap c (hout c hc) hνp).le.trans hmono)
      · have hνz : ν = 0 := le_antisymm (le_of_not_gt hνp) hν₀
        have hzero := (R.zero_weight hνz).2
        simpa [Q, hc, hzero] using hc₀
  · intro i c hc
    have hg := completionGain_anti_left (E.value_nonneg i R.selected) (hZval i)
      (t := E.utility i c)
    have hp := mul_le_mul_of_nonneg_left hg (hd i)
    exact hp.trans (by simpa [Q, hc] using R.price_ge i c (hout c hc))
  · intro i c hc hz hu
    have hval : E.value i R.selected = 0 :=
      le_antisymm ((hZval i).trans hz.le) (E.value_nonneg i R.selected)
    simpa [Q, hc] using hStrict i c (hout c hc) hval hu

private theorem lindahl_six_of_combined_prices (E : Election n m) {W : Finset (Fin m)}
    {q : ℝ} (hW : E.feasible W) (hbudget : E.rate .droop * E.costOf W ≤ n)
    (hslack : (7559 / 7560 : ℝ) * q ≤ E.rate .droop)
    (P Q : Fin n → Fin m → ℝ) (β : Fin n → ℝ)
    (hP₀ : ∀ i c, 0 ≤ P i c) (hQ₀ : ∀ i c, 0 ≤ Q i c)
    (hPcap : ∀ c, (∑ i, P i c) ≤ q * E.cost c)
    (hQcap : ∀ c, (∑ i, Q i c) ≤ completionConstant * q * E.cost c)
    (hProws : ∀ i, (∑ c ∈ W, P i c) ≤ 1)
    (hQselected : ∀ i, ∀ c ∈ W, Q i c = 0)
    (hPprice : ∀ i T, E.value i W < E.value i T →
      6 * (E.value i W + E.favoriteIn i W T) ≤ E.value i T →
      (27 / 8 : ℝ) * β i < ∑ c ∈ T, P i c)
    (hQprice : ∀ i T, E.value i W < E.value i T →
      6 * (E.value i W + E.favoriteIn i W T) ≤ E.value i T →
      7 * (1 - β i) ≤ ∑ c ∈ T, Q i c) : E.lindahl1 6 W := by
  classical
  let p (i : Fin n) (c : Fin m) := (8 / 27 : ℝ) * P i c + (1 / 7) * Q i c
  have hp₀ (i : Fin n) (c : Fin m) : 0 ≤ p i c := by
    dsimp [p]
    have hP := hP₀ i c
    have hQ := hQ₀ i c
    positivity
  have hpCap (c : Fin m) : (∑ i, p i c) ≤ E.rate .droop * E.cost c := by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_right hslack (E.cost_pos c).le
    have hQ := hQcap c
    norm_num [completionConstant] at hQ
    linarith only [h, hPcap c, hQ]
  have hpRows (i : Fin n) : (∑ c ∈ W, p i c) ≤ 1 := by
    have hzero : ∑ c ∈ W, Q i c = 0 := Finset.sum_eq_zero (hQselected i)
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero]
    linarith only [hProws i]
  obtain ⟨p', hle, hout, hcol, hrow⟩ := fund_committee p hp₀ hpCap hpRows hbudget
  refine ⟨hW, p', fun i c => (hp₀ i c).trans (hle i c), hrow, hcol, ?_, ?_⟩
  · intro c hc
    rw [Finset.sum_congr rfl (fun i _ => hout i c hc)]
    exact hpCap c
  · intro i T hstrict hweak
    have hprice : 1 < ∑ c ∈ T, p i c := by
      simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hPprice i T hstrict hweak, hQprice i T hstrict hweak]
    exact hprice.trans_le (Finset.sum_le_sum (fun c _ => hle i c))

/-- Price combination once ordered winners supply feasible, stable systems and leave
enough budget for the remaining voter weights. -/
theorem exists_simultaneous_droop_of_orderedFamily (E : Election n m) {φ : ℝ}
    (hφ : E.IsPhantom φ)
    (hfamily : ∀ q : ℝ, 0 < q → ∃ (W : Finset (Fin m))
      (P : PaymentSystem E q W (E.phantomReserve φ W)),
      E.OrderedWinner q φ W P ∧ P.Stable (fun _ => 1) ∧ q * E.costOf W ≤ n ∧
        q * E.costOf W ≤ ∑ i, orderedExpenditureWeight P i) :
    ∃ W, E.additamentCorePlus .droop 1 W ∧ E.lindahl1 6 W ∧
      E.coreUpToOne .droop W ∧ E.justifiedCore .droop 6 W ∧
      (E.approval → E.approvalCorePlus .droop W) ∧
      ∀ k : ℕ, E.unitCosts → E.budget = k → k ≤ m → W.card = k := by
  classical
  by_cases hall : E.feasible Finset.univ
  · have hp := univ_additamentCorePlus hall (q := .droop)
    have hL := univ_lindahl_of_feasible E (6 : ℝ) hall
    refine ⟨Finset.univ, hp, hL, E.coreUpToOne_of_additamentCore (E.additamentCore_of_plus hp),
      E.justifiedCore_of_lindahl1 hL .droop, fun h => (E.approval_plus_iff h .droop _).1 hp,
      ?_⟩
    intro k hu hb hk
    have hc : ((Finset.univ : Finset (Fin m)).card : ℝ) ≤ k := by
      rw [← E.costOf_eq_card hu, ← hb]
      exact hall
    have hc' : (Finset.univ : Finset (Fin m)).card ≤ k := by exact_mod_cast hc
    exact Nat.le_antisymm hc' (by simpa using hk)
  let b := E.leastInfeasibleCost
  have hb' : E.budget < b := E.budget_lt_leastInfeasibleCost hall
  have hb : 0 < b := E.budget_pos.trans hb'
  have hn : (0 : ℝ) < n := by exact_mod_cast E.voters_pos
  have hRate : E.rate .droop = (n : ℝ) / b := rfl
  have hRatePos : 0 < E.rate .droop := by
    rw [hRate]
    exact div_pos hn hb
  obtain ⟨B, _, hB, hLim⟩ := exists_budget_approach hb'
  let q := fun j => (n : ℝ) / B j
  have hBpos (j : ℕ) : 0 < B j := E.budget_pos.trans_le (hB j).1
  have hqpos (j : ℕ) : 0 < q j := div_pos hn (hBpos j)
  have hqB (j : ℕ) : q j * B j = n := div_mul_cancel₀ _ (hBpos j).ne'
  choose X P hWinner hStable hCap hRelease using (fun j : ℕ => hfamily (q j) (hqpos j))
  have hc (j : ℕ) : E.costOf (X j) ≤ B j := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_left h (hqpos j)
    exact (not_lt_of_ge (hCap j)) (by rwa [hqB] at h')
  have hex : ∃ᶠ j : ℕ in Filter.atTop, ∃ W : Finset (Fin m), X j = W :=
    Filter.Frequently.of_forall (fun j => ⟨X j, rfl⟩)
  obtain ⟨W₀, hfrequent⟩ :=
    (Filter.frequently_exists (p := fun (W : Finset (Fin m)) (j : ℕ) => X j = W)).mp hex
  have hW₀ : E.feasible W₀ := by
    obtain ⟨j, hj⟩ := hfrequent.exists
    apply E.feasible_of_costOf_lt_leastInfeasibleCost
    rw [← hj]
    exact (hc j).trans_lt (hB j).2
  have hqLim : Filter.Tendsto q Filter.atTop (nhds (E.rate .droop)) := by
    rw [hRate]
    exact tendsto_const_nhds.div hLim hb.ne'
  have hplus := droop_limit_of_stable_systems hφ hW₀ hqLim (hfrequent.mono (fun j hj => by
    rw [← hj]
    exact ⟨P j, hStable j⟩))
  have hqNear : ∀ᶠ j in Filter.atTop, (7559 / 7560 : ℝ) * q j < E.rate .droop := by
    have hlimit : Tendsto (fun j => (7559 / 7560 : ℝ) * q j) atTop
        (nhds ((7559 / 7560 : ℝ) * E.rate .droop)) := tendsto_const_nhds.mul hqLim
    apply (tendsto_order.mp hlimit).2
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (show (7559 / 7560 : ℝ) < 1 by norm_num) hRatePos
  obtain ⟨j, hslack, hj⟩ := (hqNear.and_frequently hfrequent).exists
  let β (i : Fin n) := orderedExpenditureWeight (P j) i
  let d (i : Fin n) := 1 - β i
  have hd (i : Fin n) : 0 ≤ d i := sub_nonneg.mpr (min_le_left _ _)
  have hν : (∑ i, d i) ≤ q j * (B j - E.costOf (X j)) := by
    have hs : (∑ i, d i) = (n : ℝ) - ∑ i, β i := by
      simp [d, Finset.sum_sub_distrib]
    rw [hs, mul_sub, hqB]
    exact sub_le_sub_left (hRelease j) _
  obtain ⟨W, Q, hsub, hW, hsize, hQ₀, hQrow, hQcap, hQind, hQstrict⟩ :=
    exists_trial_completion E (hc j) (hB j).2 (hqpos j).le d hd hν
  have hWplus : E.additamentCorePlus .droop 1 W := hplus W (hj ▸ hsub) hW
  obtain ⟨p, hp₀, hpOld, hpZ, hpCap, hpPrice⟩ :=
    exists_joint_preliminary_prices hφ (hWinner j) hsub
  have hpRows (i : Fin n) : (∑ c ∈ W, p i c) ≤ 1 := by
    rw [← Finset.sum_subset hsub (f := fun c => p i c) (fun c hc hOld =>
      hpZ i c (Finset.mem_sdiff.mpr ⟨hc, hOld⟩))]
    rw [Finset.sum_congr rfl (fun c hc => hpOld i c hc)]
    linarith only [(P j).budget i, (P j).reserve_nonneg i]
  have hbudget : E.rate .droop * E.costOf W ≤ n := by
    have hcW : E.costOf W ≤ b := hW.trans hb'.le
    rw [hRate]
    exact (mul_le_mul_of_nonneg_left hcW (div_nonneg hn.le hb.le)).trans_eq
      (div_mul_cancel₀ _ hb.ne')
  have hQPrice (i : Fin n) (T : Finset (Fin m)) (hs : E.value i W < E.value i T)
      (hh : 6 * (E.value i W + E.favoriteIn i W T) ≤ E.value i T) :
      7 * (1 - β i) ≤ ∑ c ∈ T, Q i c :=
    strict_completion_price_six Finset.sdiff_subset (hd i) (Q i)
      (hQ₀ i) (hQind i) (hQstrict i) T hs hh
  have hL := lindahl_six_of_combined_prices E hW hbudget hslack.le p Q β
    hp₀ hQ₀ hpCap hQcap hpRows hQrow hpPrice hQPrice
  exact ⟨W, hWplus, hL, E.coreUpToOne_of_additamentCore (E.additamentCore_of_plus hWplus),
    E.justifiedCore_of_lindahl1 hL .droop, fun h => (E.approval_plus_iff h .droop W).1 hWplus, hsize⟩


theorem exists_simultaneous_droop (E : Election n m) :
    ∃ W, E.additamentCorePlus .droop 1 W ∧ E.lindahl1 6 W ∧
      E.coreUpToOne .droop W ∧ E.justifiedCore .droop 6 W ∧
      (E.approval → E.approvalCorePlus .droop W) ∧
      ∀ k : ℕ, E.unitCosts → E.budget = k → k ≤ m → W.card = k := by
  obtain ⟨φ, hφ⟩ := E.exists_phantom
  apply exists_simultaneous_droop_of_orderedFamily E hφ
  intro q hq
  obtain ⟨W, P, hP⟩ := exists_orderedWinner E hq.le hφ
  have hrelease : q * E.costOf W ≤ ∑ i, orderedExpenditureWeight P i :=
    orderedWinner_budget_release hφ hP
  have hcap : q * E.costOf W ≤ n := by
    refine hrelease.trans ?_
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => min_le_left _ _)
      _ = _ := by simp
  exact ⟨W, P, hP, orderedWinner_stable hφ hP, hcap, hrelease⟩

end

end AdditamentPB
