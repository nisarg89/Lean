import AdditamentCore.Proofs.Ordered.ScoreAddition
import Voting.ParticipatoryBudgeting.ReserveExtension

/-! Reserve extension, continuous ordered removal, and the budget release estimate. -/

namespace AdditamentPB

open Finset

variable {n m : ℕ} {E : Election n m} {q φ : ℝ} {W X : Finset (Fin m)} {c d : Fin m}

structure RemovalAmounts (P : PaymentSystem E q W (E.phantomReserve φ W)) where
  d : Fin m
  mem : d ∈ W
  amount : Fin n → Fin m → ℝ
  payment_le_amount : ∀ i c, c ∈ W → P.payment i c ≤ amount i c
  voter_cap : ∀ i, (∑ c ∈ W, amount i c) ≤ 1
  column_cap : ∀ c ∈ W, (∑ i, amount i c) ≤ q * E.cost c
  deficit : (∑ i, amount i d) < q * E.cost d
  recover : ∀ i c, c ∈ W → min (amount i c) (P.rate i * E.utility i c) = P.payment i c
  zero_utility : ∀ i c, c ∈ W → E.utility i c = 0 → amount i c = 0
  full : ∀ i, 0 < E.utility i d → (∑ c ∈ W, amount i c) = 1
  top : ∀ i, 0 < E.utility i d → ∀ c ∈ W, 0 < E.utility i c →
    amount i c / E.utility i c ≤ amount i d / E.utility i d

theorem orderedWinner_extend_amounts (hφ : E.IsPhantom φ)
    {P : PaymentSystem E q W (E.phantomReserve φ W)} (h : E.OrderedWinner q φ W P)
    (hover : (n : ℝ) < q * E.costOf W) : Nonempty (RemovalAmounts P) := by
  obtain ⟨a, hbase, hz, hr, hc, hrec, htop⟩ := reserveExtension P (fun _ => 1)
    (fun c => q * E.cost c)
    (fun i => by linarith only [P.reserve_nonneg i, P.budget i])
    (fun _ => le_rfl) P.cap
    (fun _ hc hdef => orderedWinner_underfunded_payment hφ h hc hdef)
  have hM : (∑ c ∈ W, ∑ i, a i c) ≤ n := by
    rw [sum_comm]
    calc
      (∑ i : Fin n, ∑ c ∈ W, a i c) ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum (fun i _ => hr i)
      _ = n := by simp
  have hd : ∃ d ∈ W, (∑ i, a i d) < q * E.cost d := by
    by_contra! hnone
    have hcost := sum_le_sum hnone
    rw [← mul_sum] at hcost
    exact (not_lt_of_ge (hcost.trans hM)) hover
  obtain ⟨d, hd, hdef⟩ := hd
  exact ⟨⟨d, hd, a, fun i c _ => hbase i c, hr, hc, hdef, hrec,
    fun i c _ => hz i c, fun i hi => (htop d hd hdef i hi).1,
    fun i hi => (htop d hd hdef i hi).2⟩⟩

/-- The rate for a moving removal when the voter values the removed candidate at `s`. -/
noncomputable def movingRate {ι : Type*} [DecidableEq ι] (X : Finset ι) (u a : ι → ℝ)
    (s t : ℝ) : ℝ :=
  clipRate X u a (t + s)

/-- Adding a candidate at an existing offer can only lower the moving rate. Once its
full utility fits within the shift, the new rate is the old rate evaluated at that shift. -/
theorem movingRate_add {ι : Type*} [DecidableEq ι] {X : Finset ι} {u a : ι → ℝ}
    {c : ι} (hc : c ∉ X) (hu : ∀ d ∈ insert c X, 0 ≤ u d)
    {s τ t : ℝ} (hτ : 0 < τ + s) (ht : 0 < t + s) :
    let ψ := movingRate X u a s
    let a' := fun d => if d = c then u c * ψ τ else a d
    let ψ' := movingRate (insert c X) u a' s
    ψ' t ≤ ψ t ∧ (τ ≤ t + u c → ψ' t = ψ (t + u c)) := by
  let ψ := movingRate X u a s
  let a' := fun d => if d = c then u c * ψ τ else a d
  have huX (d) (hd : d ∈ X) : 0 ≤ u d := hu d (mem_insert_of_mem hd)
  have huc : 0 ≤ u c := hu c (mem_insert_self _ _)
  have hsum (r : ℝ) :
      (∑ d ∈ X, min (a' d) (u d * r)) = ∑ d ∈ X, min (a d) (u d * r) := by
    exact sum_congr rfl (fun d hd => by simp [a', ne_of_mem_of_not_mem hd hc])
  change clipRate (insert c X) u a' (t + s) ≤ ψ t ∧
    (τ ≤ t + u c → clipRate (insert c X) u a' (t + s) = ψ (t + u c))
  refine ⟨?_, ?_⟩
  · apply clipRate_le_of_one_le_load hu ht
    have hspec := clipRate_spec (p := a) huX ht
    change (t + s) * ψ t + ∑ d ∈ X, min (a d) (u d * ψ t) = 1 at hspec
    have hnonneg : 0 ≤ min (a' c) (u c * ψ t) := by
      apply le_min
      · simp only [a', ite_true]
        exact mul_nonneg huc (clipRate_pos (p := a) huX hτ).le
      · exact mul_nonneg huc (clipRate_pos (p := a) huX ht).le
    rw [clipLoad, sum_insert hc, hsum]
    linarith
  · intro hshift
    have hle : τ + s ≤ (t + u c) + s := add_le_add hshift le_rfl
    have ht' := hτ.trans_le hle
    have hanti : ψ (t + u c) ≤ ψ τ :=
      (clipRate_strictAnti (p := a) huX).antitoneOn hτ ht' hle
    let r := ψ (t + u c)
    apply clipRate_eq_of_load hu ht
    have hmin : min (a' c) (u c * r) = u c * r := by
      simp only [a', ite_true]
      exact min_eq_right (mul_le_mul_of_nonneg_left hanti huc)
    rw [clipLoad, sum_insert hc, hmin, hsum]
    have hspec := clipRate_spec (p := a) huX ht'
    change ((t + u c) + s) * r + ∑ d ∈ X, min (a d) (u d * r) = 1 at hspec
    nlinarith only [hspec]

private theorem capped_difference_le {a r x δ : ℝ} (hrx : r ≤ x) (hδ : 0 ≤ δ) :
    min a (r - δ) - min a r ≤ min a (x - δ) - min a x := by
  by_cases hx : x ≤ a
  · rw [min_eq_right (sub_le_self _ hδ |>.trans (hrx.trans hx)), min_eq_right (hrx.trans hx),
      min_eq_right ((sub_le_self _ hδ).trans hx), min_eq_right hx]
    linarith
  · have hxa : a ≤ x := le_of_not_ge hx
    by_cases hr : r ≤ a
    · have hm : a - δ ≤ min a (x - δ) :=
        le_min (sub_le_self _ hδ) (sub_le_sub_right hxa δ)
      rw [min_eq_right ((sub_le_self _ hδ).trans hr), min_eq_right hr, min_eq_left hxa]
      linarith
    · rw [min_eq_left (le_of_not_ge hr), min_eq_left hxa]
      exact sub_le_sub_right (min_le_min le_rfl (sub_le_sub_right hrx δ)) _

/-- An added nonnegative clipped amount cannot increase the magnitude of the rate's decrease. -/
theorem movingRate_gap_antitone {ι : Type*} [DecidableEq ι] {X : Finset ι} {u a : ι → ℝ}
    {c : ι} (hc : c ∉ X) (hu : ∀ d ∈ insert c X, 0 ≤ u d)
    {amount s : ℝ} (ha : 0 ≤ amount) :
    let a' := fun d => if d = c then amount else a d
    AntitoneOn (fun t => movingRate X u a s t - movingRate (insert c X) u a' s t)
      {t | 0 < t + s} := by
  let a' := fun d => if d = c then amount else a d
  let ψ := movingRate X u a s
  let ψ' := movingRate (insert c X) u a' s
  change AntitoneOn (fun t => ψ t - ψ' t) {t | 0 < t + s}
  intro t ht t' ht' htime
  change 0 < t + s at ht
  change 0 < t' + s at ht'
  let x₁ := ψ t
  let x₂ := ψ t'
  let y₁ := ψ' t
  let y₂ := ψ' t'
  let δ := x₁ - x₂
  have huX (d : ι) (hd : d ∈ X) : 0 ≤ u d := hu d (mem_insert_of_mem hd)
  have huc : 0 ≤ u c := hu c (mem_insert_self _ _)
  have hδ : 0 ≤ δ := sub_nonneg.mpr
    ((clipRate_strictAnti (p := a) huX).antitoneOn ht ht' (add_le_add htime le_rfl))
  have hδx : x₁ - δ = x₂ := by unfold δ; ring
  have hsame (r : ℝ) : (∑ d ∈ X, min (a' d) (u d * r)) =
      ∑ d ∈ X, min (a d) (u d * r) := by
    exact sum_congr rfl (fun d hd => by simp [a', ne_of_mem_of_not_mem hd hc])
  have hx₁ : (t + s) * x₁ + ∑ d ∈ X, min (a d) (u d * x₁) = 1 :=
    clipRate_spec (p := a) huX ht
  have hx₂ : (t' + s) * x₂ + ∑ d ∈ X, min (a d) (u d * x₂) = 1 :=
    clipRate_spec (p := a) huX ht'
  have hy₁ : clipLoad (insert c X) u a' (t + s) y₁ = 1 := clipRate_spec (p := a') hu ht
  have hy₂ : clipLoad (insert c X) u a' (t' + s) y₂ = 1 := clipRate_spec (p := a') hu ht'
  have hyx : y₁ ≤ x₁ := by
    apply clipRate_le_of_one_le_load hu ht
    rw [clipLoad, sum_insert hc, hsame, ← hx₁]
    have hterm : 0 ≤ min (a' c) (u c * x₁) :=
      le_min (by simpa [a'] using ha) (mul_nonneg huc (clipRate_pos (p := a) huX ht).le)
    linarith
  have hcommon :
      (∑ d ∈ X, min (a d) (u d * (y₁ - δ))) - (∑ d ∈ X, min (a d) (u d * y₁)) ≤
        (∑ d ∈ X, min (a d) (u d * x₂)) - (∑ d ∈ X, min (a d) (u d * x₁)) := by
    simp only [← sum_sub_distrib]
    apply sum_le_sum
    intro d hd
    have hdu := huX d hd
    have h := capped_difference_le (a := a d)
      (mul_le_mul_of_nonneg_left hyx hdu) (mul_nonneg hdu hδ)
    rwa [← mul_sub, ← mul_sub, hδx] at h
  have hadded : min (a' c) (u c * (y₁ - δ)) ≤ min (a' c) (u c * y₁) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ hδ) huc)
  have hweight : (t' - t) * y₁ ≤ (t' - t) * x₁ :=
    mul_le_mul_of_nonneg_left hyx (sub_nonneg.mpr htime)
  have hload : clipLoad (insert c X) u a' (t' + s) (y₁ - δ) ≤ 1 := by
    rw [clipLoad, sum_insert hc, hsame]
    rw [clipLoad, sum_insert hc, hsame] at hy₁
    have hδeq : δ = x₁ - x₂ := rfl
    have hstep : (t' + s) * (y₁ - δ) - (t + s) * y₁ ≤
        (t' + s) * x₂ - (t + s) * x₁ := by
      rw [hδeq]
      nlinarith only [hweight]
    linarith only [hx₁, hx₂, hy₁, hcommon, hadded, hstep]
  have hrate : y₁ - δ ≤ y₂ :=
    (clipLoad_strictMono (p := a') hu ht').le_iff_le.mp (hload.trans_eq hy₂.symm)
  change x₂ - y₂ ≤ x₁ - y₁
  dsimp only [δ] at hrate
  linarith

/-- The money committed to the reserve increases with its effective utility size. -/
theorem movingRate_weighted_mono {ι : Type*} [DecidableEq ι] {X : Finset ι}
    {u a : ι → ℝ} (hu : ∀ d ∈ X, 0 ≤ u d)
    {s t t' : ℝ} (ht : 0 < t + s) (hle : t ≤ t') :
    (t + s) * movingRate X u a s t ≤ (t' + s) * movingRate X u a s t' := by
  have hs : t + s ≤ t' + s := add_le_add hle le_rfl
  have ht' := ht.trans_le hs
  have hrate : movingRate X u a s t' ≤ movingRate X u a s t :=
    (clipRate_strictAnti (p := a) hu).antitoneOn ht ht' hs
  have hpay : (∑ d ∈ X, min (a d) (u d * movingRate X u a s t')) ≤
      ∑ d ∈ X, min (a d) (u d * movingRate X u a s t) :=
    sum_le_sum (fun d hd => min_le_min le_rfl (mul_le_mul_of_nonneg_left hrate (hu d hd)))
  have h := clipRate_spec (p := a) hu ht
  have h' := clipRate_spec (p := a) hu ht'
  unfold movingRate at hpay ⊢
  unfold clipLoad at h h'
  linarith

/-- A fully allocated row has its largest amount-per-utility ratio at the removal origin. -/
theorem movingRate_origin {ι : Type*} [DecidableEq ι] {X : Finset ι} {u a : ι → ℝ}
    (hu : ∀ d ∈ X, 0 ≤ u d) {s H : ℝ} (hs : 0 < s)
    (hmax : ∀ d ∈ X, a d ≤ u d * H) (hbudget : s * H + ∑ d ∈ X, a d = 1) :
    movingRate X u a s 0 = H := by
  unfold movingRate
  rw [zero_add]
  apply clipRate_eq_of_load hu hs
  rw [clipLoad, sum_congr rfl (fun d hd => min_eq_left (hmax d hd))]
  exact hbudget

/-- At removed utility `z`, insert that utility and evaluate each prefix at its shifted size. -/
noncomputable def movingUtility (outside : List ℝ) (ψ : ℝ → ℝ) (z : ℝ) : ℝ := by
  classical
  exact rectangleScore ((z :: outside).mergeSort (· ≥ ·)) (fun t => ψ (t - z))

/-- Evaluating a sorted arrangement is enough to compute the moving utility. -/
theorem movingUtility_of_sorted_perm {out vs : List ℝ} {ψ : ℝ → ℝ} {z : ℝ}
    (h : (z :: out).Perm vs) (hvs : vs.Pairwise (· ≥ ·)) :
    movingUtility out ψ z = rectangleScore vs (fun t => ψ (t - z)) := by
  classical
  let l := z :: out
  have hsorted : (l.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
    List.pairwise_mergeSort' (· ≥ ·) l
  have hp : (l.mergeSort (· ≥ ·)).Perm vs := (List.mergeSort_perm l _).trans h
  have heq := hp.eq_of_pairwise (fun x y _ _ hxy hyx => le_antisymm hyx hxy) hsorted hvs
  change rectangleScore (l.mergeSort (· ≥ ·)) (fun t => ψ (t - z)) = _
  rw [heq]

/-- Along a slab where a shared prefix stays ahead of the moving entry, the
score advantage of the lower clipping rate on that prefix is nondecreasing. -/
theorem rectangleScore_rate_gap_mono {vs : List ℝ} {ψ ψ' : ℝ → ℝ} {x y : ℝ}
    (hxy : x ≤ y) (hgap : AntitoneOn (fun t => ψ t - ψ' t) (Set.Ici 0))
    (hvs : ∀ v ∈ vs, 0 ≤ v)
    (hy : ∀ j : Fin vs.length, y ≤ (vs.take (j.val + 1)).sum) :
    rectangleScore vs (fun t => ψ' (t - x)) - rectangleScore vs (fun t => ψ (t - x)) ≤
      rectangleScore vs (fun t => ψ' (t - y)) - rectangleScore vs (fun t => ψ (t - y)) := by
  have hform (z : ℝ) :
      rectangleScore vs (fun t => ψ' (t - z)) - rectangleScore vs (fun t => ψ (t - z)) =
        ∑ j : Fin vs.length, vs[j] * (ψ ((vs.take (j.val + 1)).sum - z) -
          ψ' ((vs.take (j.val + 1)).sum - z)) := by
    simp only [rectangleScore, neg_sub_neg, ← sum_sub_distrib, ← mul_sub]
  rw [hform x, hform y]
  refine sum_le_sum (fun j _ => ?_)
  have hmass := hy j
  have ht := hgap (Set.mem_Ici.mpr (sub_nonneg.mpr hmass))
    (Set.mem_Ici.mpr (sub_nonneg.mpr (hxy.trans hmass))) (sub_le_sub_left hxy _)
  exact mul_le_mul_of_nonneg_left ht (hvs _ (List.getElem_mem j.isLt))

/-- A descending list can be partitioned between two consecutive utility levels. -/
theorem sorted_interval_split {vs : List ℝ} (hpair : vs.Pairwise (· ≥ ·))
    {x y : ℝ} (hgap : ∀ v ∈ vs, ¬ (x < v ∧ v < y)) :
    ∃ before after : List ℝ, vs = before ++ after ∧
      (∀ v ∈ before, y ≤ v) ∧ (∀ v ∈ after, v ≤ x) := by
  induction vs with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons v vs ih =>
    obtain ⟨hlead, htail⟩ := List.pairwise_cons.mp hpair
    by_cases hv : v ≤ x
    · refine ⟨[], v :: vs, rfl, by simp, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact (hlead w hw).trans hv
    · have hvy := le_of_not_gt (fun h => hgap v (List.mem_cons_self ..) ⟨lt_of_not_ge hv, h⟩)
      obtain ⟨before, after, he, hb, ha⟩ :=
        ih htail (fun w hw => hgap w (List.mem_cons_of_mem _ hw))
      refine ⟨v :: before, after, by simp only [List.cons_append, he], ?_, ha⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hvy
      · exact hb _ hw

/-- Any nonempty prefix has at least the utility of the head if all entries are nonnegative. -/
theorem headD_le_prefix_sum {vs : List ℝ} (hvs : ∀ v ∈ vs, 0 ≤ v)
    (j : Fin vs.length) : vs.headD 0 ≤ (vs.take (j.val + 1)).sum := by
  cases vs with
  | nil => exact Fin.elim0 j
  | cons v vs =>
    simp only [List.headD_cons, List.take_succ_cons, List.sum_cons]
    apply le_add_of_nonneg_right
    exact List.sum_nonneg (fun w hw => hvs w (List.mem_cons_of_mem _ (List.mem_of_mem_take hw)))

private theorem rectangleScore_cons (g : ℝ → ℝ) (v : ℝ) (vs : List ℝ) :
    rectangleScore (v :: vs) g = -(v * g v) + rectangleScore vs (fun t => g (t + v)) := by
  rw [show v :: vs = [v] ++ vs from rfl, rectangleScore_append]
  simp [rectangleScore]

/-- Removing the moving entry from its fixed position leaves an unchanging tail. -/
theorem movingUtility_split_score {out before after : List ℝ} {ψ : ℝ → ℝ} {z : ℝ}
    (hp : out.Perm (before ++ after))
    (hvs : (before ++ z :: after).Pairwise (· ≥ ·)) :
    movingUtility out ψ z = rectangleScore before (fun t => ψ (t - z)) -
      z * ψ before.sum + rectangleScore after (fun t => ψ (t + before.sum)) := by
  have he := movingUtility_of_sorted_perm (ψ := ψ) ((hp.cons z).trans
    List.perm_middle.symm) hvs
  rw [he, rectangleScore_append, rectangleScore_cons]
  rw [show z + before.sum - z = before.sum by ring]
  have htail : (fun t => ψ (t + z + before.sum - z)) = fun t => ψ (t + before.sum) := by
    funext t
    congr 1
    ring
  rw [htail]
  ring

/-- The gain persists on a slab when removing an outside entry behind the moving entry. -/
theorem movingAdd_slab_suffix {out rest before after after' : List ℝ} {ψ ψ' : ℝ → ℝ}
    {x y : ℝ} (hxy : x ≤ y)
    (hgap : AntitoneOn (fun t => ψ t - ψ' t) (Set.Ici 0))
    (hgamma : ψ' before.sum ≤ ψ before.sum)
    (hvs : ∀ v ∈ before, 0 ≤ v) (hy : ∀ v ∈ before, y ≤ v)
    (hOut : out.Perm (before ++ after)) (hRest : rest.Perm (before ++ after'))
    (hOutx : (before ++ x :: after).Pairwise (· ≥ ·))
    (hOuty : (before ++ y :: after).Pairwise (· ≥ ·))
    (hRestx : (before ++ x :: after').Pairwise (· ≥ ·))
    (hResty : (before ++ y :: after').Pairwise (· ≥ ·)) :
    movingUtility rest ψ' x - movingUtility out ψ x ≤
      movingUtility rest ψ' y - movingUtility out ψ y := by
  have hpre (j : Fin before.length) : y ≤ (before.take (j.val + 1)).sum := by
    apply (hy (before.headD 0) ?_).trans (headD_le_prefix_sum hvs j)
    cases before with
    | nil => exact Fin.elim0 j
    | cons v vs => simp
  have hprev := rectangleScore_rate_gap_mono hxy hgap hvs hpre
  have hmid := mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr hgamma)
  rw [movingUtility_split_score hOut hOutx, movingUtility_split_score hOut hOuty,
    movingUtility_split_score hRest hRestx, movingUtility_split_score hRest hResty]
  linarith only [hprev, hmid]

private theorem sorted_head_ge {vs : List ℝ} (h : vs.Pairwise (· ≥ ·))
    {v : ℝ} (hv : v ∈ vs) : v ≤ vs.headD 0 := by
  cases vs with
  | nil => simp at hv
  | cons w ws =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_rfl
    · exact (List.pairwise_cons.mp h).1 _ hv

/-- The head of a descending list is its maximum, with ties preserved in its entries. -/
theorem sorted_head_insert_max {out xs : List ℝ} {z : ℝ}
    (hout : out.Pairwise (· ≥ ·)) (hn : out ≠ []) (hxs : xs.Pairwise (· ≥ ·))
    (h : xs.Perm (z :: out)) : xs.headD 0 = max (out.headD 0) z := by
  have hget {l : List ℝ} (h : l ≠ []) : l.headD 0 ∈ l := by
    cases l with
    | nil => exact (h rfl).elim
    | cons w ws => simp
  have hxs_ne : xs ≠ [] :=
    List.ne_nil_of_mem (h.mem_iff.mpr (List.mem_cons_self (a := z) ..))
  apply le_antisymm
  · rcases List.mem_cons.mp (h.mem_iff.mp (hget hxs_ne)) with he | he
    · exact he.le.trans (le_max_right _ _)
    · exact (sorted_head_ge hout he).trans (le_max_left _ _)
  · exact max_le
      (sorted_head_ge hxs (h.mem_iff.mpr (List.mem_cons_of_mem _ (hget hn))))
      (sorted_head_ge hxs (h.mem_iff.mpr (List.mem_cons_self ..)))

private theorem sorted_insert_between {before after : List ℝ} {z : ℝ}
    (h : (before ++ after).Pairwise (· ≥ ·))
    (hb : ∀ w ∈ before, z ≤ w) (ha : ∀ w ∈ after, w ≤ z) :
    (before ++ z :: after).Pairwise (· ≥ ·) := by
  obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_cons.mpr ⟨ha, hr⟩, ?_⟩
  intro w hw v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hb _ hw
  · exact hcross w hw v hv

/-- Zero entries after the deleted positive utility do not enter the gain formula. -/
theorem rectangleScore_remove_gain_positive {g : ℝ → ℝ} {v : ℝ} {before after : List ℝ}
    (hs : (before ++ v :: after).Pairwise (· ≥ ·)) (hv : 0 < v)
    (hg : AntitoneOn g (Set.Ici ((before ++ v :: after).headD 0)))
    (hcv : ConvexOn ℝ (Set.Ici ((before ++ v :: after).headD 0)) g) :
    v * g ((before ++ v :: after).headD 0) ≤
      rectangleScore (before ++ after) (fun t => g (t + v)) -
        rectangleScore (before ++ v :: after) g := by
  obtain ⟨hbefore, _, hcross⟩ := List.pairwise_append.mp hs
  have hb : ∀ w ∈ before, v ≤ w := fun w hw => hcross w hw v (List.mem_cons_self ..)
  have hs' : (before ++ v :: []).Pairwise (· ≥ ·) := by
    apply sorted_insert_between (by simpa only [List.append_nil]) hb
    simp
  have hp : ∀ w ∈ before ++ v :: [], 0 < w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hv.trans_le (hb w h)
    · simpa using (List.mem_singleton.mp h) ▸ hv
  have hh : (before ++ v :: []).headD 0 = (before ++ v :: after).headD 0 := by
    cases before <;> rfl
  have h := rectangleScore_remove_gain hs' hp (hh.symm ▸ hg) (hh.symm ▸ hcv)
  rw [rectangleScore_remove_formula, hh] at h
  rw [rectangleScore_remove_formula]
  exact h

/-- Removing an outside entry ahead of the moving entry leaves the tail's rates unchanged. -/
theorem movingAdd_slab_prefix {out rest before : List ℝ} {tail : ℝ → List ℝ}
    {ψ ψ' : ℝ → ℝ} {x y v τ : ℝ} (hxy : x ≤ y) (hv : 0 ≤ v)
    (hgap : AntitoneOn (fun t => ψ t - ψ' t) (Set.Ici 0))
    (hanti : AntitoneOn ψ (Set.Ici 0))
    (hshift : ∀ t, 0 ≤ t → τ ≤ t + v → ψ' t = ψ (t + v))
    (hvs : ∀ w ∈ before, 0 ≤ w) (hy : ∀ w ∈ before, y ≤ w)
    (hvlarge : y ≤ v + before.sum)
    (hout : ∀ z ∈ Set.Icc x y, (z :: out).Perm (before ++ v :: tail z) ∧
      (before ++ v :: tail z).Pairwise (· ≥ ·))
    (hrest : ∀ z ∈ Set.Icc x y, (z :: rest).Perm (before ++ tail z) ∧
      (before ++ tail z).Pairwise (· ≥ ·))
    (htail : ∀ z ∈ Set.Icc x y, ∀ j : Fin (tail z).length,
      0 ≤ ((tail z).take (j.val + 1)).sum + before.sum - z ∧
      τ ≤ ((tail z).take (j.val + 1)).sum + before.sum - z + v) :
    movingUtility rest ψ' x - movingUtility out ψ x ≤
      movingUtility rest ψ' y - movingUtility out ψ y := by
  have hpre (j : Fin before.length) : y ≤ (before.take (j.val + 1)).sum := by
    apply (hy (before.headD 0) ?_).trans (headD_le_prefix_sum hvs j)
    cases before with
    | nil => exact Fin.elim0 j
    | cons v vs => simp
  have he (z : ℝ) (hz : z ∈ Set.Icc x y) :
      movingUtility rest ψ' z - movingUtility out ψ z =
        rectangleScore before (fun t => ψ' (t - z)) -
          rectangleScore before (fun t => ψ (t - z)) + v * ψ (v + before.sum - z) := by
    obtain ⟨ho₁, ho₂⟩ := hout z hz
    obtain ⟨hr₁, hr₂⟩ := hrest z hz
    rw [movingUtility_of_sorted_perm hr₁ hr₂, movingUtility_of_sorted_perm ho₁ ho₂,
      rectangleScore_append, rectangleScore_append, rectangleScore_cons]
    have hm :
        rectangleScore (tail z) (fun t => ψ' (t + before.sum - z)) =
          rectangleScore (tail z) (fun t => ψ (t + v + before.sum - z)) := by
      unfold rectangleScore
      congr 1
      apply sum_congr rfl
      intro j _
      dsimp only
      have h := hshift _ (htail z hz j).1 (htail z hz j).2
      rw [h]
      congr 2 <;> ring
    rw [hm]
    ring
  rw [he x ⟨le_rfl, hxy⟩, he y ⟨hxy, le_rfl⟩]
  have hprev := rectangleScore_rate_gap_mono hxy hgap hvs hpre
  have hlast : v * ψ (v + before.sum - x) ≤ v * ψ (v + before.sum - y) := by
    apply mul_le_mul_of_nonneg_left _ hv
    exact hanti (Set.mem_Ici.mpr (sub_nonneg.mpr hvlarge))
      (Set.mem_Ici.mpr (sub_nonneg.mpr (hxy.trans hvlarge))) (sub_le_sub_left hxy _)
  linarith only [hprev, hlast]

/-- With a fixed placement of the moving entry, its score is given by the prefix before it. -/
theorem movingUtility_split_formula (before after : List ℝ) {ψ : ℝ → ℝ} {z : ℝ}
    (hpair : (before ++ z :: after).Pairwise (· ≥ ·)) :
    movingUtility (before ++ after) ψ z = rectangleScore (before ++ after) ψ -
      (z * ψ before.sum + ∑ j : Fin before.length, before[j] *
        (ψ ((before.take (j.val + 1)).sum - z) - ψ ((before.take (j.val + 1)).sum))) := by
  classical
  let desc := fun a b : ℝ => decide (b ≤ a)
  let l := z :: (before ++ after)
  have hsorted : (l.mergeSort desc).Pairwise (· ≥ ·) := by
    have ht (a b c : ℝ) (hab : desc a b) (hbc : desc b c) : desc a c :=
      decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab))
    have htot (a b : ℝ) : desc a b || desc b a := by
      simpa [desc] using le_total b a
    simpa [desc] using List.pairwise_mergeSort ht htot l
  have hp : (l.mergeSort desc).Perm (before ++ z :: after) :=
    (List.mergeSort_perm l desc).trans List.perm_middle.symm
  have heq := hp.eq_of_pairwise (fun x y _ _ hxy hyx => le_antisymm hyx hxy) hsorted hpair
  change rectangleScore (l.mergeSort desc) (fun t => ψ (t - z)) = _
  rw [heq]
  have hform := rectangleScore_remove_formula (fun t => ψ (t - z)) z before after
  simp only [add_sub_cancel_right] at hform
  linarith only [hform]

private theorem removal_tail_bound {ψ : ℝ → ℝ} (hcv : ConvexOn ℝ (Set.Ici 0) ψ)
    {z : ℝ} (hz : 0 ≤ z) (before : List ℝ)
    (hb : ∀ v ∈ before, 0 < v ∧ z ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    (∑ j : Fin before.length, before[j] *
      (ψ (s + (before.take (j.val + 1)).sum - z) -
        ψ (s + (before.take (j.val + 1)).sum))) ≤
      z * (ψ s - ψ (s + before.sum)) := by
  induction before generalizing s with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hv, hlead⟩ := hb v (List.mem_cons_self ..)
    let β := z / v
    have hβ : 0 ≤ β := div_nonneg hz hv.le
    have hβ' : 0 ≤ 1 - β := sub_nonneg.mpr ((div_le_one hv).mpr hlead)
    have hβv : β * v = z := div_mul_cancel₀ _ hv.ne'
    have hs' : 0 ≤ s + v := add_nonneg hs hv.le
    have hmove : β • s + (1 - β) • (s + v) = s + v - z := by
      simp only [smul_eq_mul]
      linear_combination -hβv
    have hcut := hcv.2 hs hs' hβ hβ' (add_sub_cancel ..)
    rw [hmove] at hcut
    simp only [smul_eq_mul] at hcut
    have hcut' := mul_le_mul_of_nonneg_left hcut hv.le
    have h₁ : v * (ψ (s + v - z) - ψ (s + v)) ≤ z * (ψ s - ψ (s + v)) := by
      nlinarith only [hcut', congrArg (· * ψ s) hβv, congrArg (· * ψ (s + v)) hβv]
    have h₂ := ih (fun w hw => hb w (List.mem_cons_of_mem _ hw)) hs'
    simp only [List.length_cons, List.sum_cons, Fin.sum_univ_succ, Fin.getElem_fin,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.take_succ_cons, List.take_zero, List.sum_nil, add_zero, ← add_assoc] at h₂ ⊢
    nlinarith only [h₁, h₂]

theorem movingRemoval_loss {s : ℝ} (hs : 0 ≤ s) {outside : List ℝ}
    (hout : ∀ v ∈ outside, 0 < v) (hne : outside ≠ []) {ψ : ℝ → ℝ}
    (hanti : AntitoneOn ψ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) ψ) :
    movingUtility outside ψ 0 - movingUtility outside ψ s ≤ s * ψ 0 := by
  classical
  let desc := fun a b : ℝ => decide (b ≤ a)
  have htrans (a b c : ℝ) (hab : desc a b) (hbc : desc b c) : desc a c :=
    decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab))
  have htotal (a b : ℝ) : desc a b || desc b a := by
    simpa [desc] using le_total b a
  have hzero : movingUtility outside ψ 0 = rectangleScore (outside.mergeSort desc) ψ := by
    obtain ⟨before, after, hlist, houtside, _⟩ := List.mergeSort_cons htrans htotal 0 outside
    change rectangleScore ((0 :: outside).mergeSort desc) (fun t => ψ (t - 0)) = _
    simp only [sub_zero, hlist, houtside]
    have h := rectangleScore_remove_formula ψ 0 before after
    simp only [add_zero, zero_mul, sub_self, mul_zero, sum_const_zero, zero_add] at h
    exact (sub_eq_zero.mp h).symm
  obtain ⟨before, after, hlist, houtside, hbefore⟩ := List.mergeSort_cons htrans htotal s outside
  have hgood (v : ℝ) (hv : v ∈ before) : 0 < v ∧ s ≤ v := by
    have hm : v ∈ outside := List.mem_mergeSort.mp (houtside.symm ▸ List.mem_append_left after hv)
    have hlt : s < v := by simpa [desc, not_le] using hbefore v hv
    exact ⟨hout v hm, hlt.le⟩
  rw [hzero]
  change rectangleScore (outside.mergeSort desc) ψ -
    rectangleScore ((s :: outside).mergeSort desc) (fun t => ψ (t - s)) ≤ _
  rw [hlist, houtside]
  have hformula := rectangleScore_remove_formula (fun t => ψ (t - s)) s before after
  simp only [add_sub_cancel_right] at hformula
  rw [hformula]
  have htail := removal_tail_bound hconv hs before hgood (s := 0) le_rfl
  simp only [zero_add] at htail
  nlinarith only [htail]

/-- When the moving utility remains below the first entry, the loss can use
the first prefix as the starting point of its telescoping sum. -/
theorem movingRemoval_loss_before_head {s : ℝ} (hs : 0 ≤ s) {outside : List ℝ}
    (hout : ∀ v ∈ outside, 0 < v) (hpair : outside.Pairwise (· ≥ ·))
    (hlead : s < outside.headD 0) {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) ψ) :
    movingUtility outside ψ 0 - movingUtility outside ψ s ≤
      s * ψ (outside.headD 0) + outside.headD 0 *
        (ψ (outside.headD 0 - s) - ψ (outside.headD 0)) := by
  classical
  let desc := fun a b : ℝ => decide (b ≤ a)
  have htrans (a b c : ℝ) (hab : desc a b) (hbc : desc b c) : desc a c :=
    decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab))
  have htotal (a b : ℝ) : desc a b || desc b a := by
    simpa [desc] using le_total b a
  have hsorted : outside.mergeSort desc = outside := List.mergeSort_eq_self _ hpair
  have hzero : movingUtility outside ψ 0 = rectangleScore outside ψ := by
    have hp : (outside ++ [0]).Pairwise (· ≥ ·) :=
      sorted_insert_between (after := []) (by simpa only [List.append_nil] using hpair)
        (fun _ hv => (hout _ hv).le) (by simp)
    have he := movingUtility_split_score (out := outside) (ψ := ψ)
      (by simp : outside.Perm (outside ++ [])) hp
    simpa [rectangleScore] using he
  obtain ⟨before, after, hlist, houtside, hbefore⟩ := List.mergeSort_cons htrans htotal s outside
  have hbpos (v : ℝ) (hv : v ∈ before) : 0 < v ∧ s ≤ v := by
    have hm : v ∈ outside := by
      rw [← hsorted, houtside]
      exact List.mem_append_left _ hv
    have hlt : s < v := by simpa [desc, not_le] using hbefore v hv
    exact ⟨hout v hm, hlt.le⟩
  have hbefore_ne : before ≠ [] := by
    intro hnil
    have hh : outside.headD 0 ≤ s := by
      have hsrt : ((s :: outside).mergeSort desc).Pairwise (· ≥ ·) :=
        List.pairwise_mergeSort' (· ≥ ·) _
      have hout_ne : outside ≠ [] := by
        intro he
        simp [he] at hlead
        exact (not_lt_of_ge hs) hlead
      have hmem : outside.headD 0 ∈ outside := by
        cases outside with
        | nil => exact (hout_ne rfl).elim
        | cons w ws => simp
      have hm : outside.headD 0 ∈ (s :: outside).mergeSort desc :=
        List.mem_mergeSort.mpr (List.mem_cons_of_mem _ hmem)
      have h := sorted_head_ge hsrt hm
      simpa only [hlist, hnil, List.nil_append, List.headD_cons] using h
    exact (not_lt_of_ge hh) hlead
  obtain ⟨a, tail, ha⟩ := List.exists_cons_of_ne_nil hbefore_ne
  subst before
  have hhead : outside.headD 0 = a := by rw [← hsorted, houtside]; rfl
  have ha0 : 0 ≤ a := (hbpos _ (List.mem_cons_self ..)).1.le
  have htail := removal_tail_bound hconv hs tail
    (fun w hw => hbpos w (List.mem_cons_of_mem _ hw)) ha0
  have hg : ((a :: tail) ++ s :: after).Pairwise (· ≥ ·) := by
    have hh : ((s :: outside).mergeSort desc).Pairwise (· ≥ ·) :=
      List.pairwise_mergeSort' (· ≥ ·) _
    rwa [hlist] at hh
  have hsplit := movingUtility_split_formula (ψ := ψ) (a :: tail) after hg
  rw [hsorted] at houtside
  rw [← houtside] at hsplit
  rw [hzero, hsplit, hhead]
  simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
    Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, List.take_succ_cons,
    List.take_zero, List.sum_nil, add_zero, List.sum_cons]
  have hm : s * (ψ a - ψ (a + tail.sum)) = s * ψ a - s * ψ (a + tail.sum) :=
    mul_sub _ _ _
  simp only [Fin.getElem_fin, hm] at htail
  linarith only [htail]

/-- Recovered payments give exactly the original ratio before any utility is removed. -/
theorem movingRate_recovered {t : Fin n → ℝ} (P : PaymentSystem E q W t)
    (hd : d ∈ W) (i : Fin n) {a : Fin m → ℝ}
    (hdPay : P.payment i d = P.rate i * E.utility i d)
    (hrec : ∀ c ∈ W, min (a c) (P.rate i * E.utility i c) = P.payment i c)
    {x : ℝ} (hx : t i ≤ x) :
    movingRate (W.erase d) (E.utility i) a (E.utility i d) x =
      clipRate W (E.utility i) (P.payment i) x := by
  let r := clipRate W (E.utility i) (P.payment i) x
  have hu (c : Fin m) (_ : c ∈ W) := E.utility_nonneg i c
  have hx0 : 0 < x := (P.reserveSize_pos i).trans_le hx
  have hr : r ≤ P.rate i := by
    rw [← clipRate_paymentSystem P i]
    exact (clipRate_strictAnti (p := P.payment i) hu).antitoneOn
      (P.reserveSize_pos i) hx0 hx
  have hsmall (c : Fin m) : E.utility i c * r ≤ P.rate i * E.utility i c := by
    rw [mul_comm (P.rate i)]
    exact mul_le_mul_of_nonneg_left hr (E.utility_nonneg i c)
  have hsame (c : Fin m) (hc : c ∈ W) :
      min (a c) (E.utility i c * r) = min (P.payment i c) (E.utility i c * r) := by
    rw [← hrec c hc, min_assoc, min_eq_right (hsmall c)]
  have hds : min (P.payment i d) (E.utility i d * r) = E.utility i d * r := by
    rw [hdPay, min_eq_right (hsmall d)]
  have hload := clipRate_spec (p := P.payment i) hu hx0
  change clipLoad W (E.utility i) (P.payment i) x r = 1 at hload
  rw [clipLoad, ← W.add_sum_erase (fun c => min (P.payment i c) (E.utility i c * r)) hd, hds] at hload
  unfold movingRate
  apply clipRate_eq_of_load (fun c _ => E.utility_nonneg i c)
    (add_pos_of_pos_of_nonneg hx0 (E.utility_nonneg i d))
  rw [clipLoad]
  rw [sum_congr rfl (fun c hc => hsame c (mem_of_mem_erase hc))]
  linarith only [hload, add_mul x (E.utility i d) r]

theorem movingUtility_zero_sorted {outside : List ℝ} {ψ : ℝ → ℝ}
    (hpair : outside.Pairwise (· ≥ ·)) (hout : ∀ v ∈ outside, 0 ≤ v) :
    movingUtility outside ψ 0 = rectangleScore outside ψ := by
  have hp : (outside ++ [0]).Pairwise (· ≥ ·) :=
    sorted_insert_between (after := []) (by simpa only [List.append_nil] using hpair)
      hout (by simp)
  have he := movingUtility_split_score (out := outside) (ψ := ψ)
    (by simp : outside.Perm (outside ++ [])) hp
  simpa [rectangleScore] using he

noncomputable def movingAddAmount (E : Election n m) (d c : Fin m)
    (X : Finset (Fin m)) (a : Fin n → Fin m → ℝ) (out : Fin n → List ℝ)
    (i : Fin n) (θ : ℝ) : ℝ :=
  let s := E.utility i d
  let z := θ * s
  E.utility i c * movingRate X (E.utility i) (a i) s (max ((out i).headD 0) z - z)

/-- Comparing endpoints of intervals with no interior breakpoint suffices for monotonicity
through a finite list of breakpoints. -/
theorem monotoneOn_of_finite_breakpoints {lo hi : ℝ} {f : ℝ → ℝ} (breaks : Finset ℝ)
    (hstep : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, a ≤ b →
      (∀ c ∈ breaks, ¬ c ∈ Set.Ioo a b) → f a ≤ f b) :
    MonotoneOn f (Set.Icc lo hi) := by
  classical
  let between := fun a b => breaks.filter (fun c => a < c ∧ c < b)
  have h (k : ℕ) : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, a ≤ b →
      (between a b).card ≤ k → f a ≤ f b := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha b hb hab hk
      by_cases hn : (between a b).Nonempty
      · obtain ⟨c, hc⟩ := hn
        obtain ⟨_, hac, hcb⟩ := mem_filter.mp hc
        have hc' : c ∈ Set.Icc lo hi := ⟨ha.1.trans hac.le, hcb.le.trans hb.2⟩
        have hlSub : between a c ⊂ between a b := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨hxS, hax, hxc⟩ := mem_filter.mp hx
            exact mem_filter.mpr ⟨hxS, hax, hxc.trans hcb⟩
          · intro heq
            have hbad : c ∈ between a c := heq.symm ▸ hc
            exact (lt_irrefl c) (mem_filter.mp hbad).2.2
        have hrSub : between c b ⊂ between a b := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨hxS, hcx, hxb⟩ := mem_filter.mp hx
            exact mem_filter.mpr ⟨hxS, hac.trans hcx, hxb⟩
          · intro heq
            have hbad : c ∈ between c b := heq.symm ▸ hc
            exact (lt_irrefl c) (mem_filter.mp hbad).2.1
        exact (ih _ ((card_lt_card hlSub).trans_le hk) a ha c hc' hac.le le_rfl).trans
          (ih _ ((card_lt_card hrSub).trans_le hk) c hc' b hb hcb.le le_rfl)
      · exact hstep a ha b hb hab (fun c hc hci => hn ⟨c, mem_filter.mpr ⟨hc, hci.1, hci.2⟩⟩)
  intro a ha b hb hab
  exact h _ a ha b hb hab le_rfl

/-- Adding a candidate at a fixed clipping rate cannot lose score advantage
as the moving entry crosses the finitely many outside utility levels. -/
theorem movingUtility_gain_monotone {out rest : List ℝ} {ψ ψ' : ℝ → ℝ}
    {v τ : ℝ} (hv : 0 < v) (hτ : τ ≤ out.headD 0)
    (hpos : ∀ w ∈ out, 0 ≤ w) (hout : out.Pairwise (· ≥ ·))
    (hperm : out.Perm (v :: rest))
    (hanti : AntitoneOn ψ (Set.Ici 0))
    (hgap : AntitoneOn (fun t => ψ t - ψ' t) (Set.Ici 0))
    (hgamma : ∀ t, 0 ≤ t → ψ' t ≤ ψ t)
    (hshift : ∀ t, 0 ≤ t → τ ≤ t + v → ψ' t = ψ (t + v))
    {lo hi : ℝ} (hlo : 0 ≤ lo) :
    MonotoneOn (fun z => movingUtility rest ψ' z - movingUtility out ψ z) (Set.Icc lo hi) := by
  classical
  apply monotoneOn_of_finite_breakpoints out.toFinset
  intro x hx y hy hxy hbreak
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  obtain ⟨pre, suf, hsplit, hpre, hsuf⟩ := sorted_interval_split hout
    (fun w hw hm => hbreak w (List.mem_toFinset.mpr hw) hm)
  have hvout : v ∈ out := hperm.mem_iff.mpr (List.mem_cons_self ..)
  have hvcut : v ∈ pre ++ suf := hsplit ▸ hvout
  have hcut : (pre ++ suf).Pairwise (· ≥ ·) := hsplit ▸ hout
  have hknown (w : ℝ) (hw : w ∈ pre ++ suf) : 0 ≤ w := hpos w (hsplit.symm ▸ hw)
  have hpin (w : ℝ) (hw : w ∈ pre) : 0 ≤ w := hknown w (List.mem_append_left _ hw)
  have hsave (z : ℝ) (hz : z ∈ Set.Icc x y) :
      (pre ++ z :: suf).Pairwise (· ≥ ·) :=
    sorted_insert_between hcut
      (fun w hw => hz.2.trans (hpre w hw)) (fun w hw => (hsuf w hw).trans hz.1)
  rcases List.mem_append.mp hvcut with hbefore | hafter
  · obtain ⟨before, mid, he⟩ := List.append_of_mem hbefore
    have hrewrite : out = before ++ v :: (mid ++ suf) := by
      simp only [hsplit, he, List.append_assoc, List.cons_append]
    have hsortedRest : ((before ++ mid) ++ suf).Pairwise (· ≥ ·) := by
      have hsub : List.Sublist (before ++ (mid ++ suf)) out :=
        hrewrite.symm ▸ (List.sublist_cons_self v (mid ++ suf)).append_left before
      simpa only [List.append_assoc] using hout.sublist hsub
    have hpRest : rest.Perm ((before ++ mid) ++ suf) := by
      have h : out.Perm (v :: (before ++ mid) ++ suf) := by
        rw [hrewrite]
        simpa only [List.append_assoc, List.cons_append] using
          (List.perm_middle (a := v) (l₁ := before) (l₂ := mid ++ suf))
      exact (hperm.symm.trans h).cons_inv
    have hbeforePos (w : ℝ) (hw : w ∈ before) : 0 ≤ w := hpin w
      (he.symm ▸ List.mem_append_left _ hw)
    have hbeforeBig (w : ℝ) (hw : w ∈ before) : y ≤ w := hpre w
      (he.symm ▸ List.mem_append_left _ hw)
    have hmidBig (w : ℝ) (hw : w ∈ mid) : y ≤ w := hpre w
      (he.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw))
    have hmidPos (w : ℝ) (hw : w ∈ mid) : 0 ≤ w := hpin w
      (he.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw))
    have hbeforeSum : 0 ≤ before.sum := List.sum_nonneg hbeforePos
    have hvBig : y ≤ v := hpre v hbefore
    have hhead : out.headD 0 ≤ before.sum + v := by
      rw [hrewrite]
      cases before with
      | nil => simpa
      | cons w ws =>
        simp only [List.cons_append, List.headD_cons, List.sum_cons]
        have hs : 0 ≤ ws.sum := List.sum_nonneg (fun w hw =>
          hbeforePos w (List.mem_cons_of_mem _ hw))
        linarith only [hs, hv]
    apply movingAdd_slab_prefix hxy.le hv.le hgap hanti hshift hbeforePos
      hbeforeBig (hvBig.trans (le_add_of_nonneg_right hbeforeSum))
      (tail := fun z => mid ++ z :: suf)
    · intro z hz
      constructor
      · have h : (z :: out).Perm (pre ++ z :: suf) :=
          (List.Perm.cons z (hsplit ▸ List.Perm.refl out)).trans List.perm_middle.symm
        simpa only [he, List.append_assoc, List.cons_append] using h
      · simpa only [he, List.append_assoc, List.cons_append] using hsave z hz
    · intro z hz
      constructor
      · simpa only [List.append_assoc] using (hpRest.cons z).trans List.perm_middle.symm
      · have hh : ((before ++ mid) ++ z :: suf).Pairwise (· ≥ ·) :=
          sorted_insert_between hsortedRest (fun w hw => hz.2.trans (by
            rcases List.mem_append.mp hw with hw | hw
            · exact hbeforeBig w hw
            · exact hmidBig w hw)) (fun w hw => (hsuf w hw).trans hz.1)
        simpa only [List.append_assoc] using hh
    · intro z hz j
      have hz₀ : 0 ≤ z := hlo.trans (hx.1.trans hz.1)
      have hA (w : ℝ) (hw : w ∈ mid ++ z :: suf) : 0 ≤ w := by
        rcases List.mem_append.mp hw with hm | hw
        · exact hmidPos w hm
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hz₀
          · exact hknown w (List.mem_append_right _ hw)
      have hhd : z ≤ (mid ++ z :: suf).headD 0 := by
        cases mid with
        | nil => exact le_rfl
        | cons w ws => exact hz.2.trans (hmidBig w (List.mem_cons_self ..))
      have hsum := hhd.trans (headD_le_prefix_sum hA j)
      constructor
      · linarith only [hsum, hbeforeSum]
      · linarith only [hsum, hτ, hhead]
  · obtain ⟨before, after, he⟩ := List.append_of_mem hafter
    have hrewrite : out = (pre ++ before) ++ v :: after := by
      simp only [hsplit, he, List.append_assoc]
    have hsortedRest : (pre ++ (before ++ after)).Pairwise (· ≥ ·) := by
      have hsub : List.Sublist ((pre ++ before) ++ after) out :=
        hrewrite.symm ▸ (List.sublist_cons_self v after).append_left (pre ++ before)
      simpa only [List.append_assoc] using hout.sublist hsub
    have hpRest : rest.Perm (pre ++ (before ++ after)) := by
      have h : out.Perm (v :: pre ++ (before ++ after)) := by
        rw [hrewrite, ← List.append_assoc]
        exact List.perm_middle
      exact (hperm.symm.trans h).cons_inv
    have hRestSave (z : ℝ) (hz : z ∈ Set.Icc x y) :
        (pre ++ z :: (before ++ after)).Pairwise (· ≥ ·) :=
      sorted_insert_between hsortedRest (fun w hw => hz.2.trans (hpre w hw))
        (fun w hw => (hsuf w (he.symm ▸ (List.mem_append.mp hw).elim
          (List.mem_append_left _) (fun hw => List.mem_append_right _ (List.mem_cons_of_mem _ hw)))).trans hz.1)
    exact movingAdd_slab_suffix hxy.le hgap (hgamma _ (List.sum_nonneg hpin))
      hpin hpre (hsplit ▸ List.Perm.refl out) hpRest
      (hsave x ⟨le_rfl, hxy.le⟩) (hsave y ⟨hxy.le, le_rfl⟩)
      (hRestSave x ⟨le_rfl, hxy.le⟩) (hRestSave y ⟨hxy.le, le_rfl⟩)

theorem movingAddition_persistence {ι : Type*} [DecidableEq ι] {X : Finset ι} {u a : ι → ℝ}
    {c : ι} (hc : c ∉ X) (hu : ∀ d ∈ insert c X, 0 ≤ u d)
    {s z₀ : ℝ} (hz₀ : 0 ≤ z₀) (hz₁ : z₀ ≤ s) {out rest : List ℝ}
    (hpos : ∀ v ∈ out, 0 < v) (hout : out.Pairwise (· ≥ ·))
    (hperm : out.Perm (u c :: rest)) (hvc : 0 < u c) :
    let ψ := movingRate X u a s
    let offer := u c * ψ (max (out.headD 0) z₀ - z₀)
    let ψ' := movingRate (insert c X) u (fun e => if e = c then offer else a e) s
    movingUtility rest ψ' s - movingUtility out ψ s ≥
      movingUtility rest ψ' z₀ - movingUtility out ψ z₀ := by
  rcases hz₁.eq_or_lt with h | h
  · rw [h]
  · let v := u c
    let ψ := movingRate X u a s
    let τ := max (out.headD 0) z₀ - z₀
    let offer := v * ψ τ
    let a' := fun e => if e = c then offer else a e
    let ψ' := movingRate (insert c X) u a' s
    change movingUtility rest ψ' z₀ - movingUtility out ψ z₀ ≤
      movingUtility rest ψ' s - movingUtility out ψ s
    have hs := hz₀.trans_lt h
    have huX : ∀ d ∈ X, 0 ≤ u d := fun d hd => hu d (mem_insert_of_mem hd)
    have ht (t : ℝ) (ht : 0 ≤ t) : 0 < t + s := add_pos_of_nonneg_of_pos ht hs
    have hτ : 0 ≤ τ := sub_nonneg.mpr (le_max_right _ _)
    have hτhead : τ ≤ out.headD 0 := by
      have hhead : 0 ≤ out.headD 0 := by
        cases out with
        | nil => exact le_rfl
        | cons w ws => exact (hpos _ (List.mem_cons_self ..)).le
      dsimp [τ]
      rcases le_total (out.headD 0) z₀ with hle | hle
      · rw [max_eq_right hle, sub_self]
        exact hhead
      · rw [max_eq_left hle]
        exact sub_le_self _ hz₀
    have hanti : AntitoneOn ψ (Set.Ici 0) := by
      intro x hx y hy hxy
      exact (clipRate_strictAnti (p := a) huX).antitoneOn
        (ht _ (Set.mem_Ici.mp hx)) (ht _ (Set.mem_Ici.mp hy)) (add_le_add hxy le_rfl)
    have hmoney : 0 ≤ offer := mul_nonneg hvc.le (clipRate_pos huX (ht _ hτ)).le
    have hgap : AntitoneOn (fun t => ψ t - ψ' t) (Set.Ici 0) := by
      have hg := movingRate_gap_antitone (a := a) (s := s) hc hu hmoney
      exact hg.mono (fun t ht' => ht t (Set.mem_Ici.mp ht'))
    have hγ (t : ℝ) (ht' : 0 ≤ t) : ψ' t ≤ ψ t :=
      (movingRate_add (a := a) hc hu (ht _ hτ) (ht _ ht')).1
    have hshift (t : ℝ) (ht' : 0 ≤ t) (htτ : τ ≤ t + v) : ψ' t = ψ (t + v) :=
      (movingRate_add (a := a) hc hu (ht _ hτ) (ht _ ht')).2 htτ
    exact movingUtility_gain_monotone hvc hτhead (fun w hw => (hpos w hw).le)
      hout hperm hanti hgap hγ hshift hz₀ ⟨le_rfl, hz₁⟩ ⟨hz₁, le_rfl⟩ hz₁

/-- The gain at the instant of insertion pays the candidate's entire offer, and
the other offers can only decrease at that instant. -/
theorem movingAddition_at_entry {ι : Type*} [DecidableEq ι] {X : Finset ι} {u a : ι → ℝ}
    {c : ι} (hc : c ∉ X) (hu : ∀ d ∈ insert c X, 0 ≤ u d)
    {s z : ℝ} (hz : 0 ≤ z) (hzs : z ≤ s) {out rest : List ℝ}
    (hpos : ∀ v ∈ out, 0 < v) (hout : out.Pairwise (· ≥ ·))
    (hrest : rest ≠ []) (hperm : out.Perm (u c :: rest)) (hvc : 0 < u c) :
    let ψ := movingRate X u a s
    let offer := u c * ψ (max (out.headD 0) z - z)
    let ψ' := movingRate (insert c X) u (fun e => if e = c then offer else a e) s
    movingUtility rest ψ' z - movingUtility out ψ z ≥ offer ∧
    ψ' (max ((rest.mergeSort (· ≥ ·)).headD 0) z - z) ≤ ψ (max (out.headD 0) z - z) := by
  classical
  let v := u c
  let ψ := movingRate X u a s
  let τ := max (out.headD 0) z - z
  let offer := v * ψ τ
  let a' := fun e => if e = c then offer else a e
  let ψ' := movingRate (insert c X) u a' s
  let old := (z :: out).mergeSort (· ≥ ·)
  let rs := rest.mergeSort (· ≥ ·)
  let new := (z :: rest).mergeSort (· ≥ ·)
  have huX : ∀ d ∈ X, 0 ≤ u d := fun d hd => hu d (mem_insert_of_mem hd)
  have hdold : old.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
  have hdnew : new.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
  have hdrs : rs.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
  have hpOld : old.Perm (z :: out) := List.mergeSort_perm _ _
  have hpNew : new.Perm (z :: rest) := List.mergeSort_perm _ _
  have hpRs : rs.Perm rest := List.mergeSort_perm _ _
  have hout_ne : out ≠ [] := (List.ne_nil_of_mem ((hperm.mem_iff).mpr (List.mem_cons_self ..)))
  have hold_ne : old ≠ [] := List.ne_nil_of_mem (hpOld.mem_iff.mpr (List.mem_cons_self (a := z) ..))
  have hnew_ne : new ≠ [] := List.ne_nil_of_mem (hpNew.mem_iff.mpr (List.mem_cons_self (a := z) ..))
  have hrs_ne : rs ≠ [] := fun he => hrest ((he ▸ hpRs.symm : rest.Perm []).eq_nil)
  have hhd_mem {l : List ℝ} (h : l ≠ []) : l.headD 0 ∈ l := by
    cases l with
    | nil => exact (h rfl).elim
    | cons w ws => simp
  have hheadOld : old.headD 0 = max (out.headD 0) z := by
    apply le_antisymm
    · have hm := hpOld.mem_iff.mp (hhd_mem hold_ne)
      rcases List.mem_cons.mp hm with he | he
      · exact he.le.trans (le_max_right _ _)
      · exact (sorted_head_ge hout he).trans (le_max_left _ _)
    · exact max_le
        (sorted_head_ge hdold (hpOld.mem_iff.mpr (List.mem_cons_of_mem _ (hhd_mem hout_ne))))
        (sorted_head_ge hdold (hpOld.mem_iff.mpr (List.mem_cons_self ..)))
  have hheadNew : new.headD 0 = max (rs.headD 0) z := by
    apply le_antisymm
    · have hm := hpNew.mem_iff.mp (hhd_mem hnew_ne)
      rcases List.mem_cons.mp hm with he | he
      · exact he.le.trans (le_max_right _ _)
      · exact (sorted_head_ge hdrs (hpRs.mem_iff.mpr he)).trans (le_max_left _ _)
    · exact max_le
        (sorted_head_ge hdnew (hpNew.mem_iff.mpr (List.mem_cons_of_mem _ (hpRs.mem_iff.mp (hhd_mem hrs_ne)))))
        (sorted_head_ge hdnew (hpNew.mem_iff.mpr (List.mem_cons_self ..)))
  have htwo : old.Perm (v :: new) := by
    exact hpOld.trans ((hperm.cons z).trans ((List.Perm.swap v z rest).trans (hpNew.symm.cons v)))
  have hvold : v ∈ old := htwo.mem_iff.mpr (List.mem_cons_self ..)
  have hnmem {w : ℝ} (hw : w ∈ new) : w ∈ old := htwo.mem_iff.mpr (List.mem_cons_of_mem _ hw)
  have hnew_le : new.headD 0 ≤ old.headD 0 :=
    sorted_head_ge hdold (hnmem (hhd_mem hnew_ne))
  have hnew_pos : 0 < new.headD 0 := by
    have hrsPos : 0 < rs.headD 0 := hpos _
      (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (hpRs.mem_iff.mp (hhd_mem hrs_ne))))
    exact hrsPos.trans_le (hheadNew.symm ▸ le_max_left _ _)
  have hold_le : old.headD 0 ≤ new.headD 0 + v := by
    rcases List.mem_cons.mp (htwo.mem_iff.mp (hhd_mem hold_ne)) with he | hm
    · linarith only [he, hnew_pos]
    · linarith only [sorted_head_ge hdnew hm, hvc]
  have hτ : 0 < τ + s := by
    dsimp [τ]
    rw [← hheadOld]
    linarith only [hnew_pos, hnew_le, hzs]
  have hbase : 0 < new.headD 0 - z + s := by linarith only [hnew_pos, hzs]
  obtain ⟨before, after, hold⟩ := List.append_of_mem hvold
  have hremain : new = before ++ after := by
    have hp : new.Perm (before ++ after) :=
      (htwo.symm.trans (hold ▸ List.perm_middle)).cons_inv
    have hsub : List.Sublist (before ++ after) old := hold.symm ▸ (List.sublist_cons_self v after).append_left before
    exact hp.eq_of_pairwise (fun x y _ _ hxy hyx => le_antisymm hyx hxy) hdnew
      (hdold.sublist hsub)
  let g := fun t => ψ (t - z)
  have ht (t : ℝ) (ht : new.headD 0 ≤ t) : 0 < t - z + s := by
    linarith only [hbase, ht]
  have hanti : AntitoneOn g (Set.Ici (old.headD 0)) := by
    intro x hx y hy hxy
    exact (clipRate_strictAnti (p := a) huX).antitoneOn
      (ht x (hnew_le.trans (Set.mem_Ici.mp hx))) (ht y (hnew_le.trans (Set.mem_Ici.mp hy)))
      (by linarith)
  have hcv : ConvexOn ℝ (Set.Ici (old.headD 0)) g := by
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy α β hα hβ hab
    have h := (clipRate_convex (p := a) huX).2
      (show x - z + s ∈ Set.Ioi 0 from ht x (hnew_le.trans (Set.mem_Ici.mp hx)))
      (show y - z + s ∈ Set.Ioi 0 from ht y (hnew_le.trans (Set.mem_Ici.mp hy)))
      hα hβ hab
    simp only [smul_eq_mul] at h ⊢
    have he : α * (x - z + s) + β * (y - z + s) = α * x + β * y - z + s := by
      linear_combination (s - z) * hab
    rw [he] at h
    exact h
  have hshift (t : ℝ) (ht' : new.headD 0 ≤ t) : ψ' (t - z) = g (t + v) := by
    have h := (movingRate_add (a := a) hc hu hτ (ht t ht')).2 (by
      dsimp [τ]
      rw [← hheadOld]
      linarith only [hold_le, ht'])
    simpa only [ψ', ψ, a', offer, v, g, add_sub_right_comm] using h
  have hnewamount (w : ℝ) (hw : w ∈ new) : 0 ≤ w := by
    rcases List.mem_cons.mp (hpNew.mem_iff.mp hw) with rfl | hw
    · exact hz
    · exact (hpos w (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hw))).le
  have he : rectangleScore new (fun t => ψ' (t - z)) =
      rectangleScore new (fun t => g (t + v)) := by
    unfold rectangleScore
    congr 1
    exact sum_congr rfl (fun j _ => by
      dsimp only
      rw [hshift _ (headD_le_prefix_sum hnewamount j)])
  change movingUtility rest ψ' z - movingUtility out ψ z ≥ offer ∧
    ψ' (max (rs.headD 0) z - z) ≤ ψ τ
  constructor
  · change rectangleScore new (fun t => ψ' (t - z)) - rectangleScore old g ≥ offer
    have hg := rectangleScore_remove_gain_positive (hold ▸ hdold) hvc (hold ▸ hanti) (hold ▸ hcv)
    rw [he, hremain, hold]
    have hRate : offer = v * g ((before ++ v :: after).headD 0) := by
      simp only [offer, g, ← hold, τ, hheadOld]
    rw [hRate]
    exact hg
  · rw [← hheadNew, hshift _ le_rfl]
    change clipRate X u a (new.headD 0 + v - z + s) ≤ clipRate X u a (τ + s)
    have hvv : 0 < v := hvc
    have ht' : 0 < new.headD 0 + v - z + s := by linarith only [hbase, hvv]
    apply (clipRate_strictAnti (p := a) huX).antitoneOn (Set.mem_Ioi.mpr hτ) (Set.mem_Ioi.mpr ht')
    dsimp [τ]
    rw [← hheadOld]
    linarith only [hold_le]

theorem movingAddition {ι : Type*} [DecidableEq ι] {X : Finset ι} {u a : ι → ℝ}
    {c : ι} (hc : c ∉ X) (hu : ∀ d ∈ insert c X, 0 ≤ u d)
    {s z₀ : ℝ} (hz₀ : 0 ≤ z₀) (hz₁ : z₀ ≤ s) {out rest : List ℝ}
    (hpos : ∀ v ∈ out, 0 < v) (hout : out.Pairwise (· ≥ ·))
    (hrest : rest ≠ []) (hperm : out.Perm (u c :: rest)) (hvc : 0 < u c) :
    let ψ := movingRate X u a s
    let offer := u c * ψ (max (out.headD 0) z₀ - z₀)
    let ψ' := movingRate (insert c X) u (fun e => if e = c then offer else a e) s
    movingUtility rest ψ' s - movingUtility out ψ s ≥
      movingUtility rest ψ' z₀ - movingUtility out ψ z₀ ∧
    movingUtility rest ψ' z₀ - movingUtility out ψ z₀ ≥ offer ∧
    ψ' (max ((rest.mergeSort (· ≥ ·)).headD 0) z₀ - z₀) ≤
      ψ (max (out.headD 0) z₀ - z₀) := by
  exact ⟨movingAddition_persistence hc hu hz₀ hz₁ hpos hout hperm hvc,
    movingAddition_at_entry hc hu hz₀ hz₁ hpos hout hrest hperm hvc⟩

/-- If a continuous family exceeds a cap before its endpoint, it has a
time where one cap is met and every cap is respected. -/
theorem exists_tight_or_end {ι : Type*} {S : Finset ι} {f : ι → ℝ → ℝ} {cap : ι → ℝ}
    {lo hi : ℝ} (hle : lo ≤ hi) (hcont : ∀ c ∈ S, ContinuousOn (f c) (Set.Icc lo hi))
    (hlo : ∀ c ∈ S, f c lo ≤ cap c) :
    (∀ c ∈ S, f c hi ≤ cap c) ∨
      ∃ t ∈ Set.Icc lo hi, (∀ c ∈ S, f c t ≤ cap c) ∧ ∃ c ∈ S, f c t = cap c := by
  classical
  by_cases he : ∀ c ∈ S, f c hi ≤ cap c
  · exact Or.inl he
  · push_neg at he
    obtain ⟨c, hc, hbad⟩ := he
    let hne : S.Nonempty := ⟨c, hc⟩
    let g := S.sup' hne (fun c t => f c t - cap c)
    have hg : ContinuousOn g (Set.Icc lo hi) := by
      apply ContinuousOn.finset_sup' hne
      exact fun c hc => (hcont _ hc).sub continuousOn_const
    have hgl : g lo ≤ 0 := by
      rw [show g = S.sup' hne (fun c t => f c t - cap c) from rfl, Finset.sup'_apply]
      exact sup'_le _ _ (fun c hc => sub_nonpos.mpr (hlo c hc))
    have hgr : 0 ≤ g hi := by
      rw [show g = S.sup' hne (fun c t => f c t - cap c) from rfl, Finset.sup'_apply]
      exact (sub_nonneg.mpr hbad.le).trans (le_sup' (fun d => f d hi - cap d) hc)
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hle hg (show 0 ∈ Set.Icc (g lo) (g hi) from ⟨hgl, hgr⟩)
    refine Or.inr ⟨t, ht, ?_, ?_⟩
    · intro d hd
      apply sub_nonpos.mp
      have h := le_sup' (s := S) (fun c => f c t - cap c) hd
      have hsup : f d t - cap d ≤ g t := by simpa only [g, Finset.sup'_apply] using h
      exact hsup.trans_eq hgt
    · obtain ⟨d, hd, h⟩ := exists_mem_eq_sup' hne (fun c => f c t - cap c)
      have hg' : g t = f d t - cap d := by simpa only [g, Finset.sup'_apply] using h
      exact ⟨d, hd, sub_eq_zero.mp (hg'.symm.trans hgt)⟩

/-- The outside list excludes the candidate whose utility is being removed. -/
noncomputable def removalOutside (E : Election n m) (φ : ℝ) (d : Fin m)
    (X : Finset (Fin m)) (i : Fin n) : List ℝ :=
  E.orderedList φ (insert d X) i

noncomputable def removalOffer (E : Election n m) (φ : ℝ) (d : Fin m)
    (X : Finset (Fin m)) (a : Fin n → Fin m → ℝ) (i : Fin n) (c : Fin m) (θ : ℝ) : ℝ :=
  movingAddAmount E d c X a (removalOutside E φ d X) i θ

noncomputable def removalEndScore (E : Election n m) (q φ : ℝ) (d : Fin m)
    (X : Finset (Fin m)) (a : Fin n → Fin m → ℝ) : ℝ :=
  (∑ i, movingUtility (removalOutside E φ d X i)
    (movingRate X (E.utility i) (a i) (E.utility i d)) (E.utility i d)) - q * E.costOf X

theorem removalOffer_continuous (hφ : E.IsPhantom φ) (a : Fin n → Fin m → ℝ)
    (i : Fin n) (c : Fin m) :
    ContinuousOn (removalOffer E φ d X a i c) (Set.Icc 0 1) := by
  let s := E.utility i d
  let h := (removalOutside E φ d X i).headD 0
  let arg := fun θ : ℝ => max h (θ * s) - θ * s + s
  have hh : 0 < h := by
    change 0 < (E.orderedList φ (insert d X) i).headD 0
    rw [orderedList_head hφ]
    exact hφ.1.trans_le (le_max_right _ _)
  have harg : Set.MapsTo arg (Set.Icc (0 : ℝ) 1) (Set.Ioi 0) := by
    intro θ hθ
    apply Set.mem_Ioi.mpr
    have he : θ * s ≤ s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ.2 (E.utility_nonneg i d)
    have hh' := le_max_left h (θ * s)
    dsimp [arg]
    linarith only [hh, he, hh']
  have hcont : Continuous arg :=
    ((continuous_const.max (continuous_id.mul continuous_const)).sub
      (continuous_id.mul continuous_const)).add continuous_const
  have hcurve := (clipRate_continuous (W := X) (u := E.utility i) (p := a i)
    (fun e _ => E.utility_nonneg i e)).comp hcont.continuousOn harg
  exact continuousOn_const.mul hcurve

theorem removalOffer_nonneg (hφ : E.IsPhantom φ) (a : Fin n → Fin m → ℝ)
    (i : Fin n) (c : Fin m) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    0 ≤ removalOffer E φ d X a i c θ := by
  let s := E.utility i d
  let h := (removalOutside E φ d X i).headD 0
  have hh : 0 < h := by
    change 0 < (E.orderedList φ (insert d X) i).headD 0
    rw [orderedList_head hφ]
    exact hφ.1.trans_le (le_max_right _ _)
  have he : θ * s ≤ s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ.2 (E.utility_nonneg i d)
  have hh' := le_max_left h (θ * s)
  have harg : 0 < max h (θ * s) - θ * s + s := by linarith only [hh, he, hh']
  exact mul_nonneg (E.utility_nonneg i c)
    (clipRate_pos (fun e _ => E.utility_nonneg i e) harg).le

theorem removalOffer_at_origin (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hd : d ∈ W)
    (a : Fin n → Fin m → ℝ)
    (hdPay : ∀ i, P.payment i d = P.rate i * E.utility i d)
    (hrec : ∀ i c, c ∈ W → min (a i c) (P.rate i * E.utility i c) = P.payment i c)
    (i : Fin n) (c : Fin m) :
    removalOffer E φ d (W.erase d) a i c 0 = P.offer (fun _ => 1) i c := by
  unfold removalOffer movingAddAmount removalOutside
  simp only [insert_erase hd, zero_mul, sub_zero]
  rw [orderedList_head hφ, max_eq_left ((P.reserveSize_pos i).le)]
  rw [movingRate_recovered P hd i (hdPay i) (hrec i) le_rfl, clipRate_paymentSystem]
  simp [PaymentSystem.offer, mul_comm]

theorem removalUtility_at_origin (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hd : d ∈ W)
    (a : Fin n → Fin m → ℝ)
    (hdPay : ∀ i, P.payment i d = P.rate i * E.utility i d)
    (hrec : ∀ i c, c ∈ W → min (a i c) (P.rate i * E.utility i c) = P.payment i c)
    (i : Fin n) :
    movingUtility (removalOutside E φ d (W.erase d) i)
      (movingRate (W.erase d) (E.utility i) (a i) (E.utility i d)) 0 =
        E.orderedUtility φ W P.payment i := by
  unfold removalOutside Election.orderedUtility
  rw [insert_erase hd, movingUtility_zero_sorted (orderedList_pairwise i)
    (fun w hw => (orderedList_pos hφ hw).le)]
  unfold rectangleScore
  congr 1
  apply sum_congr rfl
  intro j _
  rw [movingRate_recovered P hd i (hdPay i) (hrec i)]
  rw [← orderedList_head hφ]
  exact headD_le_prefix_sum (fun w hw => (orderedList_pos hφ hw).le) j

/-- Adding a candidate a voter values at zero does not affect her moving rate. -/
theorem movingRate_insert_zero {ι : Type*} [DecidableEq ι] {X : Finset ι}
    {u a a' : ι → ℝ} {c : ι} (hc : c ∉ X)
    (hu : ∀ d ∈ insert c X, 0 ≤ u d) (hz : u c = 0) (haz : a' c = 0)
    (ha : ∀ d ∈ X, a' d = a d) {t s : ℝ} (ht : 0 < t + s) :
    movingRate (insert c X) u a' s t = movingRate X u a s t := by
  unfold movingRate
  have hload := clipRate_spec (p := a) (W := X) (fun d hd => hu d (mem_insert_of_mem hd)) ht
  apply clipRate_eq_of_load hu ht
  rw [clipLoad, sum_insert hc, hz, haz, zero_mul, min_self, zero_add]
  have hs : (∑ d ∈ X, min (a' d) (u d * clipRate X u a (t+s))) =
      ∑ d ∈ X, min (a d) (u d * clipRate X u a (t+s)) :=
    sum_congr rfl (fun d hd => by rw [ha d hd])
  rw [hs]
  exact hload

theorem movingUtility_eq_of_rates {out : List ℝ} {ψ ψ' : ℝ → ℝ}
    {z : ℝ} (hz : 0 ≤ z) (hout : ∀ w ∈ out, 0 ≤ w)
    (he : ∀ t, ((z :: out).mergeSort (· ≥ ·)).headD 0 - z ≤ t → ψ t = ψ' t) :
    movingUtility out ψ z = movingUtility out ψ' z := by
  classical
  unfold movingUtility rectangleScore
  congr 1
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [he _ (sub_le_sub_right (headD_le_prefix_sum (fun w hw => by
    rcases List.mem_cons.mp (List.mem_mergeSort.mp hw) with rfl | hw
    · exact hz
    · exact hout w hw) j) z)]

/-- An addition also weakly lowers the voter's projected rate at the end of
the removal, even though the favorite outside utility can drop. -/
theorem movingAddition_final_rate {ι : Type*} [DecidableEq ι] {X : Finset ι} {u a : ι → ℝ}
    {c : ι} (hc : c ∉ X) (hu : ∀ d ∈ insert c X, 0 ≤ u d)
    {s z : ℝ} (hz : 0 ≤ z) (hzs : z ≤ s) {out rest : List ℝ}
    (hpos : ∀ v ∈ out, 0 < v) (hout : out.Pairwise (· ≥ ·))
    (hrest : rest ≠ []) (hperm : out.Perm (u c :: rest)) (hvc : 0 < u c) :
    let ψ := movingRate X u a s
    let offer := u c * ψ (max (out.headD 0) z - z)
    let ψ' := movingRate (insert c X) u (fun e => if e = c then offer else a e) s
    ψ' (max ((rest.mergeSort (· ≥ ·)).headD 0) s - s) ≤ ψ (max (out.headD 0) s - s) := by
  classical
  let v := u c
  let M := out.headD 0
  let rs := rest.mergeSort (· ≥ ·)
  let N := rs.headD 0
  let τ := max M z - z
  let t := max M s - s
  let t' := max N s - s
  have huX (d : ι) (hd : d ∈ X) : 0 ≤ u d := hu d (mem_insert_of_mem hd)
  have hget {l : List ℝ} (h : l ≠ []) : l.headD 0 ∈ l := by
    cases l with
    | nil => exact (h rfl).elim
    | cons w ws => simp
  have hrs : rs.Perm rest := List.mergeSort_perm _ _
  have hrsne : rs ≠ [] := fun he => hrest ((he ▸ hrs.symm : rest.Perm []).eq_nil)
  have hrsort : rs.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
  have hmem : N ∈ out := hperm.mem_iff.mpr (List.mem_cons_of_mem _ (hrs.mem_iff.mp (hget hrsne)))
  have hN : 0 < N := hpos _ hmem
  have hNv : N ≤ M := sorted_head_ge hout hmem
  have hout_ne : out ≠ [] := List.ne_nil_of_mem hmem
  have hM : M = max v N := by
    apply le_antisymm
    · rcases List.mem_cons.mp (hperm.mem_iff.mp (hget hout_ne)) with he | hm
      · exact he.le.trans (le_max_left _ _)
      · exact (sorted_head_ge hrsort (hrs.mem_iff.mpr hm)).trans (le_max_right _ _)
    · exact max_le (sorted_head_ge hout (hperm.mem_iff.mpr (List.mem_cons_self ..))) hNv
  have hτ' : 0 < τ + s := by dsimp [τ]; linarith only [hN, hNv, hzs, le_max_left M z]
  have ht' : 0 < t' + s := by dsimp [t']; linarith only [hN, le_max_left N s]
  have ht : 0 < t + s := by dsimp [t]; linarith only [hN, hNv, le_max_left M s]
  have hcomp := movingRate_add (a := a) hc hu hτ' ht'
  change movingRate (insert c X) u _ s t' ≤ movingRate X u a s t
  rcases hNv.eq_or_lt with hle | hlt
  · have he : t' = t := by simp only [t', t, hle]
    simpa only [he] using hcomp.1
  · have hvM : M = v := by
      rcases le_total v N with h | h
      · exact ((not_lt_of_ge (hM.trans (max_eq_right h)).le) hlt).elim
      · exact hM.trans (max_eq_left h)
    have hτM : τ ≤ M := by
      dsimp [τ]
      apply sub_le_iff_le_add.mpr
      exact max_le (le_add_of_nonneg_right hz) (le_add_of_nonneg_left (hN.le.trans hNv))
    have htM : t ≤ M := by
      dsimp [t]
      apply sub_le_iff_le_add.mpr
      exact max_le (le_add_of_nonneg_right (hz.trans hzs))
        (le_add_of_nonneg_left (hN.le.trans hNv))
    have ht'M : M ≤ t' + v := by
      rw [hvM]
      exact le_add_of_nonneg_left (sub_nonneg.mpr (le_max_right N s))
    rw [hcomp.2 (hτM.trans ht'M)]
    exact (clipRate_strictAnti (p := a) huX).antitoneOn ht
      (ht.trans_le (add_le_add (htM.trans ht'M) le_rfl))
      (add_le_add (htM.trans ht'M) le_rfl)

noncomputable def removalAddAmounts (E : Election n m) (φ : ℝ) (d c : Fin m)
    (X : Finset (Fin m)) (a : Fin n → Fin m → ℝ) (θ : ℝ) :
    Fin n → Fin m → ℝ :=
  fun i e => if e = c then removalOffer E φ d X a i c θ else a i e

/-- Inserting a candidate at its current offers raises the eventual score enough
to pay for it, and all offers at the current time and at the end weakly decrease. -/
theorem removal_add_step (hφ : E.IsPhantom φ) (hc : c ∉ insert d X)
    (a : Fin n → Fin m → ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hfund : ∑ i, removalOffer E φ d X a i c θ = q * E.cost c) :
    let b := removalAddAmounts E φ d c X a θ
    removalEndScore E q φ d X a ≤ removalEndScore E q φ d (insert c X) b ∧
    (∀ i e, removalOffer E φ d (insert c X) b i e θ ≤ removalOffer E φ d X a i e θ) ∧
    (∀ i e, removalOffer E φ d (insert c X) b i e 1 ≤ removalOffer E φ d X a i e 1) := by
  classical
  let b := removalAddAmounts E φ d c X a θ
  have hcX : c ∉ X := fun h => hc (mem_insert_of_mem h)
  have hrow (i : Fin n) :
      (removalOffer E φ d X a i c θ ≤
        movingUtility (removalOutside E φ d (insert c X) i)
          (movingRate (insert c X) (E.utility i) (b i) (E.utility i d)) (E.utility i d) -
        movingUtility (removalOutside E φ d X i)
          (movingRate X (E.utility i) (a i) (E.utility i d)) (E.utility i d)) ∧
      (∀ e, removalOffer E φ d (insert c X) b i e θ ≤ removalOffer E φ d X a i e θ) ∧
      (∀ e, removalOffer E φ d (insert c X) b i e 1 ≤ removalOffer E φ d X a i e 1) := by
    let s := E.utility i d
    let v := E.utility i c
    let z := θ * s
    let out := removalOutside E φ d X i
    let rest := removalOutside E φ d (insert c X) i
    let ψ := movingRate X (E.utility i) (a i) s
    let ψ' := movingRate (insert c X) (E.utility i) (b i) s
    have hs : 0 ≤ s := E.utility_nonneg i d
    have hz : 0 ≤ z := mul_nonneg hθ.1 hs
    have hzs : z ≤ s := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ.2 hs
    have hu (e : Fin m) (_ : e ∈ insert c X) := E.utility_nonneg i e
    have ho : out.Pairwise (· ≥ ·) := orderedList_pairwise i
    have hr : rest.Pairwise (· ≥ ·) := orderedList_pairwise i
    have hrne : rest ≠ [] := orderedList_ne_nil i
    have hp (w : ℝ) (hw : w ∈ out) : 0 < w := orderedList_pos hφ hw
    have hcomm : insert d (insert c X) = insert c (insert d X) := insert_comm d c X
    have hPerm : out.Perm (if 0 < v then v :: rest else rest) := by
      simpa only [v, out, rest, removalOutside, hcomm] using
        (orderedList_permutation (E := E) (φ := φ) i hc)
    have hbase : 0 < out.headD 0 := by
      change 0 < (E.orderedList φ (insert d X) i).headD 0
      rw [orderedList_head hφ]
      exact hφ.1.trans_le (le_max_right _ _)
    by_cases hv : 0 < v
    · have hP : out.Perm (v :: rest) := by simpa only [hv, ite_true] using hPerm
      have he : rest.mergeSort (· ≥ ·) = rest := List.mergeSort_eq_self _ hr
      have hstep := movingAddition (a := a i) hcX hu hz hzs hp ho hrne hP hv
      have hfinal := movingAddition_final_rate (a := a i) hcX hu hz hzs hp ho hrne hP hv
      simp only [he] at hstep hfinal
      refine ⟨hstep.2.1.trans hstep.1, ?_, ?_⟩
      · intro e
        change E.utility i e * ψ' (max (rest.headD 0) z - z) ≤
          E.utility i e * ψ (max (out.headD 0) z - z)
        exact mul_le_mul_of_nonneg_left hstep.2.2 (E.utility_nonneg i e)
      · intro e
        change E.utility i e * ψ' (max (rest.headD 0) (1 * s) - 1 * s) ≤
          E.utility i e * ψ (max (out.headD 0) (1 * s) - 1 * s)
        simp only [one_mul]
        exact mul_le_mul_of_nonneg_left hfinal (E.utility_nonneg i e)
    · have hv₀ : v = 0 := le_antisymm (le_of_not_gt hv) (E.utility_nonneg i c)
      have hP : out.Perm rest := by simpa only [hv, ite_false] using hPerm
      have he : rest = out :=
        (hP.eq_of_pairwise (fun x y _ _ hxy hyx => le_antisymm hyx hxy) ho hr).symm
      have hc0 : removalOffer E φ d X a i c θ = 0 := by
        change v * ψ (max (out.headD 0) z - z) = 0
        rw [hv₀, zero_mul]
      have hb0 : b i c = 0 := by simp only [b, removalAddAmounts, ite_true, hc0]
      have hb (e : Fin m) (he : e ∈ X) : b i e = a i e := by
        simp only [b, removalAddAmounts, ne_of_mem_of_not_mem he hcX, ite_false]
      have hrate (t : ℝ) (ht : 0 < t + s) : ψ' t = ψ t :=
        movingRate_insert_zero hcX hu hv₀ hb0 hb ht
      have hvalue : movingUtility rest ψ' s = movingUtility out ψ s := by
        rw [he]
        apply movingUtility_eq_of_rates hs (fun w hw => (hp w hw).le)
        intro t ht
        have hsrt : ((s :: out).mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
          List.pairwise_mergeSort' (· ≥ ·) _
        have hm : out.headD 0 ∈ (s :: out).mergeSort (· ≥ ·) := by
          apply List.mem_mergeSort.mpr
          apply List.mem_cons_of_mem
          have hne : out ≠ [] := orderedList_ne_nil i
          cases heOut : out with
          | nil => exact (hne heOut).elim
          | cons w ws => simp
        exact hrate t (by linarith only [hbase, ht, sorted_head_ge hsrt hm])
      have hFirst : 0 < max (out.headD 0) z - z + s := by
        linarith only [hbase, hzs, le_max_left (out.headD 0) z]
      have hLast : 0 < max (out.headD 0) s - s + s := by
        linarith only [hbase, le_max_left (out.headD 0) s]
      refine ⟨?_, ?_, ?_⟩
      · change removalOffer E φ d X a i c θ ≤ movingUtility rest ψ' s - movingUtility out ψ s
        rw [hc0, hvalue, sub_self]
      · intro e
        change E.utility i e * ψ' (max (rest.headD 0) z - z) ≤
          E.utility i e * ψ (max (out.headD 0) z - z)
        rw [he, hrate _ hFirst]
      · intro e
        change E.utility i e * ψ' (max (rest.headD 0) (1 * s) - 1 * s) ≤
          E.utility i e * ψ (max (out.headD 0) (1 * s) - 1 * s)
        rw [one_mul, he, hrate _ hLast]
  refine ⟨?_, fun i e => (hrow i).2.1 e, fun i e => (hrow i).2.2 e⟩
  have hs := sum_le_sum (fun i (_ : i ∈ univ) => (hrow i).1)
  rw [sum_sub_distrib, hfund] at hs
  unfold removalEndScore
  rw [show E.costOf (insert c X) = E.cost c + E.costOf X from sum_insert hcX]
  linarith only [hs, mul_add q (E.cost c) (E.costOf X)]

/-- The finite continuation of a moving removal. A local insertion that pays
its price preserves the end score and weakly decreases projected offers. -/
theorem removal_walk (hφ : E.IsPhantom φ)
    (hd : d ∉ X) (a : Fin n → Fin m → ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (ha : ∀ i c, 0 ≤ a i c)
    (hcap : ∀ c ∈ X, (∑ i, a i c) ≤ q * E.cost c)
    (hstart : ∀ c ∉ insert d X, (∑ i, removalOffer E φ d X a i c θ) ≤ q * E.cost c) :
    ∃ (Y : Finset (Fin m)) (b : Fin n → Fin m → ℝ), d ∉ Y ∧ (∀ i c, 0 ≤ b i c) ∧
      (∀ c ∈ Y, (∑ i, b i c) ≤ q * E.cost c) ∧
      (∀ c ∉ insert d Y, (∑ i, removalOffer E φ d Y b i c 1) ≤ q * E.cost c) ∧
      removalEndScore E q φ d X a ≤ removalEndScore E q φ d Y b ∧
      (∀ i, removalOffer E φ d Y b i d 1 ≤ removalOffer E φ d X a i d 1) := by
  classical
  let rem := fun Y : Finset (Fin m) => (univ : Finset (Fin m)) \ insert d Y
  suffices H : ∀ k : ℕ, ∀ X (a : Fin n → Fin m → ℝ) (θ : ℝ), d ∉ X →
      θ ∈ Set.Icc 0 1 → (∀ i c, 0 ≤ a i c) →
      (∀ c ∈ X, (∑ i, a i c) ≤ q * E.cost c) →
      (∀ c ∉ insert d X, (∑ i, removalOffer E φ d X a i c θ) ≤ q * E.cost c) →
      (rem X).card ≤ k →
      ∃ (Y : Finset (Fin m)) (b : Fin n → Fin m → ℝ), d ∉ Y ∧ (∀ i c, 0 ≤ b i c) ∧
        (∀ c ∈ Y, (∑ i, b i c) ≤ q * E.cost c) ∧
        (∀ c ∉ insert d Y, (∑ i, removalOffer E φ d Y b i c 1) ≤ q * E.cost c) ∧
        removalEndScore E q φ d X a ≤ removalEndScore E q φ d Y b ∧
        (∀ i, removalOffer E φ d Y b i d 1 ≤ removalOffer E φ d X a i d 1) by
    exact H _ X a θ hd hθ ha hcap hstart le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X a θ hd hθ ha hcap hstart hk
    let f := fun c t => ∑ i, removalOffer E φ d X a i c t
    have hcont (c : Fin m) (hc : c ∈ rem X) : ContinuousOn (f c) (Set.Icc θ 1) := by
      exact (continuousOn_finsetSum univ (fun i _ =>
        removalOffer_continuous hφ a i c)).mono (fun t ht => ⟨hθ.1.trans ht.1, ht.2⟩)
    rcases exists_tight_or_end hθ.2 (S := rem X) hcont
      (fun c hc => hstart c (mem_sdiff.mp hc).2) with he | he
    · exact ⟨X, a, hd, ha, hcap, fun c hc => he c (mem_sdiff.mpr ⟨mem_univ _, hc⟩),
        le_rfl, fun _ => le_rfl⟩
    · obtain ⟨t, ht, hcur, c, hc, hfund⟩ := he
      let Y := insert c X
      let b := removalAddAmounts E φ d c X a t
      have hct : c ∉ insert d X := (mem_sdiff.mp hc).2
      have hcd : c ≠ d := fun h => hct (h.symm ▸ mem_insert_self _ _)
      have hYd : d ∉ Y := by
        intro h
        rcases mem_insert.mp h with h | h
        · exact hcd h.symm
        · exact hd h
      have ht' : t ∈ Set.Icc 0 1 := ⟨hθ.1.trans ht.1, ht.2⟩
      obtain ⟨hscore, hnow, hlast⟩ := removal_add_step (q := q) hφ hct a ht' hfund
      have hb (i : Fin n) (e : Fin m) : 0 ≤ b i e := by
        unfold b removalAddAmounts
        split
        · exact removalOffer_nonneg hφ a i c ht'
        · exact ha i e
      have hbc (e : Fin m) (he : e ∈ Y) : ∑ i, b i e ≤ q * E.cost e := by
        rcases mem_insert.mp he with rfl | he
        · simpa only [b, removalAddAmounts, ite_true] using hfund.le
        · have hnot : e ≠ c := fun hx => hct (mem_insert_of_mem (hx ▸ he))
          simpa only [b, removalAddAmounts, hnot, ite_false] using hcap e he
      have hsub : rem Y ⊆ rem X := by
        intro e he
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hx
        have h : e ∈ insert d Y := mem_insert.mp hx |>.elim
          (fun h => mem_insert.mpr (Or.inl h))
          (fun h => mem_insert_of_mem (mem_insert_of_mem h))
        exact (mem_sdiff.mp he).2 h
      have hstrict : rem Y ⊂ rem X := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
        intro he
        exact (mem_sdiff.mp (he.symm ▸ hc)).2 (mem_insert_of_mem (mem_insert_self ..))
      have hnext : ∀ e ∉ insert d Y, ∑ i, removalOffer E φ d Y b i e t ≤ q * E.cost e := by
        intro e he
        exact (sum_le_sum (fun i _ => hnow i e)).trans (hcur e (hsub (mem_sdiff.mpr ⟨mem_univ _, he⟩)))
      obtain ⟨Z, u, hZd, hu, hucap, hfin, hfinScore, hfOffer⟩ :=
        ih _ ((card_lt_card hstrict).trans_le hk) Y b t hYd ht' hb hbc hnext le_rfl
      exact ⟨Z, u, hZd, hu, hucap, hfin, hscore.trans hfinScore, fun i => (hfOffer i).trans (hlast i d)⟩

/-- At the end of the removal, clipping the final amounts realizes the moving
utility score and the projected offers as an ordinary payment system. -/
theorem removalEnd_clip (hφ : E.IsPhantom φ) (hd : d ∉ X) (a : Fin n → Fin m → ℝ)
    (ha : ∀ i c, c ∈ X → 0 ≤ a i c) (hcap : ∀ c ∈ X, ∑ i, a i c ≤ q * E.cost c) :
    ∃ P : PaymentSystem E q X (E.phantomReserve φ X),
      E.orderedScore q φ X P.payment = removalEndScore E q φ d X a ∧
      ∀ i c, P.offer (fun _ => 1) i c = removalOffer E φ d X a i c 1 := by
  classical
  let size := E.phantomReserve φ X
  have hsize (i : Fin n) : 0 < size i := hφ.1.trans_le (le_max_right _ _)
  let P : PaymentSystem E q X size := clipSystem a hsize ha hcap
  have hhead (i : Fin n) : size i = max ((removalOutside E φ d X i).headD 0) (E.utility i d) := by
    let out := removalOutside E φ d X i
    change E.phantomReserve φ X i = max (out.headD 0) (E.utility i d)
    by_cases hs : 0 < E.utility i d
    · have hp : (E.orderedList φ X i).Perm (E.utility i d :: out) := by
        simpa only [hs, ite_true, out, removalOutside] using
          orderedList_permutation (E := E) (φ := φ) i hd
      rw [← orderedList_head hφ]
      exact sorted_head_insert_max (orderedList_pairwise i) (orderedList_ne_nil i)
        (orderedList_pairwise i) hp
    · have h0 : E.utility i d = 0 :=
        le_antisymm (le_of_not_gt hs) (E.utility_nonneg i d)
      rw [h0, show out = E.orderedList φ X i from orderedList_insert_zero i hd h0,
        orderedList_head hφ, max_eq_left (hsize i).le]
  have hu (i : Fin n) (c : Fin m) (_ : c ∈ X) : 0 ≤ E.utility i c := E.utility_nonneg i c
  have hclip (i : Fin n) {t : ℝ} (ht : size i ≤ t) :
      clipRate X (E.utility i) (P.payment i) t = clipRate X (E.utility i) (a i) t :=
    clipRate_clipPayment (hu i) (hsize i) ht
  have hraw (i : Fin n) : E.orderedUtility φ X P.payment i =
      rectangleScore (E.orderedList φ X i) (clipRate X (E.utility i) (a i)) := by
    unfold Election.orderedUtility rectangleScore
    congr 1
    apply sum_congr rfl
    intro j _
    rw [hclip i]
    change E.phantomReserve φ X i ≤ _
    rw [← orderedList_head hφ]
    exact headD_le_prefix_sum (fun v hv => (orderedList_pos hφ hv).le) j
  have hutility (i : Fin n) :
      rectangleScore (E.orderedList φ X i) (clipRate X (E.utility i) (a i)) =
        movingUtility (removalOutside E φ d X i)
          (movingRate X (E.utility i) (a i) (E.utility i d)) (E.utility i d) := by
    let out := removalOutside E φ d X i
    let s := E.utility i d
    let ψ := movingRate X (E.utility i) (a i) s
    by_cases hp : 0 < s
    · have hperm : (s :: out).Perm (E.orderedList φ X i) := by
        symm
        simpa only [hp, ite_true, out, s, removalOutside] using
          orderedList_permutation (E := E) (φ := φ) i hd
      have he := movingUtility_of_sorted_perm (ψ := ψ) hperm (orderedList_pairwise i)
      simp only [ψ, movingRate, sub_add_cancel] at he
      exact he.symm
    · have hz : s = 0 := le_antisymm (le_of_not_gt hp) (E.utility_nonneg i d)
      change _ = movingUtility out ψ s
      have he : out = E.orderedList φ X i := orderedList_insert_zero i hd hz
      rw [show ψ = clipRate X (E.utility i) (a i) by
        funext t
        simp only [ψ, movingRate, hz, add_zero], hz, he,
        movingUtility_zero_sorted (orderedList_pairwise i)
          (fun w hw => (orderedList_pos hφ hw).le)]
  refine ⟨P, ?_, ?_⟩
  · simp only [Election.orderedScore, removalEndScore, hraw, hutility]
  · intro i c
    unfold removalOffer movingAddAmount
    simp only [one_mul, movingRate, sub_add_cancel, ← hhead i, PaymentSystem.offer]
    rw [← clipRate_paymentSystem P i, hclip i le_rfl, mul_comm]

noncomputable def releaseLossBound {t : Fin n → ℝ} (P : PaymentSystem E q W t)
    (a : Fin n → Fin m → ℝ) (d : Fin m) (i : Fin n) : ℝ :=
  if 2 * (∑ c ∈ W, P.payment i c) < 1 then 2 * P.payment i d else a i d

structure ReleaseAmounts (P : PaymentSystem E q W (E.phantomReserve φ W)) where
  d : Fin m
  mem : d ∈ W
  amount : Fin n → Fin m → ℝ
  payment_le_amount : ∀ i c, P.payment i c ≤ amount i c
  voter_cap : ∀ i, (∑ c ∈ W, amount i c) ≤ 1
  column_cap : ∀ c ∈ W, (∑ i, amount i c) ≤ q * E.cost c
  deficit : (∑ i, releaseLossBound P amount d i) < q * E.cost d
  recover : ∀ i c, c ∈ W → min (amount i c) (P.rate i * E.utility i c) = P.payment i c
  zero_utility : ∀ i c, E.utility i c = 0 → amount i c = 0
  removed_payment : ∀ i, P.payment i d = P.rate i * E.utility i d
  light : ∀ i, 2 * (∑ c ∈ W, P.payment i c) < 1 → ∀ c ∈ W, amount i c = P.payment i c
  full : ∀ i, 1 ≤ 2 * (∑ c ∈ W, P.payment i c) → 0 < E.utility i d →
    (∑ c ∈ W, amount i c) = 1
  top : ∀ i, 0 < E.utility i d → ∀ c ∈ W, 0 < E.utility i c →
    amount i c / E.utility i c ≤ amount i d / E.utility i d

/-- The heavy voters can redistribute reserves to obtain a deficit that pays
both their amounts and twice the light voters' payments for a removal. -/
theorem orderedWinner_release_amounts (hφ : E.IsPhantom φ)
    {P : PaymentSystem E q W (E.phantomReserve φ W)} (h : E.OrderedWinner q φ W P)
    (hover : (∑ i, min 1 (2 * ∑ c ∈ W, P.payment i c)) < q * E.costOf W) :
    Nonempty (ReleaseAmounts P) := by
  classical
  let spend := fun i => ∑ c ∈ W, P.payment i c
  let light := fun i => 2 * spend i < 1
  let lp := fun i c => if light i then P.payment i c else 0
  let lp' := fun c => ∑ i, lp i c
  let cap := fun i => if light i then spend i else 1
  let price := fun c => q * E.cost c
  let ccap := fun c => max (∑ i, P.payment i c) (price c - lp' c)
  have hspend (i : Fin n) : spend i ≤ 1 := by
    dsimp [spend]; linarith only [P.reserve_nonneg i, P.budget i]
  have hLp (c : Fin m) : 0 ≤ lp' c := by
    exact sum_nonneg (fun i _ => by
      unfold lp
      split
      · exact P.payment_nonneg i c
      · exact le_rfl)
  have hcap (i : Fin n) : cap i ≤ 1 := by
    unfold cap
    split
    · exact hspend i
    · exact le_rfl
  have hrow (i : Fin n) : spend i ≤ cap i := by
    unfold cap
    split
    · exact le_rfl
    · exact hspend i
  have hCol (c : Fin m) (hc : c ∈ W) : ccap c ≤ price c :=
    max_le (P.cap c hc) (sub_le_self _ (hLp c))
  have hUnder (c : Fin m) (hc : c ∈ W) (hdef : (∑ i, P.payment i c) < ccap c) (i : Fin n) :
      P.payment i c = P.rate i * E.utility i c :=
    orderedWinner_underfunded_payment hφ h hc (hdef.trans_le (hCol c hc)) i
  obtain ⟨a, ha, hz, hr, hcol, hrec, htop⟩ := reserveExtension P cap ccap hrow hcap
    (fun c _ => le_max_left _ _) hUnder
  have hallCol (c : Fin m) (hc : c ∈ W) : (∑ i, a i c) ≤ price c :=
    (hcol c hc).trans (hCol c hc)
  have hfixed (i : Fin n) (hi : light i) (c : Fin m) (hc : c ∈ W) :
      a i c = P.payment i c := by
    refine le_antisymm (le_of_not_gt ?_) (ha i c)
    intro hlt
    have hs := sum_lt_sum (fun d _ => ha i d) ⟨c, hc, hlt⟩
    have hcap' : (∑ c ∈ W, a i c) ≤ spend i := by simpa [cap, hi] using hr i
    exact (not_lt_of_ge hcap') hs
  have hcard : (∑ c ∈ W, ∑ i, a i c) ≤ ∑ i, cap i := by
    rw [sum_comm]
    exact sum_le_sum (fun i _ => hr i)
  have hweights : (∑ i, cap i) + (∑ c ∈ W, lp' c) =
      ∑ i, min 1 (2 * spend i) := by
    have hsum : (∑ c ∈ W, lp' c) = ∑ i, ∑ c ∈ W, lp i c := by
      simp only [lp']
      rw [sum_comm]
    rw [hsum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : light i
    · simp only [cap, lp, hi, ite_true, min_eq_right (show 2 * spend i ≤ 1 from hi.le)]
      change spend i + spend i = 2 * spend i
      rw [two_mul]
    · simp only [cap, lp, hi, ite_false, sum_const_zero, add_zero, min_eq_left
        (le_of_not_gt (show ¬2 * spend i < 1 from hi))]
  have hsome : ∃ d ∈ W, (∑ i, a i d) + lp' d < price d := by
    by_contra! hn
    have hs : (∑ c ∈ W, price c) ≤ ∑ c ∈ W, ((∑ i, a i c) + lp' c) :=
      sum_le_sum hn
    rw [sum_add_distrib] at hs
    have hmass := hs.trans (add_le_add hcard le_rfl)
    rw [hweights] at hmass
    have hcost : (∑ c ∈ W, price c) = q * E.costOf W := by
      simp only [price, Election.costOf, mul_sum]
    exact (not_lt_of_ge (hcost ▸ hmass)) hover
  obtain ⟨d, hd, hdef⟩ := hsome
  have hdSlack : (∑ i, a i d) < ccap d :=
    (lt_sub_iff_add_lt.mpr hdef).trans_le (le_max_right _ _)
  have hdUnder : (∑ i, P.payment i d) < ccap d :=
    (sum_le_sum (fun i _ => ha i d)).trans_lt hdSlack
  refine ⟨⟨d, hd, a, ha, fun i => (hr i).trans (hcap i), hallCol, ?_, hrec, hz,
    hUnder d hd hdUnder, hfixed, ?_, fun i hi => (htop d hd hdSlack i hi).2⟩⟩
  · have hh : (∑ i, releaseLossBound P a d i) = (∑ i, a i d) + lp' d := by
      rw [show lp' d = ∑ i, lp i d from rfl, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      change (if light i then 2 * P.payment i d else a i d) =
        a i d + (if light i then P.payment i d else 0)
      by_cases hi : light i
      · rw [if_pos hi, if_pos hi, hfixed i hi d hd, two_mul]
      · rw [if_neg hi, if_neg hi, add_zero]
    exact hh ▸ hdef
  · intro i hi hv
    have he := (htop d hd hdSlack i hv).1
    have hnot : ¬light i := not_lt_of_ge hi
    simpa only [cap, if_neg hnot] using he

/-- The initial utility loss and the initial projected offer for the removed
candidate are paid for by the weighted column in the reserve extension. -/
theorem releaseAmounts_row_bounds (hφ : E.IsPhantom φ)
    {P : PaymentSystem E q W (E.phantomReserve φ W)} (R : ReleaseAmounts P) (i : Fin n) :
    let X := W.erase R.d
    let out := removalOutside E φ R.d X i
    let s := E.utility i R.d
    let ψ := movingRate X (E.utility i) (R.amount i) s
    movingUtility out ψ 0 - movingUtility out ψ s ≤ releaseLossBound P R.amount R.d i ∧
    removalOffer E φ R.d X R.amount i R.d 1 ≤ releaseLossBound P R.amount R.d i := by
  let d := R.d
  let X := W.erase d
  let out := removalOutside E φ d X i
  let s := E.utility i d
  let u := E.utility i
  let a := R.amount i
  let ψ := movingRate X u a s
  let T := E.phantomReserve φ W i
  let σ := P.rate i
  let S := ∑ c ∈ W, P.payment i c
  let L := releaseLossBound P R.amount d i
  change movingUtility out ψ 0 - movingUtility out ψ s ≤ L ∧
    removalOffer E φ d X R.amount i d 1 ≤ L
  have hL : 0 ≤ L := by
    dsimp only [L, releaseLossBound]
    split
    · exact mul_nonneg (by norm_num) (P.payment_nonneg i d)
    · exact (P.payment_nonneg i d).trans (R.payment_le_amount i d)
  rcases (E.utility_nonneg i d).eq_or_lt with hz | hs
  · have hz' : s = 0 := hz.symm
    constructor
    · simpa only [hz', sub_self] using hL
    · change s * ψ (max (out.headD 0) (1 * s) - 1 * s) ≤ L
      simpa only [hz', zero_mul] using hL
  have hT : 0 < T := P.reserveSize_pos i
  have hhead : out.headD 0 = T := by
    change (E.orderedList φ (insert d (W.erase d)) i).headD 0 = T
    rw [insert_erase R.mem, orderedList_head hφ]
  have ho : out.Pairwise (· ≥ ·) := orderedList_pairwise i
  have hne : out ≠ [] := orderedList_ne_nil i
  have hpos (w : ℝ) (hw : w ∈ out) := orderedList_pos hφ hw
  have hu (c : Fin m) (_ : c ∈ X) := E.utility_nonneg i c
  have hanti : AntitoneOn ψ (Set.Ici 0) := by
    intro x hx y hy hxy
    apply (clipRate_strictAnti (p := a) hu).antitoneOn
    · exact Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos (Set.mem_Ici.mp hx) hs)
    · exact Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos (Set.mem_Ici.mp hy) hs)
    · exact add_le_add hxy le_rfl
  have hcv : ConvexOn ℝ (Set.Ici 0) ψ := by
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy α β hα hβ hab
    have h := (clipRate_convex (p := a) hu).2
      (Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos (Set.mem_Ici.mp hx) hs))
      (Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos (Set.mem_Ici.mp hy) hs))
      hα hβ hab
    simp only [smul_eq_mul] at h ⊢
    rw [show α * (x + s) + β * (y + s) = (α * x + β * y) + s by
      linear_combination s * hab] at h
    exact h
  have hpay : P.payment i d = σ * s := R.removed_payment i
  have hψT : ψ T = σ := by
    rw [show ψ T = movingRate (W.erase d) u a s T from rfl,
      movingRate_recovered P R.mem i (R.removed_payment i) (R.recover i) le_rfl]
    exact clipRate_paymentSystem P i
  have hneed : removalOffer E φ d X R.amount i d 1 = s * ψ (max (out.headD 0) s - s) := by
    change s * ψ (max (out.headD 0) (1 * s) - 1 * s) = _
    rw [one_mul]
  by_cases hlight : 2 * S < 1
  · have hσ : 0 < σ := (P.rate_lower i).1.trans_le (P.rate_lower i).2
    have hTσ : σ * T = P.reserve i := div_mul_cancel₀ _ hT.ne'
    have hdt : P.payment i d ≤ S :=
      single_le_sum (f := P.payment i) (fun c _ => P.payment_nonneg _ _) R.mem
    have hspent : S < P.reserve i := by
      have hrow : P.reserve i + S = 1 := P.budget i
      linarith only [hrow, hlight]
    have hsT : s < T := by
      apply (mul_lt_mul_iff_of_pos_left hσ).mp
      rw [← hpay, hTσ]
      exact hdt.trans_lt hspent
    have hloss := movingRemoval_loss_before_head hs.le hpos ho (hhead.symm ▸ hsT) hcv
    rw [hhead, hψT] at hloss
    have hweight := movingRate_weighted_mono (a := a) hu
      (s := s) (t := T - s) (t' := T) (by rwa [sub_add_cancel]) (sub_le_self _ hs.le)
    change (T - s + s) * ψ (T - s) ≤ (T + s) * ψ T at hweight
    rw [sub_add_cancel, hψT, add_mul] at hweight
    have hL_eq : L = 2 * P.payment i d := by
      change (if 2 * S < 1 then _ else _) = _
      rw [if_pos hlight]
    rw [hL_eq, hpay]
    constructor
    · nlinarith only [hloss, hweight]
    · rw [hneed, hhead, max_eq_left hsT.le, show 2 * (σ * s) = s * (2 * σ) by ring]
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply (mul_le_mul_iff_of_pos_left hT).mp
      have htσ : s * σ ≤ T * σ := mul_le_mul_of_nonneg_right hsT.le hσ.le
      nlinarith only [hweight, htσ]
  · let H := a d / s
    have hdH : a d = s * H := by
      change a d = s * (a d / s)
      rw [mul_comm, div_mul_cancel₀ _ hs.ne']
    have htH (c : Fin m) (hc : c ∈ W) : a c ≤ u c * H := by
      rcases (E.utility_nonneg i c).eq_or_lt with hc₀ | hc₁
      · have hza : a c = 0 := R.zero_utility i c hc₀.symm
        rw [hza]
        change 0 ≤ E.utility i c * H
        rw [← hc₀]
        simp
      · rw [mul_comm]
        exact (div_le_iff₀ hc₁).mp (R.top i hs c hc hc₁)
    have hbudget : s * H + ∑ c ∈ X, a c = 1 := by
      rw [← hdH, W.add_sum_erase a R.mem]
      exact R.full i (le_of_not_gt hlight) hs
    have hh := movingRate_origin (a := a) hu hs (fun c hc => htH c (mem_of_mem_erase hc)) hbudget
    change ψ 0 = H at hh
    have hL_eq : L = a d := by
      change (if 2 * S < 1 then _ else _) = _
      rw [if_neg hlight]
    rw [hL_eq, hdH]
    constructor
    · have he := movingRemoval_loss hs.le hpos hne hanti hcv
      rwa [hh] at he
    · rw [hneed]
      apply mul_le_mul_of_nonneg_left _ hs.le
      rw [← hh]
      exact hanti (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (sub_nonneg.mpr (le_max_right _ _))) (sub_nonneg.mpr (le_max_right _ _))

theorem releaseAmounts_score_gain (hφ : E.IsPhantom φ)
    {P : PaymentSystem E q W (E.phantomReserve φ W)} (R : ReleaseAmounts P) :
    E.orderedScore q φ W P.payment <
      removalEndScore E q φ R.d (W.erase R.d) R.amount := by
  have hloss := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => by
    simpa only [removalUtility_at_origin hφ P R.mem R.amount R.removed_payment R.recover i]
      using (releaseAmounts_row_bounds hφ R i).1)
  rw [sum_sub_distrib] at hloss
  have hcost : E.costOf (W.erase R.d) + E.cost R.d = E.costOf W := W.sum_erase_add E.cost R.mem
  have hp : q * E.costOf W = q * E.costOf (W.erase R.d) + q * E.cost R.d := by
    rw [← mul_add, hcost]
  unfold Election.orderedScore removalEndScore
  linarith only [hloss, R.deficit, hp]

/-- The ordered rule uses at most the representation weights already spent. -/
theorem orderedWinner_budget_release (hφ : E.IsPhantom φ)
    {P : PaymentSystem E q W (E.phantomReserve φ W)} (h : E.OrderedWinner q φ W P) :
    q * E.costOf W ≤ ∑ i, min 1 (2 * ∑ c ∈ W, P.payment i c) := by
  by_contra hn
  obtain ⟨R⟩ := orderedWinner_release_amounts hφ h (lt_of_not_ge hn)
  let X := W.erase R.d
  have hd : R.d ∉ X := by simp [X]
  have ha (i : Fin n) (c : Fin m) : 0 ≤ R.amount i c :=
    (P.payment_nonneg i c).trans (R.payment_le_amount i c)
  have hcap (c : Fin m) (hc : c ∈ X) : ∑ i, R.amount i c ≤ q * E.cost c :=
    R.column_cap c (mem_of_mem_erase hc)
  have hstart (c : Fin m) (hc : c ∉ insert R.d X) :
      ∑ i, removalOffer E φ R.d X R.amount i c 0 ≤ q * E.cost c := by
    have hn : c ∉ W := by simpa only [X, insert_erase R.mem] using hc
    simpa only [X, removalOffer_at_origin hφ P R.mem R.amount R.removed_payment R.recover]
      using h.1 c hn
  obtain ⟨Y, b, hdY, hb, hcapY, hfin, hscore, hlast⟩ :=
    removal_walk hφ hd R.amount (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      ha hcap hstart
  obtain ⟨Q, hQ, hQoffer⟩ := removalEnd_clip hφ hdY b (fun i c _ => hb i c) hcapY
  have hweak : Q.WeaklyStable (fun _ => 1) := by
    intro c hc
    simp only [hQoffer]
    by_cases he : c = R.d
    · subst c
      have hbnd := sum_le_sum (fun i (_ : i ∈ univ) =>
        (hlast i).trans (releaseAmounts_row_bounds hφ R i).2)
      exact (hbnd.trans_lt R.deficit).le
    · apply hfin c
      intro hm
      exact (mem_insert.mp hm).elim he hc
  rw [← hQ] at hscore
  have hgt := (releaseAmounts_score_gain hφ R).trans_le hscore
  exact (not_lt_of_ge (h.2 Y Q hweak).1) hgt

theorem orderedWinner_cost_bound (hφ : E.IsPhantom φ)
    {P : PaymentSystem E q W (E.phantomReserve φ W)} (h : E.OrderedWinner q φ W P) :
    q * E.costOf W ≤ n := by
  have h := orderedWinner_budget_release hφ h
  calc
    _ ≤ ∑ i, min 1 (2 * ∑ c ∈ W, P.payment i c) := h
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum (fun _ _ => min_le_left _ _)
    _ = n := by simp

theorem orderedWinner_feasible (hφ : E.IsPhantom φ)
    {P : PaymentSystem E (E.rate .hare) W (E.phantomReserve φ W)}
    (h : E.OrderedWinner (E.rate .hare) φ W P) : E.feasible W := by
  have hcap := orderedWinner_cost_bound hφ h
  change ((n : ℝ) / E.budget) * E.costOf W ≤ n at hcap
  rw [div_mul_eq_mul_div, div_le_iff₀ E.budget_pos] at hcap
  have hn : (0 : ℝ) < n := by exact_mod_cast E.voters_pos
  exact (mul_le_mul_iff_of_pos_left hn).mp hcap

end AdditamentPB
