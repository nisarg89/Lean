import AdditamentCore.Proofs.Computation.Search
import AdditamentCore.Proofs.Ordered.Removal

/-! Eligibility, the movement of reserves, grid removal, and the iteration
bound for the rational local search. -/

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace AdditamentPB

variable {n m : ℕ}

def RationalSearchState.Eligible (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) : Prop :=
  (∀ i c, 0 ≤ S.amount i c) ∧ (∀ i, 0 ≤ rationalUnspent S i) ∧
    (∀ i c, (c ∉ S.selected ∨ E.utility i c = 0) → S.amount i c = 0) ∧
    (∀ i, ∀ c ∈ S.selected,
      S.amount i c ≤ E.utility i c * rationalUnspent S i / E.reserveSize S.selected i) ∧
    (∀ c ∈ S.selected, (∑ i, S.amount i c) ≤ q * (E.cost c : ℚ)) ∧
    ∀ c ∉ S.selected, (∑ i, rationalOffer E S i c) ≤ q * (E.cost c : ℚ)

def RationalSearchState.FullyStable (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) : Prop :=
  S.Eligible E q ∧ ∀ c ∉ S.selected, (∑ i, rationalOffer E S i c) < q * (E.cost c : ℚ)

def RationalSearchState.capCost (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) : ℚ :=
  ∑ c ∈ S.selected, q * (E.cost c : ℚ)

noncomputable def RationalSearchState.score (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) : ℝ :=
  (∑ i, E.toElection.orderedUtility (E.phantom : ℝ) S.selected
    (fun i c => (S.amount i c : ℝ)) i) - (S.capCost E q : ℝ)

structure PreparedDeletion (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) where
  target : Fin m
  target_selected : target ∈ S.selected
  amounts : Fin n → Fin m → ℚ
  amount_nonneg : ∀ i c, 0 ≤ amounts i c
  row_cap : ∀ i, (∑ c ∈ S.selected, amounts i c) ≤ 1
  amount_support : ∀ i c, (c ∉ S.selected ∨ E.utility i c = 0) → amounts i c = 0
  col_cap : ∀ c ∈ S.selected, (∑ i, amounts i c) ≤ q * (E.cost c : ℚ)
  deficit : (∑ i, amounts i target) + δ / 2 ≤ q * (E.cost target : ℚ)
  target_tight : ∀ i, 0 < E.utility i target → (∑ c ∈ S.selected, amounts i c) = 1
  target_max_ratio : ∀ i, ∀ c ∈ S.selected, 0 < E.utility i target → 0 < E.utility i c →
    amounts i c / E.utility i c ≤ amounts i target / E.utility i target
  clipped_eligible : (rationalClip E ⟨S.selected, amounts⟩).Eligible E q
  score_le : S.score E q ≤ (rationalClip E ⟨S.selected, amounts⟩).score E q

private theorem foldSmallest_spec {α : Type*} (xs : List α) (u : α → ℚ)
    {s : ℚ} (hs : 0 < s) :
    let z := xs.foldl (fun s c => if 0 < u c then min s (u c) else s) s
    0 < z ∧ z ≤ s ∧ ∀ c ∈ xs, 0 < u c → z ≤ u c := by
  induction xs generalizing s with
  | nil => exact ⟨hs, le_rfl, by simp⟩
  | cons c xs ih =>
    let s' := if 0 < u c then min s (u c) else s
    have hs' : 0 < s' ∧ s' ≤ s := by
      by_cases hc : 0 < u c
      · simpa only [s', if_pos hc] using And.intro (lt_min hs hc) (min_le_left s (u c))
      · simpa [s', hc] using hs
    obtain ⟨hz, hzs, hn⟩ := ih hs'.1
    refine ⟨hz, hzs.trans hs'.2, fun d hd hd' => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hzs.trans (by simpa only [s', if_pos hd'] using min_le_right s (u d))
    · exact hn d hd hd'

private theorem matrixSmallest_spec {E : RationalElection n m} (rows : List (Fin n))
    {s : ℚ} (hs : 0 < s) :
    let z := rows.foldl (fun s i =>
      (List.finRange m).foldl (fun t c => if 0 < E.utility i c then min t (E.utility i c) else t) s) s
    0 < z ∧ z ≤ s ∧ ∀ i ∈ rows, ∀ c, 0 < E.utility i c → z ≤ E.utility i c := by
  induction rows generalizing s with
  | nil => exact ⟨hs, le_rfl, by simp⟩
  | cons i rows ih =>
    have ⟨hs', hs'le, hw⟩ := foldSmallest_spec (List.finRange m) (E.utility i) hs
    have ⟨hz, hzle, hu⟩ := ih hs'
    refine ⟨hz, hzle.trans hs'le, fun j hj c hc => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hzle.trans (hw c (List.mem_finRange c) hc)
    · exact hu j hj c hc

theorem rationalPhantom_isPhantom (E : RationalElection n m) :
    E.toElection.IsPhantom (E.phantom : ℝ) := by
  have ⟨hpos, _, hmin⟩ :=
    matrixSmallest_spec (E := E) (List.finRange n) (s := 1) (by norm_num)
  refine ⟨?_, ?_⟩
  · exact_mod_cast (div_pos hpos (by norm_num : (0 : ℚ) < 2))
  · intro i c hu
    change (0 : ℝ) < (E.utility i c : ℝ) at hu
    change (E.phantom : ℝ) < (E.utility i c : ℝ)
    have hc : (0 : ℚ) < E.utility i c := by exact_mod_cast hu
    have hm := hmin i (List.mem_finRange i) c hc
    have hp : E.phantom < E.utility i c := by
      unfold RationalElection.phantom
      linarith only [hm, hc]
    exact_mod_cast hp

private theorem foldLargest_spec {α : Type*} (xs : List α) (u : α → ℚ)
    (ok : α → Prop) [DecidablePred ok] (s : ℚ) :
    let z := xs.foldl (fun s c => if ok c then max s (u c) else s) s
    s ≤ z ∧ (∀ c ∈ xs, ok c → u c ≤ z) ∧
      ∀ a : ℝ, (s : ℝ) ≤ a → (∀ c ∈ xs, ok c → (u c : ℝ) ≤ a) → (z : ℝ) ≤ a := by
  induction xs generalizing s with
  | nil => exact ⟨le_rfl, by simp, fun _ h _ => h⟩
  | cons c xs ih =>
    let s' := if ok c then max s (u c) else s
    have hss : s ≤ s' := by
      by_cases hc : ok c
      · simpa only [s', if_pos hc] using le_max_left s (u c)
      · simp [s', hc]
    obtain ⟨hsz, hu, hupper⟩ := ih s'
    refine ⟨hss.trans hsz, ?_, ?_⟩
    · intro d hd hd'
      rcases List.mem_cons.mp hd with rfl | hd
      · exact (show u d ≤ s' by simpa only [s', if_pos hd'] using le_max_right s (u d)).trans hsz
      · exact hu d hd hd'
    · intro a ha hx
      apply hupper a _ (fun d hd hd' => hx d (List.mem_cons_of_mem _ hd) hd')
      by_cases hc : ok c
      · have h := hx c List.mem_cons_self hc
        rcases le_total s (u c) with hh | hh
        · simpa only [s', if_pos hc, max_eq_right hh] using h
        · simpa only [s', if_pos hc, max_eq_left hh] using ha
      · simpa only [s', if_neg hc] using ha

theorem rationalReserve_eq (E : RationalElection n m) (W : Finset (Fin m)) (i : Fin n) :
    (E.reserveSize W i : ℝ) = E.toElection.phantomReserve (E.phantom : ℝ) W i := by
  have h := foldLargest_spec (List.finRange m) (E.utility i) (fun c => c ∉ W) E.phantom
  simp only [ite_not] at h
  change E.phantom ≤ E.reserveSize W i ∧
    (∀ c ∈ List.finRange m, c ∉ W → E.utility i c ≤ E.reserveSize W i) ∧
    ∀ a : ℝ, (E.phantom : ℝ) ≤ a →
      (∀ c ∈ List.finRange m, c ∉ W → (E.utility i c : ℝ) ≤ a) →
      (E.reserveSize W i : ℝ) ≤ a at h
  apply le_antisymm
  · apply h.2.2 _ (le_max_right _ _)
    intro c _ hc
    have hq := E.toElection.utility_le_favoriteIn i (W := W) (X := Finset.univ)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    exact hq.trans (le_max_left _ _)
  · apply max_le _ (by exact_mod_cast h.1)
    have hpos : (0 : ℝ) ≤ (E.reserveSize W i : ℝ) :=
      (rationalPhantom_isPhantom E).1.le.trans (by exact_mod_cast h.1)
    exact E.toElection.favoriteIn_le_of_forall i hpos (fun c hc => by
      change (E.utility i c : ℝ) ≤ (E.reserveSize W i : ℝ)
      exact_mod_cast h.2.1 c (List.mem_finRange c) (Finset.mem_sdiff.mp hc).2)

private theorem rationalReserve_pos (E : RationalElection n m) (W : Finset (Fin m)) (i : Fin n) :
    0 < E.reserveSize W i := by
  have h := (rationalPhantom_isPhantom E).1.trans_le (le_max_right
    (E.toElection.favorite i W) (E.phantom : ℝ))
  change 0 < E.toElection.phantomReserve (E.phantom : ℝ) W i at h
  rw [← rationalReserve_eq E W i] at h
  exact_mod_cast h

private theorem rationalUtility_le_reserveSize (E : RationalElection n m) (W : Finset (Fin m))
    (i : Fin n) {c : Fin m} (hc : c ∉ W) :
    E.utility i c ≤ E.reserveSize W i := by
  have h := E.toElection.utility_le_favoriteIn i (W := W) (X := Finset.univ)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
  have h' := h.trans (le_max_left _ (E.phantom : ℝ))
  change (E.utility i c : ℝ) ≤ E.toElection.phantomReserve (E.phantom : ℝ) W i at h'
  rw [← rationalReserve_eq] at h'
  exact_mod_cast h'

theorem initialSearchState_eligible (E : RationalElection n m) (q : ℚ) (hq : 0 ≤ q) :
    (initialSearchState E q).Eligible E q := by
  classical
  let S := initialSearchState E q
  have hf (i : Fin n) : rationalUnspent S i = 1 := by
    simp [rationalUnspent, S, initialSearchState]
  have hs (i : Fin n) (c : Fin m) : S.amount i c = 0 := rfl
  change S.Eligible E q
  refine ⟨fun _ _ => le_rfl, fun i => by rw [hf]; norm_num, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro i c hc
    rw [hs, hf, mul_one]
    exact div_nonneg (E.utility_nonneg i c) (rationalReserve_pos E S.selected i).le
  · intro c hc
    simpa only [hs, Finset.sum_const_zero] using mul_nonneg hq (by positivity : (0 : ℚ) ≤ E.cost c)
  · intro c hc
    change c ∉ Finset.univ.filter (fun c => q * (E.cost c : ℚ) ≤ n) at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc
    have h (i : Fin n) : rationalOffer E S i c ≤ 1 := by
      rw [rationalOffer, hf, mul_one]
      apply (div_le_one₀ (rationalReserve_pos E S.selected i)).2
      exact rationalUtility_le_reserveSize E S.selected i (by
        change c ∉ Finset.univ.filter _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hc)
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℚ) := Finset.sum_le_sum (fun i _ => h i)
      _ ≤ _ := by simpa using hc.le

private noncomputable def RationalSearchState.toPaymentSystem
    {E : RationalElection n m} {q : ℚ} {S : RationalSearchState n m} (hS : S.Eligible E q) :
    PaymentSystem E.toElection (q : ℝ) S.selected
      (E.toElection.phantomReserve (E.phantom : ℝ) S.selected) where
  payment i c := S.amount i c
  reserve i := rationalUnspent S i
  reserveSize_pos i := by
    rw [← rationalReserve_eq]
    exact_mod_cast rationalReserve_pos E S.selected i
  payment_nonneg i c := by exact_mod_cast hS.1 i c
  payment_outside i c hc := by exact_mod_cast hS.2.2.1 i c (Or.inl hc)
  reserve_nonneg i := by exact_mod_cast hS.2.1 i
  budget i := by
    have h : rationalUnspent S i + (∑ c ∈ S.selected, S.amount i c) = 1 := by
      unfold rationalUnspent
      ring
    exact_mod_cast h
  cap c hc := by
    have h := hS.2.2.2.2.1 c hc
    change (∑ i, (S.amount i c : ℝ)) ≤ (q : ℝ) * E.cost c
    exact_mod_cast h
  payment_le i c hc := by
    rw [← rationalReserve_eq]
    have h := hS.2.2.2.1 i c hc
    change (S.amount i c : ℝ) ≤
      (rationalUnspent S i : ℝ) / (E.reserveSize S.selected i : ℝ) * (E.utility i c : ℝ)
    have hh : S.amount i c ≤ rationalUnspent S i / E.reserveSize S.selected i * E.utility i c := by
      convert h using 1
      ring
    exact_mod_cast hh

theorem no_block_of_fullyStable {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m} (hS : S.FullyStable E q)
    (D : Deviation n m) (hD : (q : ℝ) * E.toElection.deviationCost D ≤ ∑ i, D.y i) :
    ¬ E.toElection.blocks S.selected D (fun i => E.toElection.favorite i S.selected) 1 := by
  let P := S.toPaymentSystem hS.1
  have hoff (i : Fin n) (c : Fin m) : P.offer (fun _ => 1) i c =
      (rationalOffer E S i c : ℝ) := by
    unfold PaymentSystem.offer PaymentSystem.rate rationalOffer
    change 1 * ((rationalUnspent S i : ℝ) / E.toElection.phantomReserve (E.phantom : ℝ)
      S.selected i) * (E.utility i c : ℝ) = _
    rw [← rationalReserve_eq]
    push_cast
    ring
  have hstable : P.Stable (fun _ => 1) := by
    intro c hc
    simp_rw [hoff]
    have h := hS.2 c hc
    change (∑ i, (rationalOffer E S i c : ℝ)) < (q : ℝ) * E.cost c
    exact_mod_cast h
  exact exact_payment_no_block (rationalPhantom_isPhantom E) P hstable D hD

private theorem rationalScanRate_cast (W : Finset (Fin m)) (u p : Fin m → ℚ) {t : ℚ}
    (ht : 0 < t) (hu : ∀ c, 0 ≤ u c) (hp : ∀ c, 0 ≤ p c) :
    (rationalClipScanRate W u p t : ℝ) =
      clipRate W (fun c => (u c : ℝ)) (fun c => (p c : ℝ)) (t : ℝ) := by
  rw [rationalClipScanRate_eq W u p ht hu hp]
  symm
  apply clipRate_eq_of_load (fun c _ => by exact_mod_cast hu c) (by exact_mod_cast ht)
  have h := (rationalClipRate_spec W u p ht hu hp).2
  unfold clipLoad
  have h' := congrArg (fun x : ℚ => (x : ℝ)) h
  push_cast [Rat.cast_min] at h'
  exact h'

private theorem paymentSystem_offer_cast {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m}
    (P : PaymentSystem E.toElection (q : ℝ) S.selected
      (E.toElection.phantomReserve (E.phantom : ℝ) S.selected))
    (hp : ∀ i c, P.payment i c = (S.amount i c : ℝ)) (i : Fin n) (c : Fin m) :
    P.offer (fun _ => 1) i c = (rationalOffer E S i c : ℝ) := by
  have hres := P.budget i
  have h : P.reserve i = (rationalUnspent S i : ℝ) := by
    simp_rw [hp] at hres
    unfold rationalUnspent
    push_cast
    linarith only [hres]
  unfold PaymentSystem.offer PaymentSystem.rate rationalOffer
  rw [h, ← rationalReserve_eq]
  change 1 * ((rationalUnspent S i : ℝ) / (E.reserveSize S.selected i : ℝ)) *
    (E.utility i c : ℝ) = _
  push_cast
  ring

private theorem eligible_of_paymentSystem {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m}
    (P : PaymentSystem E.toElection (q : ℝ) S.selected
      (E.toElection.phantomReserve (E.phantom : ℝ) S.selected))
    (hp : ∀ i c, P.payment i c = (S.amount i c : ℝ))
    (hweak : P.WeaklyStable (fun _ => 1)) :
    S.Eligible E q := by
  have hres (i : Fin n) : P.reserve i = (rationalUnspent S i : ℝ) := by
    have h := P.budget i
    simp_rw [hp] at h
    unfold rationalUnspent
    push_cast
    linarith only [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c
    have h := P.payment_nonneg i c
    rw [hp] at h
    exact_mod_cast h
  · intro i
    have h := P.reserve_nonneg i
    rw [hres] at h
    exact_mod_cast h
  · intro i c hc
    have h : P.payment i c = 0 := by
      rcases hc with hc | hc
      · exact P.payment_outside i c hc
      · by_cases hmem : c ∈ S.selected
        · have hh := P.payment_le i c hmem
          have he : E.toElection.utility i c = 0 := by change (E.utility i c : ℝ) = 0; exact_mod_cast hc
          rw [he, mul_zero] at hh
          exact le_antisymm hh (P.payment_nonneg i c)
        · exact P.payment_outside i c hmem
    rw [hp] at h
    exact_mod_cast h
  · intro i c hc
    have h := P.payment_le i c hc
    rw [hp, hres, ← rationalReserve_eq] at h
    change (S.amount i c : ℝ) ≤ (rationalUnspent S i : ℝ) / (E.reserveSize S.selected i : ℝ) *
      (E.utility i c : ℝ) at h
    have hr : S.amount i c ≤ rationalUnspent S i / E.reserveSize S.selected i * E.utility i c := by
      exact_mod_cast h
    convert hr using 1
    ring
  · intro c hc
    have h := P.cap c hc
    simp_rw [hp] at h
    change (∑ i, (S.amount i c : ℝ)) ≤ (q : ℝ) * (E.cost c : ℝ) at h
    exact_mod_cast h
  · intro c hc
    have h := hweak c hc
    simp_rw [paymentSystem_offer_cast P hp] at h
    change (∑ i, (rationalOffer E S i c : ℝ)) ≤ (q : ℝ) * (E.cost c : ℝ) at h
    exact_mod_cast h

private theorem score_eq_orderedScore (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) :
    S.score E q = E.toElection.orderedScore (q : ℝ) (E.phantom : ℝ) S.selected
      (fun i c => (S.amount i c : ℝ)) := by
  unfold RationalSearchState.score RationalSearchState.capCost Election.orderedScore Election.costOf
  push_cast
  rw [Finset.mul_sum]
  rfl

theorem rationalAdd_progress {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m} (hS : S.Eligible E q) {c : Fin m} (hc : c ∉ S.selected)
    (heq : (∑ i, rationalOffer E S i c) = q * (E.cost c : ℚ)) :
    (rationalAdd E S c).Eligible E q ∧ S.score E q ≤ (rationalAdd E S c).score E q := by
  classical
  let a (i : Fin n) (d : Fin m) := if d = c then rationalOffer E S i c else S.amount i d
  let P := RationalSearchState.toPaymentSystem (S := S) hS
  have hP (i : Fin n) (d : Fin m) : P.payment i d = (S.amount i d : ℝ) := rfl
  have hOffer := paymentSystem_offer_cast P hP
  have hW : P.WeaklyStable (fun _ => 1) := by
    intro d hd
    simp_rw [hOffer]
    change (∑ i, (rationalOffer E S i d : ℝ)) ≤ (q : ℝ) * (E.cost d : ℝ)
    exact_mod_cast hS.2.2.2.2.2 d hd
  have hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ (q : ℝ) * E.toElection.cost c := hW c hc
  let Q := orderedAdd (rationalPhantom_isPhantom E) P hc hcap
  have hQ : Q.WeaklyStable (fun _ => 1) :=
    orderedAdd_weaklyStable (rationalPhantom_isPhantom E) P hc hcap hW
  let T := rationalAdd E S c
  change T.Eligible E q ∧ S.score E q ≤ T.score E q
  have hT : T.selected = insert c S.selected := rfl
  have ha (i : Fin n) (d : Fin m) : 0 ≤ a i d := by
    by_cases hd : d = c
    · subst d
      change 0 ≤ if c = c then rationalOffer E S i c else S.amount i c
      rw [if_pos rfl]
      exact div_nonneg (mul_nonneg (E.utility_nonneg i c) (hS.2.1 i))
        (rationalReserve_pos E S.selected i).le
    · simp only [a, if_neg hd]
      exact hS.1 i d
  have hAr (i : Fin n) :
      (fun d => if d = c then P.offer (fun _ => 1) i c else P.payment i d) =
        (fun d => (a i d : ℝ)) := by
    funext d
    by_cases hd : d = c
    · simp [hd, hOffer, a]
    · simp [hd, hP, a]
  have hpay (i : Fin n) (d : Fin m) : Q.payment i d = (T.amount i d : ℝ) := by
    change clipPayment (insert c S.selected) (E.toElection.utility i)
      (fun d => if d = c then P.offer (fun _ => 1) i c else P.payment i d)
      (E.toElection.phantomReserve (E.phantom : ℝ) (insert c S.selected) i) d = _
    rw [hAr, ← rationalReserve_eq]
    by_cases hd : d ∈ insert c S.selected
    · change (if d ∈ insert c S.selected then
          min ((a i d : ℚ) : ℝ) ((E.utility i d : ℝ) *
            clipRate (insert c S.selected) (fun j => (E.utility i j : ℝ)) (fun j => (a i j : ℝ))
              (E.reserveSize (insert c S.selected) i : ℝ)) else 0) = _
      rw [if_pos hd, ← rationalScanRate_cast _ _ _ (rationalReserve_pos E _ i) (E.utility_nonneg i) (ha i)]
      change _ = (((if d ∈ insert c S.selected then
        min (a i d) (E.utility i d * rationalClipScanRate (insert c S.selected) (E.utility i) (a i)
          (E.reserveSize (insert c S.selected) i)) else 0) : ℚ) : ℝ)
      rw [if_pos hd]
      push_cast [Rat.cast_min]
      rfl
    · rw [clipPayment, if_neg hd]
      change (0 : ℝ) = (((if d ∈ insert c S.selected then
        min (a i d) (E.utility i d * rationalClipScanRate (insert c S.selected) (E.utility i) (a i)
          (E.reserveSize (insert c S.selected) i)) else 0) : ℚ) : ℝ)
      simp [hd]
  have hP' : (fun i d => (S.amount i d : ℝ)) = P.payment := by funext i d; exact (hP i d).symm
  have hQ' : (fun i d => (T.amount i d : ℝ)) = Q.payment := by funext i d; exact (hpay i d).symm
  refine ⟨eligible_of_paymentSystem (S := T) Q hpay hQ, ?_⟩
  rw [score_eq_orderedScore, score_eq_orderedScore, hP', hQ', hT]
  have hgain := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => orderedAdd_gain (rationalPhantom_isPhantom E) P hc hcap i)
  have he : (∑ i, P.offer (fun _ => 1) i c) = (q : ℝ) * E.toElection.cost c := by
    simp_rw [hOffer]
    change (∑ i, (rationalOffer E S i c : ℝ)) = (q : ℝ) * (E.cost c : ℝ)
    exact_mod_cast heq
  rw [he, Finset.sum_sub_distrib] at hgain
  have hcost : E.toElection.costOf (insert c S.selected) =
    E.toElection.cost c + E.toElection.costOf S.selected := Finset.sum_insert hc
  unfold Election.orderedScore
  rw [hcost]
  nlinarith only [hgain]

/-- The contribution of a source is exactly the drop in the unpaid balance. -/
theorem transferSource_eq {left source : ℚ} (hs : 0 ≤ source) :
    min source (max 0 left) = max 0 left - max 0 (left - source) := by
  rcases le_or_gt left 0 with hl | hl
  · rw [max_eq_left hl, min_eq_right hs, max_eq_left (by linarith : left - source ≤ 0), sub_zero]
  · rw [max_eq_right hl.le]
    rcases le_or_gt left source with h | h
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_left h.le, max_eq_right (sub_nonneg.mpr h.le)]
      ring

/-- Capping each ordered source at the remaining need consumes the minimum of
the total available and the initial need. -/
theorem sum_transferSources {m : ℕ} (source : Fin m → ℚ) (hs : ∀ c, 0 ≤ source c)
    {left : ℚ} (hl : 0 ≤ left) :
    (∑ c, min (source c) (max 0 (left - ∑ e ∈ univ.filter (fun e => e < c), source e))) =
      min (∑ c, source c) left := by
  let ext (j : ℕ) := if h : j < m then source ⟨j, h⟩ else 0
  have hext (c : Fin m) : ext c.val = source c := dif_pos c.isLt
  let pref (j : ℕ) := ∑ e ∈ range j, ext e
  have hp (c : Fin m) : (∑ e ∈ univ.filter (fun e => e < c), source e) = pref c.val := by
    rw [sum_filter]
    let f (e : ℕ) := if e < c.val then ext e else 0
    calc
      _ = ∑ e : Fin m, f e.val := by
        apply sum_congr rfl
        intro e _
        by_cases h : e < c <;> simp only [f, Fin.lt_def] at * <;> simp [h, hext]
      _ = ∑ e ∈ range m, f e := Fin.sum_univ_eq_sum_range f m
      _ = pref c.val := by
        rw [← sum_filter]
        congr 1
        ext e
        simp only [mem_filter, mem_range]
        exact and_iff_right_of_imp (fun h : e < c.val => h.trans c.isLt)
  let remain (j : ℕ) := max 0 (left - pref j)
  have hcon (c : Fin m) :
      min (source c) (max 0 (left - ∑ e ∈ univ.filter (fun e => e < c), source e)) =
        remain c.val - remain (c.val + 1) := by
    rw [hp c, transferSource_eq (hs c)]
    change _ = max 0 (left - pref c.val) - max 0 (left - pref (c.val + 1))
    rw [show pref (c.val + 1) = pref c.val + source c by
      simp only [pref, sum_range_succ, hext], sub_add_eq_sub_sub]
  have hsum : pref m = ∑ c, source c := by
    change (∑ e ∈ range m, ext e) = _
    rw [← Fin.sum_univ_eq_sum_range ext m]
    exact sum_congr rfl (fun c _ => hext c)
  have hs' : 0 ≤ pref m := by rw [hsum]; exact sum_nonneg (fun c _ => hs c)
  calc
    _ = ∑ c : Fin m, (remain c.val - remain (c.val + 1)) := sum_congr rfl (fun c _ => hcon c)
    _ = ∑ j ∈ range m, (remain j - remain (j + 1)) := Fin.sum_univ_eq_sum_range (fun j => remain j - remain (j + 1)) m
    _ = remain 0 - remain m := by
      calc
        _ = -(∑ j ∈ range m, (remain (j + 1) - remain j)) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl (fun j _ => by ring)
        _ = _ := by rw [sum_range_sub]; ring
    _ = min (∑ c, source c) left := by
      rw [← hsum]
      have hh := (transferSource_eq (left := left) hs').symm
      simpa only [remain, show pref 0 = 0 by simp [pref], sub_zero, max_eq_right hl] using hh

/-- Moving money from sources above a fixed rate into a recipient at or below
that rate weakly increases clipped spending at every test rate. -/
theorem transfer_clippedSum_mono {ι : Type*} [DecidableEq ι] {W : Finset ι}
    {d : ι} {u old new : ι → ℚ} {h : ℚ} (hd : d ∈ W) (hdu : 0 < u d) (hu : ∀ c ∈ W, 0 ≤ u c)
    (hraise : old d ≤ new d) (hroom : new d ≤ u d * h)
    (hsources : ∀ c ∈ W.erase d, new c ≤ old c ∧ (new c < old c → u c * h ≤ new c))
    (hsum : (∑ c ∈ W.erase d, (old c - new c)) ≤ new d - old d) (s : ℚ) :
    (∑ c ∈ W, min (old c) (u c * s)) ≤ ∑ c ∈ W, min (new c) (u c * s) := by
  rw [← sum_erase_add W _ hd, ← sum_erase_add W (fun c => min (new c) (u c * s)) hd]
  by_cases hsmall : u d * s ≤ new d
  · apply add_le_add _ (min_le_min_right _ hraise)
    apply sum_le_sum
    intro c hc
    rcases (hsources c hc).1.lt_or_eq with hlt | heq
    · have hvs : u c * s ≤ u c * h := by
        have hh : s ≤ h := (mul_le_mul_iff_right₀ hdu).1
          (by simpa only [mul_comm (u d)] using hsmall.trans hroom)
        exact mul_le_mul_of_nonneg_left hh (hu c (mem_of_mem_erase hc))
      exact (min_le_right _ _).trans (by rw [min_eq_right (hvs.trans ((hsources c hc).2 hlt))])
    · rw [heq]
  · have hlarge : new d ≤ u d * s := le_of_lt (lt_of_not_ge hsmall)
    rw [min_eq_left hlarge, min_eq_left (hraise.trans hlarge)]
    have hdiff (c : ι) (hc : c ∈ W.erase d) :
        min (old c) (u c * s) - min (new c) (u c * s) ≤ old c - new c := by
      rcases le_or_gt (new c) (u c * s) with hh | hh
      · rw [min_eq_left hh]
        exact sub_le_sub_right (min_le_left _ _) _
      · rw [min_eq_right hh.le, min_eq_right (hh.le.trans (hsources c hc).1)]
        simpa only [sub_self] using sub_nonneg.mpr (hsources c hc).1
    have ht := sum_le_sum hdiff
    rw [sum_sub_distrib] at ht
    linarith only [ht, hsum]

theorem clipRate_drop_le {ι : Type*} [DecidableEq ι]
    (W : Finset ι) (u p : ι → ℝ) (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    {lo hi : ℝ} (hlo : 0 < lo) (h : lo ≤ hi) :
    clipRate W u p lo - clipRate W u p hi ≤ (hi - lo) / (lo * hi) := by
  have hhi := hlo.trans_le h
  let l := clipRate W u p lo
  let r := clipRate W u p hi
  have hr : r ≤ l := (clipRate_strictAnti hu).antitoneOn hlo hhi h
  have hlLoad : lo * l + (∑ c ∈ W, min (p c) (u c * l)) = 1 := clipRate_spec hu hlo
  have hrLoad : hi * r + (∑ c ∈ W, min (p c) (u c * r)) = 1 := clipRate_spec hu hhi
  have hle : (∑ c ∈ W, min (p c) (u c * r)) ≤ ∑ c ∈ W, min (p c) (u c * l) :=
    Finset.sum_le_sum (fun c hc => min_le_min_left _ (mul_le_mul_of_nonneg_left hr (hu c hc)))
  have hlr : (l - r) * lo ≤ (hi - lo) * r := by
    nlinarith only [hlLoad, hrLoad, hle]
  apply (le_div_iff₀ (mul_pos hlo hhi)).2
  have hupper : r ≤ 1 / hi := (clipRate_bounds hu hp hhi).2
  have hupper' : r * hi ≤ 1 := (le_div_iff₀ hhi).1 hupper
  have hlr' := mul_le_mul_of_nonneg_right hlr hhi.le
  have hlast := mul_le_mul_of_nonneg_left hupper' (sub_nonneg.mpr h)
  nlinarith only [hlr', hlast]

theorem movingOffer_lipschitz_row {ι : Type*} [DecidableEq ι]
    (W : Finset ι) (u p : ι → ℝ) (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    {a s v θ θ' : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hv : 0 ≤ v) (hv₁ : v ≤ a)
    (htimes : θ ≤ θ') (htime : θ' ≤ 1) :
    let lo := max 0 (a - θ' * s) + s
    let hi := max 0 (a - θ * s) + s
    0 ≤ v * (clipRate W u p lo - clipRate W u p hi) ∧
      v * (clipRate W u p lo - clipRate W u p hi) ≤ θ' - θ := by
  let lo := max 0 (a - θ' * s) + s
  let hi := max 0 (a - θ * s) + s
  have hlo₀ : s ≤ lo := le_add_of_nonneg_left (le_max_left _ _)
  have hlo₁ : a ≤ lo := by
    have h := le_max_right 0 (a - θ' * s)
    have hh := mul_le_mul_of_nonneg_right htime hs
    dsimp [lo]
    linarith only [h, hh]
  have hlo : 0 < lo := ha.trans_le hlo₁
  have hle : lo ≤ hi := by
    dsimp [lo, hi]
    have h := mul_le_mul_of_nonneg_right htimes hs
    exact add_le_add_left (max_le_max_left _ (sub_le_sub_left h _)) _
  have hhi : 0 < hi := hlo.trans_le hle
  have hθ : 0 ≤ θ' - θ := sub_nonneg.mpr htimes
  have hdiff : hi - lo ≤ (θ' - θ) * s := by
    dsimp only [hi, lo]
    rw [add_sub_add_right_eq_sub]
    apply sub_le_iff_le_add.mpr
    apply max_le
    · exact add_nonneg (mul_nonneg hθ hs) (le_max_left _ _)
    · have h := le_max_right 0 (a - θ' * s)
      nlinarith only [h]
  change 0 ≤ v * (clipRate W u p lo - clipRate W u p hi) ∧
    v * (clipRate W u p lo - clipRate W u p hi) ≤ θ' - θ
  refine ⟨mul_nonneg hv (sub_nonneg.mpr ((clipRate_strictAnti hu).antitoneOn hlo hhi hle)), ?_⟩
  have hbound := clipRate_drop_le W u p hu hp hlo hle
  have hlow := hv₁.trans hlo₁
  have hprod : v * s ≤ lo * hi := mul_le_mul hlow (hlo₀.trans hle) hs hlo.le
  calc
    _ ≤ v * ((hi - lo) / (lo * hi)) := mul_le_mul_of_nonneg_left hbound hv
    _ ≤ v * (((θ' - θ) * s) / (lo * hi)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff (mul_nonneg hlo.le hhi.le)) hv
    _ = (θ' - θ) * (v * s / (lo * hi)) := by ring
    _ ≤ (θ' - θ) * 1 := mul_le_mul_of_nonneg_left ((div_le_one₀ (mul_pos hlo hhi)).2 hprod) hθ
    _ = _ := mul_one _

private def maxDeficitStep {ι : Type*} [DecidableEq ι] (W : Finset ι) (f : ι → ℚ)
    (best : Option ι) (c : ι) : Option ι :=
  if c ∈ W then
    match best with
    | none => some c
    | some d => if f d < f c then some c else some d
  else best

/-- The scan remembers a selected candidate with largest observed deficit. -/
private theorem fold_maxDeficit {ι : Type*} [DecidableEq ι] (W : Finset ι) (f : ι → ℚ)
    (xs : List ι) (b : Option ι) (hb : ∀ c, b = some c → c ∈ W) :
    let result := xs.foldl (maxDeficitStep W f) b
    (∀ c, result = some c → c ∈ W) ∧
      (∀ c, b = some c ∨ (c ∈ xs ∧ c ∈ W) → ∃ d, result = some d ∧ f c ≤ f d) := by
  induction xs generalizing b with
  | nil =>
    refine ⟨hb, ?_⟩
    intro c hc
    exact ⟨c, hc.resolve_right (by simp), le_rfl⟩
  | cons a xs ih =>
    let b' := maxDeficitStep W f b a
    dsimp only [List.foldl]
    have hb' : ∀ c, b' = some c → c ∈ W := by
      intro c hc
      by_cases ha : a ∈ W
      · cases b with
        | none =>
          have he : a = c := by simpa [b', maxDeficitStep, ha] using hc
          exact he ▸ ha
        | some d =>
          by_cases h : f d < f a
          · have he : a = c := by simpa [b', maxDeficitStep, ha, h] using hc
            exact he ▸ ha
          · exact hb c (by simpa [b', maxDeficitStep, ha, h] using hc)
      · exact hb c (by simpa [b', maxDeficitStep, ha] using hc)
    have hprev : ∀ c, b = some c ∨ (c = a ∧ a ∈ W) → ∃ d, b' = some d ∧ f c ≤ f d := by
      intro c hc
      by_cases ha : a ∈ W
      · cases b with
        | none =>
          have he : c = a := by simpa [ha] using hc
          exact ⟨a, by simp [b', maxDeficitStep, ha], he ▸ le_rfl⟩
        | some k =>
          by_cases hk : f k < f a
          · refine ⟨a, by simp [b', maxDeficitStep, ha, hk], ?_⟩
            rcases hc with he | ⟨rfl, _⟩
            · have he' : k = c := Option.some.inj he
              exact he' ▸ hk.le
            · exact le_rfl
          · refine ⟨k, by simp [b', maxDeficitStep, ha, hk], ?_⟩
            rcases hc with he | ⟨rfl, _⟩
            · have he' : k = c := Option.some.inj he
              exact he' ▸ le_rfl
            · exact le_of_not_gt hk
      · exact ⟨c, by simpa [b', maxDeficitStep, ha] using hc.resolve_right (fun h => ha h.2), le_rfl⟩
    obtain ⟨hmem, hmax⟩ := ih b' hb'
    refine ⟨hmem, ?_⟩
    rintro c (hc | ⟨hc, hw⟩)
    · obtain ⟨d, hd, hcd⟩ := hprev c (Or.inl hc)
      obtain ⟨e, he, hde⟩ := hmax d (Or.inl hd)
      exact ⟨e, he, hcd.trans hde⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · obtain ⟨d, hd, hcd⟩ := hprev c (Or.inr ⟨rfl, hw⟩)
        obtain ⟨e, he, hde⟩ := hmax d (Or.inl hd)
        exact ⟨e, he, hcd.trans hde⟩
      · exact hmax c (Or.inr ⟨hc, hw⟩)

/-- The executable target selector attains the maximum funded deficit. -/
theorem mostUnderfunded_spec {n m : ℕ} (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (hW : S.selected.Nonempty) :
    ∃ d ∈ S.selected, mostUnderfunded E q S = some d ∧
      ∀ c ∈ S.selected, q * (E.cost c : ℚ) - ∑ i, S.amount i c ≤
        q * (E.cost d : ℚ) - ∑ i, S.amount i d := by
  obtain ⟨c, hc⟩ := hW
  let deficit (c : Fin m) := q * (E.cost c : ℚ) - ∑ i, S.amount i c
  have hstep : (fun best c => if c ∈ S.selected then
      match best with
      | none => some c
      | some d => if deficit d < deficit c then some c else best
      else best) = maxDeficitStep S.selected deficit := by
    funext b c
    cases b <;> rfl
  have hfold : mostUnderfunded E q S =
      (List.finRange m).foldl (maxDeficitStep S.selected deficit) none := by
    unfold mostUnderfunded
    change _ = _
    exact congrArg (fun step => (List.finRange m).foldl step none) hstep
  have hh := fold_maxDeficit S.selected deficit (List.finRange m) none (by simp)
  dsimp only at hh
  rw [← hfold] at hh
  obtain ⟨hmem, hmax⟩ := hh
  obtain ⟨d, hd, _⟩ := hmax c (Or.inr ⟨List.mem_finRange c, hc⟩)
  refine ⟨d, hmem d hd, hd, fun x hx => ?_⟩
  obtain ⟨e, he, h⟩ := hmax x (Or.inr ⟨List.mem_finRange x, hx⟩)
  have he' : e = d := Option.some.inj (he.symm.trans hd)
  exact he' ▸ h

/-- Individual unspent amounts bound total spending by the number of voters.
The shift margin then gives the maximum deficit required for a preparation pass. -/
theorem mostUnderfunded_margin {n m : ℕ} (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (hW : S.selected.Nonempty)
    (hunspent : ∀ i, 0 ≤ rationalUnspent S i)
    (hmargin : (n : ℚ) + (S.selected.card : ℚ) * δ ≤
      ∑ c ∈ S.selected, q * (E.cost c : ℚ)) :
    ∃ d ∈ S.selected, mostUnderfunded E q S = some d ∧
      δ ≤ q * (E.cost d : ℚ) - ∑ i, S.amount i d := by
  let deficit (c : Fin m) := q * (E.cost c : ℚ) - ∑ i, S.amount i c
  obtain ⟨d, hd, hfound, hmax⟩ := mostUnderfunded_spec E q S hW
  refine ⟨d, hd, hfound, ?_⟩
  have hp : (∑ c ∈ S.selected, ∑ i, S.amount i c) ≤ n := by
    calc
      _ = ∑ i, ∑ c ∈ S.selected, S.amount i c := sum_comm
      _ ≤ ∑ _i : Fin n, (1 : ℚ) := sum_le_sum fun i _ => sub_nonneg.mp (hunspent i)
      _ = _ := by simp
  have hle : (∑ c ∈ S.selected, deficit c) ≤ (S.selected.card : ℚ) * deficit d := by
    calc
      _ ≤ ∑ _c ∈ S.selected, deficit d := sum_le_sum fun c hc => hmax c hc
      _ = _ := by simp
  have hge : (S.selected.card : ℚ) * δ ≤ ∑ c ∈ S.selected, deficit c := by
    simp only [deficit, sum_sub_distrib]
    linarith only [hmargin, hp]
  have hcard : (0 : ℚ) < S.selected.card := by exact_mod_cast hW.card_pos
  exact (mul_le_mul_iff_right₀ hcard).mp (hge.trans hle)

/-- Each rectangle contributes between zero and one in absolute value. -/
theorem orderedUtility_range {E : Election n m} {φ : ℝ} {W : Finset (Fin m)}
    (hφ : E.IsPhantom φ) (p : Fin n → Fin m → ℝ) (hp : ∀ i c, 0 ≤ p i c) (i : Fin n) :
    -((m : ℝ) + 1) ≤ E.orderedUtility φ W p i ∧ E.orderedUtility φ W p i ≤ 0 := by
  let L := E.orderedList φ W i
  let weight (j : Fin L.length) := L[j] * clipRate W (E.utility i) (p i) ((L.take (j.val+1)).sum)
  have hweight (j : Fin L.length) : 0 ≤ weight j ∧ weight j ≤ 1 := by
    let v := L[j]
    let P := L.take (j.val + 1)
    have hpos : ∀ x ∈ P, 0 < x :=
      fun x hx => orderedList_pos hφ ((List.take_sublist ..).subset hx)
    have hm : v ∈ P := by
      have hl : j.val < P.length := by
        simp only [P, List.length_take, lt_min_iff]
        exact ⟨Nat.lt_succ_self _, j.isLt⟩
      have hv := List.getElem_mem (l := P) hl
      simpa only [P, v, List.getElem_take, Fin.getElem_fin] using hv
    have hv := hpos v hm
    have hsum : v ≤ P.sum := List.single_le_sum (fun x hx => (hpos x hx).le) v hm
    have ht := hv.trans_le hsum
    have hu (c : Fin m) (_ : c ∈ W) := E.utility_nonneg i c
    change 0 ≤ v * clipRate W (E.utility i) (p i) P.sum ∧ _ ≤ 1
    refine ⟨mul_nonneg hv.le (clipRate_pos hu ht).le, ?_⟩
    calc
      _ ≤ v * (1 / P.sum) :=
        mul_le_mul_of_nonneg_left (clipRate_bounds hu (fun c _ => hp i c) ht).2 hv.le
      _ ≤ P.sum * (1 / P.sum) :=
        mul_le_mul_of_nonneg_right hsum (one_div_nonneg.mpr ht.le)
      _ = 1 := by field_simp
  have hlen : L.length ≤ m + 1 := by
    unfold L Election.orderedList
    rw [(List.mergeSort_perm ..).length_eq, List.length_cons]
    apply Nat.succ_le_succ
    have h' := List.length_filter_le (p := fun x : ℝ => decide (0 < x))
      (((univ : Finset (Fin m)) \ W).toList.map (E.utility i))
    simpa only [List.length_map, length_toList, Fintype.card_fin] using
      h'.trans (by simpa using card_le_univ ((univ : Finset (Fin m)) \ W))
  have hsum₀ := sum_nonneg (fun j (_ : j ∈ (univ : Finset (Fin L.length))) => (hweight j).1)
  have hsum₁ : (∑ j, weight j) ≤ L.length := by
    calc
      _ ≤ ∑ _j : Fin L.length, (1 : ℝ) := sum_le_sum (fun j _ => (hweight j).2)
      _ = _ := by simp
  have hlen' : (L.length : ℝ) ≤ m + 1 := by exact_mod_cast hlen
  change -((m : ℝ) + 1) ≤ -(∑ j, weight j) ∧ -(∑ j, weight j) ≤ 0
  exact ⟨neg_le_neg (hsum₁.trans hlen'), neg_nonpos.mpr hsum₀⟩

/-- The uniform score interval used by the outer local-search bound. -/
theorem rationalScore_range {E : RationalElection n m} {q : ℚ} {S : RationalSearchState n m}
    (hq : 0 ≤ q) (hS : S.Eligible E q)
    (hcap : ∀ c ∈ S.selected, q * (E.cost c : ℚ) ≤ n) :
    -((n : ℝ) * (2 * m + 1)) ≤ S.score E q ∧ S.score E q ≤ 0 := by
  let u (i : Fin n) := E.toElection.orderedUtility (E.phantom : ℝ) S.selected
    (fun i c => (S.amount i c : ℝ)) i
  have hu (i : Fin n) : -((m : ℝ) + 1) ≤ u i ∧ u i ≤ 0 :=
    orderedUtility_range (rationalPhantom_isPhantom E) _ (fun i c => by exact_mod_cast hS.1 i c) i
  have huLo : -((n : ℝ) * ((m : ℝ) + 1)) ≤ ∑ i, u i := by
    calc
      _ = ∑ _i : Fin n, -((m : ℝ) + 1) := by simp; ring
      _ ≤ _ := sum_le_sum (fun i _ => (hu i).1)
  have huHi : (∑ i, u i) ≤ 0 :=
    sum_nonpos (fun i _ => (hu i).2)
  have hcLo : 0 ≤ S.capCost E q := sum_nonneg (fun c _ => mul_nonneg hq (by positivity))
  have hcHi : S.capCost E q ≤ (m : ℚ) * n := by
    calc
      _ ≤ ∑ _c ∈ S.selected, (n : ℚ) := sum_le_sum hcap
      _ = (S.selected.card : ℚ) * n := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show _ ≤ m by
        simpa using card_le_univ S.selected)) (by positivity)
  have hLo : 0 ≤ (S.capCost E q : ℝ) := by exact_mod_cast hcLo
  have hHi : (S.capCost E q : ℝ) ≤ (m : ℝ) * n := by exact_mod_cast hcHi
  change -((n : ℝ) * (2 * m + 1)) ≤ (∑ i, u i) - (S.capCost E q : ℝ) ∧
    (∑ i, u i) - (S.capCost E q : ℝ) ≤ 0
  constructor <;> linarith only [huLo, huHi, hLo, hHi]

/-- The solver's target for a voter is at least her current payment, and the
increase equals her unspent amount plus all available sources. -/
theorem rationalTargetRate_capacity (E : RationalElection n m)
    {S : RationalSearchState n m} {d : Fin m} (hd : d ∈ S.selected) (i : Fin n)
    (hdi : 0 < E.utility i d) (hp : ∀ c, 0 ≤ S.amount i c)
    (hrow : 0 ≤ rationalUnspent S i) :
    let h := rationalTargetRate E S d i
    S.amount i d ≤ E.utility i d * h ∧
      E.utility i d * h - S.amount i d = rationalUnspent S i +
        ∑ c ∈ S.selected.erase d, max 0 (S.amount i c - E.utility i c * h) := by
  let W := S.selected.erase d
  let u := E.utility i
  let p := S.amount i
  let h := rationalTargetRate E S d i
  change p d ≤ u d * h ∧ u d * h - p d = rationalUnspent S i +
    ∑ c ∈ W, max 0 (p c - u c * h)
  have hh : h = rationalClipScanRate W u p (u d) := by
    simp only [h, rationalTargetRate, if_pos hdi, W, u, p]
  have hclip : u d * h + (∑ c ∈ W, min (p c) (u c * h)) = 1 := by
    rw [hh, rationalClipScanRate_eq W u p hdi (E.utility_nonneg i) hp]
    exact (rationalClipRate_spec W u p hdi (E.utility_nonneg i) hp).2
  have hsplit : (∑ c ∈ W, p c) + p d = ∑ c ∈ S.selected, p c := sum_erase_add _ _ hd
  refine ⟨?_, ?_⟩
  · have hload : rationalClipMass W u p (u d) (p d / u d) ≤ 1 := by
      unfold rationalClipMass
      rw [show u d * (p d / u d) = p d by
        calc
          _ = (p d / u d) * u d := mul_comm _ _
          _ = _ := div_mul_cancel₀ _ hdi.ne']
      have hsum : (∑ c ∈ W, min (p c) (u c * (p d / u d))) ≤ ∑ c ∈ W, p c :=
        sum_le_sum fun c _ => min_le_left _ _
      change 0 ≤ 1 - (∑ c ∈ S.selected, p c) at hrow
      linarith only [hsplit, hsum, hrow]
    have hcert : rationalClipMass W u p (u d) h = 1 := hclip
    rw [← hcert] at hload
    have h' := (rationalClipMass_strictMono W u p hdi (E.utility_nonneg i)).le_iff_le.mp hload
    simpa only [mul_comm] using (div_le_iff₀ hdi).mp h'
  · have hsource (c : Fin m) : max 0 (p c - u c * h) = p c - min (p c) (u c * h) := by
      rcases le_or_gt (p c) (u c * h) with hc | hc
      · rw [max_eq_left (sub_nonpos.mpr hc), min_eq_left hc, sub_self]
      · rw [max_eq_right (sub_nonneg.mpr hc.le), min_eq_right hc.le]
    simp only [hsource, sum_sub_distrib, rationalUnspent]
    change _ = 1 - (∑ c ∈ S.selected, p c) + _
    linarith only [hclip, hsplit]

/-- The offers actually tested by the grid search are monotone and have
Lipschitz constant at most one for each voter. -/
theorem rationalMovingOffer_lipschitz {E : RationalElection n m}
    (S : RationalSearchState n m) (hp : ∀ i c, 0 ≤ S.amount i c)
    {d c : Fin m} (hd : c ≠ d) (hc : c ∉ S.selected) (i : Fin n)
    {time nextTime : ℚ} (htimes : time ≤ nextTime) (htime : nextTime ≤ 1) :
    0 ≤ rationalMovingOffer E d nextTime S i c - rationalMovingOffer E d time S i c ∧
      rationalMovingOffer E d nextTime S i c - rationalMovingOffer E d time S i c ≤ nextTime - time := by
  let s := E.utility i d
  let v := E.utility i c
  let a := E.reserveSize (insert d S.selected) i
  let t (θ : ℚ) := max 0 (a - θ * s) + s
  have ha : 0 < a := rationalReserve_pos E _ i
  have hs : 0 ≤ s := E.utility_nonneg i d
  have hv : 0 ≤ v := E.utility_nonneg i c
  have hva : v ≤ a := rationalUtility_le_reserveSize E _ i (by simpa only [mem_insert, not_or] using ⟨hd, hc⟩)
  have ht (θ : ℚ) (hθ : θ ≤ 1) : 0 < t θ := by
    have hle := mul_le_mul_of_nonneg_right hθ hs
    have hmax := le_max_right 0 (a - θ * s)
    dsimp [t]
    linarith only [ha, hle, hmax]
  have hcast (θ : ℚ) (hθ : θ ≤ 1) :
      (rationalMovingOffer E d θ S i c : ℝ) = (v : ℝ) *
        clipRate S.selected (fun x => (E.utility i x : ℝ)) (fun x => (S.amount i x : ℝ))
          (max 0 ((a : ℝ) - (θ : ℝ) * s) + s) := by
    change ((v * rationalClipScanRate S.selected (E.utility i) (S.amount i) (t θ) : ℚ) : ℝ) = _
    rw [Rat.cast_mul, rationalScanRate_cast _ _ _ (ht θ hθ) (E.utility_nonneg i) (hp i)]
    push_cast [t]
    rfl
  have hr := movingOffer_lipschitz_row S.selected (fun x => (E.utility i x : ℝ))
    (fun x => (S.amount i x : ℝ))
    (fun x _ => by exact_mod_cast E.utility_nonneg i x)
    (fun x _ => by exact_mod_cast hp i x)
    (a := (a : ℝ)) (s := (s : ℝ)) (v := (v : ℝ)) (θ := (time : ℝ)) (θ' := (nextTime : ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast hs) (by exact_mod_cast hv) (by exact_mod_cast hva)
    (by exact_mod_cast htimes) (by exact_mod_cast htime)
  dsimp only at hr
  have hi := hcast nextTime htime
  have ho := hcast time (htimes.trans htime)
  have hlower : 0 ≤ ((rationalMovingOffer E d nextTime S i c : ℚ) : ℝ) -
      (rationalMovingOffer E d time S i c : ℝ) := by
    rw [hi, ho, ← mul_sub]
    exact hr.1
  have hupper : (rationalMovingOffer E d nextTime S i c : ℝ) -
      (rationalMovingOffer E d time S i c : ℝ) ≤ (nextTime : ℝ) - (time : ℝ) := by
    rw [hi, ho, ← mul_sub]
    exact hr.2
  exact ⟨by exact_mod_cast hlower, by exact_mod_cast hupper⟩

/-- Summing the row bounds gives the precise error used by the uniform grid. -/
theorem rationalMovingOffers_lipschitz {E : RationalElection n m}
    (S : RationalSearchState n m) (hp : ∀ i c, 0 ≤ S.amount i c)
    {d c : Fin m} (hd : c ≠ d) (hc : c ∉ S.selected)
    {time nextTime : ℚ} (htimes : time ≤ nextTime) (htime : nextTime ≤ 1) :
    (∑ i, rationalMovingOffer E d time S i c) ≤ ∑ i, rationalMovingOffer E d nextTime S i c ∧
      (∑ i, rationalMovingOffer E d nextTime S i c) -
        (∑ i, rationalMovingOffer E d time S i c) ≤ (n : ℚ) * (nextTime - time) := by
  have h (i : Fin n) := rationalMovingOffer_lipschitz (E := E) S hp hd hc i htimes htime
  constructor
  · exact sum_le_sum (fun i _ => sub_nonneg.mp (h i).1)
  · rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _i : Fin n, (nextTime - time) := sum_le_sum (fun i _ => (h i).2)
      _ = _ := by simp; ring

/-- The score and cardinality potential that counts outer search iterations. -/
noncomputable def rationalSearchPotential (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) : ℝ :=
  S.score E q + ((δ : ℝ) / 8) * S.selected.card

/-- If the executable removal has its prescribed invariants and gain, the
actual outer recursion halts within its score-potential fuel. -/
theorem rationalSearchLoop_of_removal {E : RationalElection n m} {q δ : ℚ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (passFuel J : ℕ)
    (hdelete : ∀ S : RationalSearchState n m, S.Eligible E q →
      (∀ c ∈ S.selected, q * (E.cost c : ℚ) ≤ n) → (n : ℚ) < S.capCost E q →
      ∃ d ∈ S.selected, ∃ P : RationalSearchState n m,
        rationalPrepare E q δ passFuel S = some (d, P) ∧
        let T := rationalRemoveOnGrid E q d J P
        T.Eligible E q ∧ S.selected.erase d ⊆ T.selected ∧
          (∀ c ∈ T.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
          S.score E q + 3 * (δ : ℝ) / 8 ≤ T.score E q)
    (fuel : ℕ) (S : RationalSearchState n m) (hS : S.Eligible E q)
    (hcap : ∀ c ∈ S.selected, q * (E.cost c : ℚ) ≤ n)
    (hfuel : ((δ : ℝ) / 8) * m <
      rationalSearchPotential E q δ S + (fuel : ℝ) * ((δ : ℝ) / 8)) :
    ∃ T, rationalSearchLoop E q δ passFuel J fuel S = some T ∧
      T.FullyStable E q ∧ T.capCost E q ≤ n := by
  classical
  let step : ℝ := (δ : ℝ) / 8
  have hstep : 0 ≤ step := div_nonneg (by exact_mod_cast hδ.le) (by norm_num)
  induction fuel generalizing S with
  | zero =>
    have hcard : (S.selected.card : ℝ) ≤ m := by
      exact_mod_cast (show S.selected.card ≤ m by simpa using card_le_univ S.selected)
    have h := mul_le_mul_of_nonneg_left hcard hstep
    have hs := (rationalScore_range hq hS hcap).2
    change step * m < S.score E q + step * S.selected.card + ((0 : ℕ) : ℝ) * step at hfuel
    exfalso
    push_cast at hfuel
    linarith only [h, hs, hfuel]
  | succ fuel ih =>
    let eligible (c : Fin m) : Bool := decide (c ∉ S.selected ∧
      (∑ i, rationalOffer E S i c) = q * (E.cost c : ℚ))
    have hloop : rationalSearchLoop E q δ passFuel J (fuel + 1) S = (do
        match (List.finRange m).find? eligible with
        | some c => rationalSearchLoop E q δ passFuel J fuel (rationalAdd E S c)
        | none =>
          if S.capCost E q ≤ n then some S
          else
            let (d, P) ← rationalPrepare E q δ passFuel S
            rationalSearchLoop E q δ passFuel J fuel (rationalRemoveOnGrid E q d J P)) := by
      rfl
    have hnext (T : RationalSearchState n m)
        (hgain : rationalSearchPotential E q δ S + step ≤ rationalSearchPotential E q δ T) :
        step * (m : ℝ) < rationalSearchPotential E q δ T + (fuel : ℝ) * step := by
      change step * (m : ℝ) < rationalSearchPotential E q δ S +
        ((fuel + 1 : ℕ) : ℝ) * step at hfuel
      push_cast at hfuel
      linarith only [hfuel, hgain]
    rw [hloop]
    cases hfind : (List.finRange m).find? eligible with
    | some c =>
      have hx := List.find?_some hfind
      have ⟨hc, heq⟩ : c ∉ S.selected ∧
          (∑ i, rationalOffer E S i c) = q * (E.cost c : ℚ) := of_decide_eq_true hx
      obtain ⟨hT, hs⟩ := rationalAdd_progress hS hc heq
      let T := rationalAdd E S c
      have hsel : T.selected = insert c S.selected := rfl
      have hcCap : q * (E.cost c : ℚ) ≤ n := by
        rw [← heq]
        calc
          _ ≤ ∑ _i : Fin n, (1 : ℚ) := by
            apply sum_le_sum
            intro i _
            have hu := rationalUtility_le_reserveSize E S.selected i hc
            have hr := rationalReserve_pos E S.selected i
            have hspend : 0 ≤ ∑ x ∈ S.selected, S.amount i x :=
              sum_nonneg (fun x _ => hS.1 i x)
            have hmoney : rationalUnspent S i ≤ 1 :=
              sub_le_self _ hspend
            unfold rationalOffer
            apply (div_le_one hr).mpr
            calc
              _ ≤ E.reserveSize S.selected i * rationalUnspent S i :=
                mul_le_mul_of_nonneg_right hu (hS.2.1 i)
              _ ≤ _ := by
                simpa only [mul_one] using mul_le_mul_of_nonneg_left hmoney hr.le
          _ = _ := by simp
      have hTc (x : Fin m) (hx : x ∈ T.selected) : q * (E.cost x : ℚ) ≤ n := by
        rw [hsel, mem_insert] at hx
        rcases hx with rfl | hx
        · exact hcCap
        · exact hcap x hx
      have hgain : rationalSearchPotential E q δ S + step ≤ rationalSearchPotential E q δ T := by
        unfold rationalSearchPotential
        rw [hsel, card_insert_of_notMem hc]
        push_cast
        change S.score E q + step * (S.selected.card : ℝ) + step ≤
          T.score E q + step * ((S.selected.card : ℝ) + 1)
        linarith only [hs]
      exact ih T hT hTc (hnext T hgain)
    | none =>
      by_cases hfit : S.capCost E q ≤ n
      · have hstrict (c : Fin m) (hc : c ∉ S.selected) :
            (∑ i, rationalOffer E S i c) < q * (E.cost c : ℚ) := by
          apply lt_of_le_of_ne (hS.2.2.2.2.2 c hc)
          intro heq
          exact (List.find?_eq_none.mp hfind c (List.mem_finRange c))
            (show eligible c = true from decide_eq_true ⟨hc, heq⟩)
        exact ⟨S, by simp only [if_pos hfit], ⟨hS, hstrict⟩, hfit⟩
      · obtain ⟨d, hd, P, hP, hT, hsub, hadd, hs⟩ := hdelete S hS hcap (lt_of_not_ge hfit)
        let T := rationalRemoveOnGrid E q d J P
        have hTc (c : Fin m) (hc : c ∈ T.selected) : q * (E.cost c : ℚ) ≤ n := by
          by_cases hOld : c ∈ S.selected
          · exact hcap c hOld
          · exact hadd c (mem_sdiff.mpr ⟨hc, hOld⟩)
        have hcs : (S.selected.card : ℝ) ≤ (T.selected.card : ℝ) + 1 := by
          exact_mod_cast (show S.selected.card ≤ T.selected.card + 1 by
            rw [← card_erase_add_one hd]
            exact Nat.add_le_add_right (card_le_card hsub) _)
        have hgain : rationalSearchPotential E q δ S + step ≤ rationalSearchPotential E q δ T := by
          have hmul := mul_le_mul_of_nonneg_left hcs hstep
          change S.score E q + step * S.selected.card + step ≤ T.score E q + step * T.selected.card
          have h' : S.score E q + step * 3 ≤ T.score E q := by
            dsimp [step]
            linarith only [hs]
          linarith only [h', hmul, hstep]
        rw [if_neg hfit, hP]
        exact ih T hT hTc (hnext T hgain)

/-- The actual update keeps the selected set and all other voters' rows fixed. -/
theorem rationalVoterTransfer_frame (E : RationalElection n m) (q h : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (i : Fin n) :
    (rationalVoterTransfer E q d h S i).selected = S.selected ∧
      ∀ j, j ≠ i → (rationalVoterTransfer E q d h S i).amount j = S.amount j := by
  by_cases hi : 0 < E.utility i d
  · simp only [rationalVoterTransfer, if_pos hi, true_and]
    intro j hj
    rw [Function.update_of_ne hj]
  · simp [rationalVoterTransfer, hi]

/-- For a voter with positive utility for the target, the executable update
maintains row capacity, reduces only the permitted sources and increases
clipped spending at every test rate. -/
theorem rationalVoterTransfer_row (E : RationalElection n m) (q h : ℚ)
    (S : RationalSearchState n m) {d : Fin m} (hd : d ∈ S.selected) (i : Fin n)
    (hdi : 0 < E.utility i d) (hh : 0 ≤ h)
    (hp : ∀ c, 0 ≤ S.amount i c) (hrow : 0 ≤ rationalUnspent S i)
    (hroom : S.amount i d ≤ E.utility i d * h)
    (hcapacity : E.utility i d * h - S.amount i d ≤ rationalUnspent S i +
      ∑ c ∈ S.selected.erase d, max 0 (S.amount i c - E.utility i c * h)) :
    let T := rationalVoterTransfer E q d h S i
    (∀ c, 0 ≤ T.amount i c) ∧
      0 ≤ rationalUnspent T i ∧
      (∀ c ≠ d, T.amount i c ≤ S.amount i c) ∧
      (∀ c ∉ S.selected, T.amount i c = S.amount i c) ∧
      T.amount i d = S.amount i d +
        min (max 0 (q * (E.cost d : ℚ) - ∑ j, S.amount j d)) (E.utility i d * h - S.amount i d) ∧
      (∀ σ : ℚ, (∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * σ)) ≤
        ∑ c ∈ S.selected, min (T.amount i c) (E.utility i c * σ)) ∧
      (∑ c ∈ S.selected.erase d, (S.amount i c - T.amount i c)) ≤ T.amount i d - S.amount i d ∧
      (E.utility i d * h - S.amount i d = rationalUnspent S i +
          ∑ c ∈ S.selected.erase d, max 0 (S.amount i c - E.utility i c * h) →
        E.utility i d * h - S.amount i d ≤ q * (E.cost d : ℚ) - ∑ j, S.amount j d →
        rationalUnspent T i = 0 ∧ T.amount i d = E.utility i d * h ∧
          ∀ c ∈ S.selected.erase d, T.amount i c ≤ E.utility i c * h) := by
  let T := rationalVoterTransfer E q d h S i
  let W := S.selected
  let p := S.amount i
  let u := E.utility i
  let r := rationalUnspent S i
  let a := u d * h - p d
  let increase : ℚ := min (max 0 (q * (E.cost d : ℚ) - ∑ j, S.amount j d)) a
  let left := max 0 (increase - r)
  let source (c : Fin m) := if c ∈ W.erase d then max 0 (p c - u c * h) else 0
  let take (c : Fin m) := min (source c)
    (max 0 (left - ∑ e ∈ univ.filter (fun e : Fin m => e < c), source e))
  have hdW : d ∈ W := hd
  have ha : 0 ≤ a := sub_nonneg.mpr hroom
  have hr : 0 ≤ r := hrow
  have he : 0 ≤ increase := le_min (le_max_left _ _) ha
  have hea : increase ≤ a := min_le_right _ _
  have hsource (c : Fin m) : 0 ≤ source c := by
    by_cases hc : c ∈ W.erase d
    · simpa only [source, if_pos hc] using (le_max_left 0 (p c - u c * h))
    · simp only [source, if_neg hc, le_refl]
  have hsourceLe (c : Fin m) : source c ≤ p c := by
    by_cases hc : c ∈ W.erase d
    · dsimp [source]
      rw [if_pos hc]
      exact max_le (hp c) (sub_le_self _ (mul_nonneg (E.utility_nonneg i c) hh))
    · simpa only [source, if_neg hc] using hp c
  have htake (c : Fin m) : 0 ≤ take c ∧ take c ≤ source c :=
    ⟨le_min (hsource c) (le_max_left _ _), min_le_left _ _⟩
  have htake₀ (c : Fin m) (hc : c ∉ W.erase d) : take c = 0 := by
    dsimp [take, source]
    rw [if_neg hc]
    exact min_eq_left (le_max_left _ _)
  have hsumSource : (∑ c, source c) =
      ∑ c ∈ W.erase d, max 0 (p c - u c * h) := by
    rw [← sum_subset (subset_univ (W.erase d)) (fun c _ hc => show source c = 0 by simp only [source, if_neg hc])]
    exact sum_congr rfl (fun c hc => by simp only [source, if_pos hc])
  have hleft : left ≤ ∑ c, source c := by
    apply max_le (sum_nonneg (fun c _ => hsource c))
    rw [hsumSource]
    change increase - r ≤ _
    linarith only [hcapacity, hea]
  have hsumTake : (∑ c ∈ W.erase d, take c) = left := by
    rw [sum_subset (subset_univ (W.erase d)) (fun c _ hc => htake₀ c hc)]
    exact (sum_transferSources source hsource (left := left) (le_max_left _ _)).trans
      (min_eq_right hleft)
  have hT (c : Fin m) : T.amount i c = if c = d then p d + increase else p c - take c := by
    have ha' : 0 ≤ E.utility i d * h - S.amount i d := ha
    simp only [T, rationalVoterTransfer, if_pos hdi, Function.update_self, max_eq_right ha']
    rfl
  have hTd : T.amount i d = p d + increase := by rw [hT, if_pos rfl]
  have hTc (c : Fin m) (hc : c ≠ d) : T.amount i c = p c - take c := by
    rw [hT, if_neg hc]
  have hTsel : T.selected = S.selected := (rationalVoterTransfer_frame E q h S d i).1
  have hne (c : Fin m) (hc : c ∈ W.erase d) : c ≠ d := (mem_erase.mp hc).1
  have hnTake (c : Fin m) (hc : c ∈ W.erase d) : p c - T.amount i c = take c := by
    rw [hTc c (hne c hc)]
    ring
  have hrowDiff : rationalUnspent T i = r - increase + left := by
    unfold rationalUnspent
    rw [hTsel, ← sum_erase_add W _ hdW, hTd]
    have hsum : (∑ c ∈ W.erase d, T.amount i c) = (∑ c ∈ W.erase d, p c) - left := by
      rw [← hsumTake, ← sum_sub_distrib]
      exact sum_congr rfl (fun c hc => hTc c (hne c hc))
    rw [hsum]
    have hsplit := sum_erase_add W p hdW
    have hrdef : r = 1 - (∑ c ∈ W, p c) := rfl
    linarith only [hsplit, hrdef]
  have hspent : (∑ c ∈ W.erase d, (p c - T.amount i c)) ≤ T.amount i d - p d := by
    rw [sum_congr rfl hnTake, hsumTake, hTd, add_sub_cancel_left]
    exact max_le he (sub_le_self _ hr)
  refine ⟨?_, ?_, ?_, ?_, hTd, ?_, hspent, ?_⟩
  · intro c
    by_cases hc : c = d
    · subst c
      rw [hTd]
      exact add_nonneg (hp d) he
    · rw [hTc c hc]
      exact sub_nonneg.mpr ((htake c).2.trans (hsourceLe c))
  · rw [hrowDiff]
    have hbal : increase - r ≤ left := le_max_right _ _
    linarith only [hbal]
  · intro c hc
    rw [hTc c hc]
    exact sub_le_self _ (htake c).1
  · intro c hc
    have hcd : c ≠ d := fun heq => hc (heq ▸ hd)
    rw [hTc c hcd, htake₀ c (fun hc' => hc (mem_of_mem_erase hc')), sub_zero]
  · intro σ
    apply transfer_clippedSum_mono hdW hdi (fun c _ => E.utility_nonneg i c) (h := h)
    · rw [hTd]
      exact le_add_of_nonneg_right he
    · rw [hTd]
      dsimp [a] at hea
      linarith only [hea]
    · intro c hc
      rw [hTc c (hne c hc)]
      constructor
      · exact sub_le_self _ (htake c).1
      · intro hlt
        have hpos : 0 < take c := by linarith only [hlt]
        have hsrc := hpos.trans_le (htake c).2
        have hs : source c = p c - u c * h := by
          simp only [source, if_pos hc] at hsrc ⊢
          exact max_eq_right ((lt_max_iff.mp hsrc).resolve_left (lt_irrefl _)).le
        have ht := (htake c).2
        rw [hs] at ht
        linarith only [ht]
    · exact hspent
  · intro hcapacityEq hcap
    have hfull : increase = a := min_eq_right (hcap.trans (le_max_right _ _))
    have hsrcsum (c : Fin m) (hc : c ∈ W.erase d) : source c = max 0 (p c - u c * h) := by
      simp only [source, if_pos hc]
    have hrow' : a = r + ∑ c ∈ W.erase d, source c := by
      rw [sum_congr rfl hsrcsum]
      exact hcapacityEq
    have ha' : r ≤ a := by
      have hs := sum_nonneg (s := W.erase d) (fun c _ => hsource c)
      linarith only [hrow', hs]
    have hleft' : left = a - r := by dsimp [left]; rw [hfull, max_eq_right (sub_nonneg.mpr ha')]
    refine ⟨?_, ?_, ?_⟩
    · rw [hrowDiff, hfull, hleft']
      ring
    · rw [hTd, hfull]
      dsimp [a, p, u]
      ring
    · intro c hc
      have hz : ∑ e ∈ W.erase d, (source e - take e) = 0 := by
        rw [sum_sub_distrib, hsumTake, hleft']
        linarith only [hrow']
      have hzero : source c - take c = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun e _ => sub_nonneg.mpr (htake e).2)).mp hz c hc
      have heq : take c = source c := by linarith only [hzero]
      rw [hTc c (hne c hc), heq, hsrcsum c hc]
      have hmax := le_max_right 0 (p c - u c * h)
      linarith only [hmax]

/-- Below the recipient's final rate, the sources are unchanged at the test
rate even when the row withdraws money from them. -/
theorem transfer_clippedSum_gain {ι : Type*} [DecidableEq ι] {W : Finset ι}
    {d : ι} {u old new : ι → ℚ} {h σ : ℚ} (hd : d ∈ W)
    (hu : ∀ c ∈ W, 0 ≤ u c)
    (hsources : ∀ c ∈ W.erase d, new c ≤ old c ∧ (new c < old c → u c * h ≤ new c))
    (hs : σ ≤ h) (htarget : u d * σ ≤ new d) :
    u d * σ - old d ≤ (∑ c ∈ W, min (new c) (u c * σ)) -
      ∑ c ∈ W, min (old c) (u c * σ) := by
  have hSource (c : ι) (hc : c ∈ W.erase d) : min (new c) (u c * σ) = min (old c) (u c * σ) := by
    rcases (hsources c hc).1.lt_or_eq with hlt | heq
    · have h := (mul_le_mul_of_nonneg_left hs (hu c (mem_of_mem_erase hc))).trans
        ((hsources c hc).2 hlt)
      rw [min_eq_right h, min_eq_right (h.trans hlt.le)]
    · rw [heq]
  rw [← sum_erase_add W _ hd, ← sum_erase_add W (fun c => min (old c) (u c * σ)) hd,
    sum_congr rfl hSource, min_eq_right htarget]
  have h := min_le_left (old d) (u d * σ)
  linarith only [h]

/-- A positive finite transfer grid has a test at most the final payment and
within one grid unit of it. A payment below the first point has the small
case needed in the pass potential estimate. -/
theorem transfer_grid_point (M : ℕ) (hM : 0 < M) {new : ℚ} (hnew : 0 ≤ new) (hnew₁ : new ≤ 1) :
    new < 1 / (M : ℚ) ∨
      ∃ ell ∈ Icc 1 M, new - 1 / (M : ℚ) < (ell : ℚ) / M ∧ (ell : ℚ) / M ≤ new := by
  let ell : ℕ := ⌊((M : ℚ) * new)⌋₊
  have hMq : 0 < (M : ℚ) := by exact_mod_cast hM
  have h₁ : (ell : ℚ) ≤ (M : ℚ) * new := Nat.floor_le (mul_nonneg hMq.le hnew)
  have h₂ : (M : ℚ) * new < (ell : ℚ) + 1 := Nat.lt_floor_add_one _
  have hcon : new - 1 / M < (ell : ℚ) / M := by
    rw [lt_div_iff₀ hMq]
    have he : ((1 : ℚ) / M) * M = 1 := div_mul_cancel₀ _ hMq.ne'
    rw [sub_mul, he]
    linarith only [h₂]
  by_cases he : ell = 0
  · left
    rw [he, Nat.cast_zero, zero_div] at hcon
    exact sub_neg.mp hcon
  · right
    refine ⟨ell, mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr he, ?_⟩, hcon, ?_⟩
    · have h := h₁.trans ((mul_le_mul_of_nonneg_left hnew₁ hMq.le).trans_eq (mul_one _))
      exact_mod_cast h
    · rw [div_le_iff₀ hMq]
      simpa only [mul_comm] using h₁

/-- The target column of a single executable transfer reaches its cap or takes
the entire proposed increase for that voter. -/
private theorem transfer_target_total (E : RationalElection n m) (q h : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (i : Fin n)
    (htarget : S.amount i d ≤ E.utility i d * h)
    (hzero : E.utility i d = 0 → S.amount i d = 0)
    (hcap : (∑ j, S.amount j d) ≤ q * (E.cost d : ℚ)) :
    ∑ j, (rationalVoterTransfer E q d h S i).amount j d =
      min (q * (E.cost d : ℚ)) ((∑ j, S.amount j d) + (E.utility i d * h - S.amount i d)) := by
  let Q := q * (E.cost d : ℚ)
  let s : ℚ := ∑ j, S.amount j d
  let e := E.utility i d * h - S.amount i d
  let T := rationalVoterTransfer E q d h S i
  have he : 0 ≤ e := sub_nonneg.mpr htarget
  have hc : 0 ≤ Q - s := sub_nonneg.mpr hcap
  have hTd : T.amount i d = S.amount i d + min (Q - s) e := by
    by_cases hdi : 0 < E.utility i d
    · have e' : 0 ≤ E.utility i d * h - S.amount i d := he
      have cap' : 0 ≤ q * (E.cost d : ℚ) - ∑ j, S.amount j d := hc
      simp only [T, rationalVoterTransfer, if_pos hdi, Function.update_self, if_pos rfl,
        max_eq_right e', max_eq_right cap']
      rfl
    · have hu := le_antisymm (le_of_not_gt hdi) (E.utility_nonneg i d)
      have he0 : e = 0 := by simp [e, hu, hzero hu]
      rw [he0, min_eq_right hc, add_zero]
      simp only [T, rationalVoterTransfer, if_neg hdi]
  have hs (j : Fin n) (hj : j ∈ (univ : Finset (Fin n)).erase i) : T.amount j d = S.amount j d := by
    rw [(rationalVoterTransfer_frame E q h S d i).2 j (mem_erase.mp hj).1]
  have hm : min Q (s + e) = s + min (Q - s) e := by
    rcases le_or_gt (Q - s) e with hle | hlt
    · have h' : Q ≤ s + e := by linarith only [hle]
      rw [min_eq_left hle, min_eq_left h']
      ring
    · have h' : s + e ≤ Q := by linarith only [hlt]
      rw [min_eq_right hlt.le, min_eq_right h']
  change (∑ j, T.amount j d) = min Q (s + e)
  rw [hm, ← sum_erase_add univ _ (mem_univ i), sum_congr rfl hs, hTd, ← add_assoc]
  congr 1
  exact sum_erase_add univ (fun j => S.amount j d) (mem_univ i)

/-- Summing the actual ordered transfer pass gives exactly the lesser of the
column cap and the combined prescribed target amounts. -/
theorem rationalPreparationPass_target_total (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (d : Fin m)
    (hp : ∀ i c, 0 ≤ S.amount i c) (hrow : ∀ i, 0 ≤ rationalUnspent S i)
    (hd : d ∈ S.selected) (hz : ∀ i, E.utility i d = 0 → S.amount i d = 0)
    (hcap : (∑ j, S.amount j d) ≤ q * (E.cost d : ℚ)) :
    let T := (rationalPreparationPass E q δ d S).1
    ∑ j, T.amount j d = min (q * (E.cost d : ℚ))
      (∑ j, E.utility j d * rationalTargetRate E S d j) := by
  let Q := q * (E.cost d : ℚ)
  let rate := rationalTargetRate E S d
  let target (i : Fin n) := E.utility i d * rate i
  let v (i : Fin n) := target i - S.amount i d
  have hv (i : Fin n) : 0 ≤ v i := by
    apply sub_nonneg.mpr
    by_cases hdi : 0 < E.utility i d
    · exact (rationalTargetRate_capacity E hd i hdi (hp i) (hrow i)).1
    · have hu := le_antisymm (le_of_not_gt hdi) (E.utility_nonneg i d)
      simp only [target, hu, zero_mul, hz i hu, le_refl]
  let move (T : RationalSearchState n m) (i : Fin n) := rationalVoterTransfer E q d (rate i) T i
  have hfold (is : List (Fin n)) (hnd : is.Nodup) (T : RationalSearchState n m)
      (hframe : ∀ i ∈ is, T.amount i d = S.amount i d) (hC : (∑ i, T.amount i d) ≤ Q) :
      ∑ i, (is.foldl move T).amount i d = min Q ((∑ i, T.amount i d) + (is.map v).sum) := by
    induction is generalizing T with
    | nil => simpa only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero, min_eq_right hC]
    | cons i is ih =>
      let T' := move T i
      have hi := hframe i List.mem_cons_self
      have hti : T.amount i d ≤ target i := by rw [hi]; exact sub_nonneg.mp (hv i)
      have hzi : E.utility i d = 0 → T.amount i d = 0 := fun h => hi.trans (hz i h)
      have hm : (∑ j, T'.amount j d) = min Q ((∑ j, T.amount j d) + v i) := by
        have hh := transfer_target_total E q (rate i) T d i hti hzi hC
        rw [hi] at hh
        exact hh
      have hnd' := List.nodup_cons.mp hnd
      have hframe' (j : Fin n) (hj : j ∈ is) : T'.amount j d = S.amount j d := by
        have hji : j ≠ i := fun h => hnd'.1 (h ▸ hj)
        rw [(rationalVoterTransfer_frame E q (rate i) T d i).2 j hji]
        exact hframe j (List.mem_cons_of_mem _ hj)
      change ∑ j, (is.foldl move T').amount j d =
        min Q ((∑ j, T.amount j d) + (v i + (is.map v).sum))
      rw [ih hnd'.2 T' hframe' (hm.trans_le (min_le_left _ _)), hm, ← add_assoc]
      let A := (∑ j, T.amount j d) + v i
      let B := (is.map v).sum
      change min Q (min Q A + B) = min Q (A + B)
      have hB : 0 ≤ B := List.sum_nonneg (fun x hx => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact hv j)
      by_cases hA : A ≤ Q
      · rw [min_eq_right hA]
      · rw [min_eq_left (le_of_not_ge hA)]
        have h1 : Q ≤ Q + B := le_add_of_nonneg_right hB
        have h2 : Q ≤ A + B := (le_of_not_ge hA).trans (le_add_of_nonneg_right hB)
        rw [min_eq_left h1, min_eq_left h2]
  change ∑ j, ((List.finRange n).foldl move S).amount j d = min Q (∑ j, target j)
  rw [hfold _ (List.nodup_finRange n) S (fun _ _ => rfl) hcap]
  have hlist : (List.finRange n).toFinset = (univ : Finset (Fin n)) := by ext i; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n), hlist]
  congr 1
  simp only [v, sum_sub_distrib]
  ring

/-- Clipping the final prepared amounts gives an eligible state of no lower
score whenever preparation increased the spending at each test rate. -/
theorem rationalClip_of_larger_load {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m} (hS : S.Eligible E q)
    (amount : Fin n → Fin m → ℚ) (ha : ∀ i c, 0 ≤ amount i c)
    (hcap : ∀ c ∈ S.selected, (∑ i, amount i c) ≤ q * (E.cost c : ℚ))
    (hload : ∀ i (σ : ℚ), (∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * σ)) ≤
      ∑ c ∈ S.selected, min (amount i c) (E.utility i c * σ)) :
    let T := rationalClip E ⟨S.selected, amount⟩
    T.Eligible E q ∧ S.score E q ≤ T.score E q := by
  let R := E.toElection
  let φ : ℝ := E.phantom
  let W := S.selected
  let t := R.phantomReserve φ W
  let T := rationalClip E ⟨W, amount⟩
  let a (i : Fin n) (c : Fin m) : ℝ := amount i c
  let p (i : Fin n) (c : Fin m) : ℝ := S.amount i c
  have hφ : R.IsPhantom φ := rationalPhantom_isPhantom E
  have ht (i : Fin n) : 0 < t i := hφ.1.trans_le (le_max_right _ _)
  have haℝ (i : Fin n) (c : Fin m) : 0 ≤ a i c := by
    dsimp [a]
    exact_mod_cast ha i c
  have hcapℝ (c : Fin m) (hc : c ∈ W) : (∑ i, a i c) ≤ (q : ℝ) * R.cost c := by
    change (∑ i, (amount i c : ℝ)) ≤ (q : ℝ) * (E.cost c : ℝ)
    exact_mod_cast hcap c hc
  let Q : PaymentSystem R (q : ℝ) W t := clipSystem a ht (fun i c _ => haℝ i c) hcapℝ
  have hpay (i : Fin n) (c : Fin m) : Q.payment i c = (T.amount i c : ℝ) := by
    change clipPayment W (R.utility i) (a i) (t i) c = _
    have ht' := rationalReserve_pos E W i
    have hr := rationalScanRate_cast W (E.utility i) (amount i) ht' (E.utility_nonneg i) (ha i)
    rw [rationalReserve_eq E W i] at hr
    by_cases hc : c ∈ W
    · change clipPayment W (R.utility i) (a i) (t i) c =
        ((if c ∈ W then min (amount i c) (E.utility i c *
          rationalClipScanRate W (E.utility i) (amount i) (E.reserveSize W i)) else 0 : ℚ) : ℝ)
      rw [clipPayment, if_pos hc, if_pos hc]
      push_cast
      rw [hr]
      rfl
    · simp [clipPayment, hc, T, rationalClip]
  have hreal (i : Fin n) (σ : ℝ) :
      (∑ c ∈ W, min (p i c) (R.utility i c * σ)) ≤
        ∑ c ∈ W, min (a i c) (R.utility i c * σ) := by
    refine Rat.denseRange_cast.induction_on σ ?_ ?_
    · apply isClosed_le
      · exact continuous_finsetSum _ (fun c _ =>
          continuous_const.min (continuous_const.mul continuous_id))
      · exact continuous_finsetSum _ (fun c _ =>
          continuous_const.min (continuous_const.mul continuous_id))
    · intro r
      change (∑ c ∈ W, min (S.amount i c : ℝ) ((E.utility i c : ℝ) * (r : ℝ))) ≤
        ∑ c ∈ W, min (amount i c : ℝ) ((E.utility i c : ℝ) * (r : ℝ))
      exact_mod_cast hload i r
  have hrate (i : Fin n) {z : ℝ} (hz : 0 < z) :
      clipRate W (R.utility i) (a i) z ≤ clipRate W (R.utility i) (p i) z := by
    have hu (c : Fin m) (_ : c ∈ W) := R.utility_nonneg i c
    apply clipRate_le_of_one_le_load hu hz
    rw [← clipRate_spec (p := p i) hu hz]
    unfold clipLoad
    exact add_le_add le_rfl (hreal i _)
  let P := S.toPaymentSystem hS
  have hweak : Q.WeaklyStable (fun _ => 1) := by
    intro c hc
    have hQrate (i : Fin n) : Q.rate i = clipRate W (R.utility i) (a i) (t i) := by
      change t i * clipRate W (R.utility i) (a i) (t i) / t i = _
      exact mul_div_cancel_left₀ _ (ht i).ne'
    have hPrate (i : Fin n) : P.rate i = clipRate W (R.utility i) (p i) (t i) :=
      (clipRate_paymentSystem P i).symm
    have hcur : (∑ i, P.offer (fun _ => 1) i c) ≤ (q : ℝ) * R.cost c := by
      simp_rw [paymentSystem_offer_cast P (fun i c => rfl)]
      change (∑ i, (rationalOffer E S i c : ℝ)) ≤ (q : ℝ) * (E.cost c : ℝ)
      exact_mod_cast hS.2.2.2.2.2 c hc
    apply le_trans _ hcur
    apply sum_le_sum
    intro i _
    simp only [PaymentSystem.offer, one_mul, hQrate, hPrate]
    exact mul_le_mul_of_nonneg_right (hrate i (ht i)) (R.utility_nonneg i c)
  refine ⟨eligible_of_paymentSystem (S := T) Q hpay hweak, ?_⟩
  change (∑ i, R.orderedUtility φ W p i) - (S.capCost E q : ℝ) ≤
    (∑ i, R.orderedUtility φ W (fun i c => (T.amount i c : ℝ)) i) - (S.capCost E q : ℝ)
  apply sub_le_sub_right
  apply sum_le_sum
  intro i _
  simp_rw [← hpay]
  let L := R.orderedList φ W i
  unfold Election.orderedUtility rectangleScore
  apply neg_le_neg
  apply sum_le_sum
  intro j _
  let rightEnd := L.take (j.val + 1)
  have hv : 0 < L[j] := orderedList_pos hφ (List.getElem_mem j.isLt)
  have hhead : L.headD 0 = t i := orderedList_head hφ i
  have hmem : L.headD 0 ∈ rightEnd := by
    cases hL : L with
    | nil =>
      have hj : j.val < L.length := j.isLt
      rw [hL, List.length_nil] at hj
      omega
    | cons b bs => simp [rightEnd, hL, List.take_succ_cons]
  have hsum : t i ≤ rightEnd.sum := by
    rw [← hhead]
    exact List.single_le_sum (fun v hv =>
      (orderedList_pos hφ ((List.take_sublist ..).subset hv)).le) _ hmem
  change L[j] * clipRate W (R.utility i) (Q.payment i) rightEnd.sum ≤
    L[j] * clipRate W (R.utility i) (p i) rightEnd.sum
  have hclip : Q.payment i = clipPayment W (R.utility i) (a i) (t i) := rfl
  rw [hclip, clipRate_clipPayment (fun c _ => R.utility_nonneg i c) (ht i) hsum]
  exact mul_le_mul_of_nonneg_left (hrate i ((ht i).trans_le hsum)) hv.le

/-- Before final clipping, transfers maintain only money, support and column caps. -/
structure RationalSearchState.PreparedAmounts (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) : Prop where
  nonneg : ∀ i c, 0 ≤ S.amount i c
  unspent : ∀ i, 0 ≤ rationalUnspent S i
  support : ∀ i c, (c ∉ S.selected ∨ E.utility i c = 0) → S.amount i c = 0
  cap : ∀ c ∈ S.selected, (∑ i, S.amount i c) ≤ q * (E.cost c : ℚ)

theorem RationalSearchState.Eligible.preparedAmounts {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m} (hS : S.Eligible E q) : S.PreparedAmounts E q :=
  ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.1⟩

/-- An actual transfer at the row's target preserves the amount invariants. -/
theorem rationalVoterTransfer_preserves {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m} (hS : S.PreparedAmounts E q) {d : Fin m}
    (hd : d ∈ S.selected) (i : Fin n) :
    let h := rationalTargetRate E S d i
    let T := rationalVoterTransfer E q d h S i
    T.PreparedAmounts E q ∧
      (∀ j (σ : ℚ),
        (∑ c ∈ S.selected, min (S.amount j c) (E.utility j c * σ)) ≤
          ∑ c ∈ S.selected, min (T.amount j c) (E.utility j c * σ)) ∧
      T.amount i d ≤ E.utility i d * h ∧
      ((E.utility i d * h - S.amount i d ≤ q * (E.cost d : ℚ) - ∑ j, S.amount j d) →
        0 < E.utility i d → rationalUnspent T i = 0 ∧ T.amount i d = E.utility i d * h ∧
          ∀ c ∈ S.selected.erase d, T.amount i c ≤ E.utility i c * h) := by
  let h := rationalTargetRate E S d i
  let T := rationalVoterTransfer E q d h S i
  have ⟨hsel, hframe⟩ := rationalVoterTransfer_frame E q h S d i
  have hzero : E.utility i d = 0 → S.amount i d = 0 :=
    fun hh => hS.support i d (Or.inr hh)
  by_cases hdi : 0 < E.utility i d
  · obtain ⟨hroom, hcapacity⟩ := rationalTargetRate_capacity E hd i hdi (hS.nonneg i) (hS.unspent i)
    have hh : 0 ≤ h := by
      have hn : 0 ≤ E.utility i d * h := (hS.nonneg i d).trans hroom
      exact nonneg_of_mul_nonneg_right hn hdi
    have hcap := hS.cap d hd
    have ⟨hn, hr, hsrc, hout, htarget, hload, _, hfull⟩ :=
      rationalVoterTransfer_row E q h S hd i hdi hh (hS.nonneg i) (hS.unspent i) hroom hcapacity.le
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun havoc _ => hfull hcapacity havoc⟩
    · intro j c
      by_cases hj : j = i
      · subst j
        exact hn c
      · rw [hframe j hj]
        exact hS.nonneg j c
    · intro j
      by_cases hj : j = i
      · subst j
        exact hr
      · unfold rationalUnspent
        rw [hsel, hframe j hj]
        exact hS.unspent j
    · intro j c hc
      rw [hsel] at hc
      by_cases hj : j = i
      · subst j
        rcases hc with hc | huc
        · exact (hout c hc).trans (hS.support i c (Or.inl hc))
        · have hcd : c ≠ d := fun he => (ne_of_gt hdi) (he ▸ huc)
          exact le_antisymm ((hsrc c hcd).trans_eq (hS.support i c (Or.inr huc))) (hn c)
      · rw [hframe j hj]
        exact hS.support j c hc
    · intro c hc
      rw [hsel] at hc
      by_cases hcd : c = d
      · subst c
        rw [transfer_target_total E q h S d i hroom hzero hcap]
        exact min_le_left _ _
      · apply le_trans _ (hS.cap c hc)
        apply sum_le_sum
        intro j _
        by_cases hj : j = i
        · subst j
          exact hsrc c hcd
        · rw [hframe j hj]
    · intro j σ
      by_cases hj : j = i
      · subst j
        exact hload σ
      · rw [hframe j hj]
    · rw [htarget]
      have hmin := min_le_right (max 0 (q * (E.cost d : ℚ) - ∑ j, S.amount j d))
        (E.utility i d * h - S.amount i d)
      linarith only [hmin]
  · have hSame : T = S := by simp only [T, rationalVoterTransfer, if_neg hdi]
    change T.PreparedAmounts E q ∧
      (∀ j (σ : ℚ),
        (∑ c ∈ S.selected, min (S.amount j c) (E.utility j c * σ)) ≤
          ∑ c ∈ S.selected, min (T.amount j c) (E.utility j c * σ)) ∧
      T.amount i d ≤ E.utility i d * h ∧ _
    rw [hSame]
    have hu := le_antisymm (le_of_not_gt hdi) (E.utility_nonneg i d)
    refine ⟨hS, fun j σ => le_rfl, ?_, fun _ hy => (hdi hy).elim⟩
    rw [hu, zero_mul, hzero hu]

/-- An executable preparation pass retains its committee and improves the
clipped load at every voter and every test rate. -/
theorem rationalPreparationPass_preserves {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (hS : S.PreparedAmounts E q) {d : Fin m}
    (hd : d ∈ S.selected) :
    let T := (rationalPreparationPass E q δ d S).1
    T.selected = S.selected ∧ T.PreparedAmounts E q ∧
      ∀ i (σ : ℚ),
        (∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * σ)) ≤
          ∑ c ∈ S.selected, min (T.amount i c) (E.utility i c * σ) := by
  let rate := rationalTargetRate E S d
  let move (T : RationalSearchState n m) (i : Fin n) := rationalVoterTransfer E q d (rate i) T i
  have hfold (xs : List (Fin n)) (hnodup : xs.Nodup) (T : RationalSearchState n m)
      (hsel : T.selected = S.selected) (hT : T.PreparedAmounts E q)
      (hframe : ∀ i ∈ xs, T.amount i = S.amount i) :
      let Z := xs.foldl move T
      Z.selected = S.selected ∧ Z.PreparedAmounts E q ∧
        ∀ i (σ : ℚ),
          (∑ c ∈ S.selected, min (T.amount i c) (E.utility i c * σ)) ≤
            ∑ c ∈ S.selected, min (Z.amount i c) (E.utility i c * σ) := by
    induction xs generalizing T with
    | nil => exact ⟨hsel, hT, fun _ _ => le_rfl⟩
    | cons j xs ih =>
      let T' := move T j
      have hx := hframe j List.mem_cons_self
      have hRate : rationalTargetRate E T d j = rate j := by
        unfold rationalTargetRate
        rw [hsel, hx]
        rfl
      have hdT : d ∈ T.selected := hsel.symm ▸ hd
      have hh := rationalVoterTransfer_preserves hT hdT j
      dsimp only at hh
      rw [hRate] at hh
      have ⟨hT', hmono, _⟩ := hh
      rw [hsel] at hmono
      have ⟨hsel', hframe'⟩ := rationalVoterTransfer_frame E q (rate j) T d j
      have hnd := List.nodup_cons.mp hnodup
      have hnext (i : Fin n) (hi : i ∈ xs) : T'.amount i = S.amount i := by
        have hne : i ≠ j := fun he => hnd.1 (he ▸ hi)
        exact (hframe' i hne).trans (hframe i (List.mem_cons_of_mem _ hi))
      obtain ⟨hZ, hgood, hload⟩ := ih hnd.2 T' (hsel'.trans hsel) hT' hnext
      exact ⟨hZ, hgood, fun i σ => (hmono i σ).trans (hload i σ)⟩
  exact hfold (List.finRange n) (List.nodup_finRange n) S rfl hS (fun _ _ => rfl)

/-- Each voter has at most one unit available to offer for a candidate that is
outside the current moving committee. -/
theorem rationalMovingOffer_bounds (E : RationalElection n m)
    (S : RationalSearchState n m) (hp : ∀ i c, 0 ≤ S.amount i c)
    (d : Fin m) (i : Fin n) (c : Fin m) {θ : ℚ} (hθ : θ ≤ 1) :
    0 ≤ rationalMovingOffer E d θ S i c ∧
      (c ∉ S.selected → rationalMovingOffer E d θ S i c ≤ 1) := by
  let a := E.reserveSize (insert d S.selected) i
  let s := E.utility i d
  let t := max 0 (a - θ * s) + s
  let r := rationalClipScanRate S.selected (E.utility i) (S.amount i) t
  have hθs := mul_le_mul_of_nonneg_right hθ (E.utility_nonneg i d)
  have hmax := le_max_right 0 (a - θ * s)
  have hat : a ≤ t := by dsimp [t]; linarith only [hθs, hmax]
  have hst : s ≤ t := le_add_of_nonneg_left (le_max_left _ _)
  have ht := (rationalReserve_pos E (insert d S.selected) i).trans_le hat
  have hspec : 0 ≤ r ∧ t * r +
      (∑ e ∈ S.selected, min (S.amount i e) (E.utility i e * r)) = 1 := by
    dsimp [r]
    rw [rationalClipScanRate_eq _ _ _ ht (E.utility_nonneg i) (hp i)]
    exact rationalClipRate_spec _ _ _ ht (E.utility_nonneg i) (hp i)
  change 0 ≤ E.utility i c * r ∧ (c ∉ S.selected → E.utility i c * r ≤ 1)
  refine ⟨mul_nonneg (E.utility_nonneg i c) hspec.1, fun hc => ?_⟩
  have hu : E.utility i c ≤ t := by
    by_cases hcd : c = d
    · subst c
      exact hst
    · have hci : c ∉ insert d S.selected := by simpa only [mem_insert, not_or] using ⟨hcd, hc⟩
      exact (rationalUtility_le_reserveSize E (insert d S.selected) i hci).trans hat
  have hsum : 0 ≤ ∑ e ∈ S.selected, min (S.amount i e) (E.utility i e * r) :=
    sum_nonneg (fun e _ => le_min (hp i e) (mul_nonneg (E.utility_nonneg i e) hspec.1))
  have hle := mul_le_mul_of_nonneg_right hu hspec.1
  linarith only [hsum, hle, hspec.2]

/-- The terminal utility of a moving deletion state before its final clipping. -/
noncomputable def rationalMovingTerminalUtility (E : RationalElection n m) (d : Fin m)
    (S : RationalSearchState n m) (i : Fin n) : ℝ :=
  let R := E.toElection
  let z := R.utility i d
  movingUtility (R.orderedList (E.phantom : ℝ) (insert d S.selected) i)
    (movingRate S.selected (R.utility i) (fun c => (S.amount i c : ℝ)) z) z

private theorem movingMax_eq (a z : ℝ) : max a z - z = max 0 (a - z) := by
  rcases le_total a z with ha | ha
  · rw [max_eq_right ha, sub_self, max_eq_left (sub_nonpos.mpr ha)]
  · rw [max_eq_left ha, max_eq_right (sub_nonneg.mpr ha)]

/-- Identify the actual executable grid offer with the ordered moving rate. -/
theorem rationalMovingOffer_cast (E : RationalElection n m)
    (S : RationalSearchState n m) (hp : ∀ i c, 0 ≤ S.amount i c)
    (d : Fin m) (i : Fin n) (c : Fin m) {θ : ℚ} (hθ : θ ≤ 1) :
    let R := E.toElection
    let s := R.utility i d
    let z := (θ : ℝ) * s
    let out := R.orderedList (E.phantom : ℝ) (insert d S.selected) i
    (rationalMovingOffer E d θ S i c : ℝ) =
      R.utility i c * movingRate S.selected (R.utility i) (fun x => (S.amount i x : ℝ))
        s (max (out.headD 0) z - z) := by
  let R := E.toElection
  let s := E.utility i d
  let a := E.reserveSize (insert d S.selected) i
  let t := max 0 (a - θ * s) + s
  have ha : 0 < a := rationalReserve_pos E _ i
  have hs : 0 ≤ s := E.utility_nonneg i d
  have hθs := mul_le_mul_of_nonneg_right hθ hs
  have hmax := le_max_right 0 (a - θ * s)
  have ht : 0 < t := by
    dsimp [t]
    linarith only [ha, hθs, hmax]
  change ((E.utility i c * rationalClipScanRate S.selected (E.utility i) (S.amount i) t : ℚ) : ℝ) = _
  rw [Rat.cast_mul, rationalScanRate_cast _ _ _ ht (E.utility_nonneg i) (hp i)]
  rw [movingRate, movingMax_eq, orderedList_head (rationalPhantom_isPhantom E) i]
  rw [← rationalReserve_eq E (insert d S.selected) i]
  push_cast [t]
  rfl

/-- For a voter valuing the added candidate, the executable insertion yields
the persisting terminal gain and does not raise other offers at its insertion time. -/
theorem rationalMovingInsert_voter_pos (E : RationalElection n m)
    (S : RationalSearchState n m) (hp : ∀ i c, 0 ≤ S.amount i c)
    {d c : Fin m} (hd : c ≠ d) (hc : c ∉ S.selected)
    (i : Fin n) (hci : 0 < E.utility i c) {θ : ℚ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let T : RationalSearchState n m := ⟨insert c S.selected, fun j e =>
      if e = c then rationalMovingOffer E d θ S j c else S.amount j e⟩
    (rationalMovingOffer E d θ S i c : ℝ) ≤
      rationalMovingTerminalUtility E d T i - rationalMovingTerminalUtility E d S i ∧
    ∀ e, rationalMovingOffer E d θ T i e ≤ rationalMovingOffer E d θ S i e := by
  classical
  let R := E.toElection
  let φ : ℝ := E.phantom
  let X := S.selected
  let s := R.utility i d
  let z := (θ : ℝ) * s
  let u := R.utility i
  let a (j : Fin m) : ℝ := S.amount i j
  let out := R.orderedList φ (insert d X) i
  let rest := R.orderedList φ (insert d (insert c X)) i
  let T : RationalSearchState n m := ⟨insert c S.selected, fun j e =>
    if e = c then rationalMovingOffer E d θ S j c else S.amount j e⟩
  have hs : 0 ≤ s := R.utility_nonneg i d
  have hz₀ : 0 ≤ z := mul_nonneg (by exact_mod_cast hθ₀) hs
  have hz₁ : z ≤ s := mul_le_of_le_one_left hs (by exact_mod_cast hθ₁)
  have hcI : c ∉ insert d X := by
    simp only [mem_insert, not_or]
    exact ⟨hd, hc⟩
  have hpositive : ∀ v ∈ out, 0 < v :=
    fun _ hv => orderedList_pos (rationalPhantom_isPhantom E) hv
  have hsorted : out.Pairwise (· ≥ ·) := orderedList_pairwise i
  have hrsorted : rest.Pairwise (· ≥ ·) := orderedList_pairwise i
  have hrest : rest ≠ [] := orderedList_ne_nil i
  have hv : 0 < u c := by
    change (0 : ℝ) < (E.utility i c : ℝ)
    exact_mod_cast hci
  have hperm : out.Perm (u c :: rest) := by
    obtain ⟨before, after, hold, hnew⟩ :=
      orderedList_split_insert (E := R) (φ := φ) i hcI hv
    have hcomm : insert c (insert d X) = insert d (insert c X) := insert_comm _ _ _
    change R.orderedList φ (insert c (insert d X)) i = _ at hnew
    rw [hcomm] at hnew
    change out = _ at hold
    change rest = _ at hnew
    rw [hold, hnew]
    exact List.perm_middle
  have hsort_eq : rest.mergeSort (· ≥ ·) = rest :=
    (List.mergeSort_perm ..).eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
      (List.pairwise_mergeSort' (· ≥ ·) _) hrsorted
  have ha (e : Fin m) (_ : e ∈ insert c X) : 0 ≤ u e := R.utility_nonneg i e
  let ψ := movingRate X u a s
  let offer := u c * ψ (max (out.headD 0) z - z)
  have hOffer : (rationalMovingOffer E d θ S i c : ℝ) = offer :=
    rationalMovingOffer_cast E S hp d i c hθ₁
  have hoffNonneg (j : Fin n) : 0 ≤ rationalMovingOffer E d θ S j c :=
    (rationalMovingOffer_bounds E S hp d j c hθ₁).1
  have hpT (j : Fin n) (e : Fin m) : 0 ≤ T.amount j e := by
    by_cases he : e = c
    · simpa only [T, if_pos he] using hoffNonneg j
    · simpa only [T, if_neg he] using hp j e
  have hnew (e : Fin m) : (T.amount i e : ℝ) = if e = c then offer else a e := by
    by_cases he : e = c
    · simp only [T, if_pos he, hOffer]
    · simp only [T, a, if_neg he]
  let ψ' := movingRate (insert c X) u (fun e => if e = c then offer else a e) s
  have hg := movingAddition (X := X) (a := a) (u := u) hc ha hz₀ hz₁
    hpositive hsorted hrest hperm hv
  dsimp only at hg
  rw [hsort_eq] at hg
  have hterminalOld : rationalMovingTerminalUtility E d S i = movingUtility out ψ s := rfl
  have hterminalNew : rationalMovingTerminalUtility E d T i = movingUtility rest ψ' s := by
    unfold rationalMovingTerminalUtility
    dsimp only [T]
    have heq : (fun e => (T.amount i e : ℝ)) = (fun e => if e = c then offer else a e) := funext hnew
    change movingUtility rest
        (movingRate (insert c X) u (fun e => (T.amount i e : ℝ)) s) s = _
    rw [heq]
  change (rationalMovingOffer E d θ S i c : ℝ) ≤
    rationalMovingTerminalUtility E d T i - rationalMovingTerminalUtility E d S i ∧ _
  refine ⟨?_, ?_⟩
  · rw [hOffer, hterminalNew, hterminalOld]
    exact hg.2.1.trans hg.1
  · intro e
    have h₁ := rationalMovingOffer_cast E T hpT d i e hθ₁
    have h₂ := rationalMovingOffer_cast E S hp d i e hθ₁
    change (rationalMovingOffer E d θ T i e : ℝ) =
      u e * movingRate (insert c X) u (fun x => (T.amount i x : ℝ)) s
        (max (rest.headD 0) z - z) at h₁
    change (rationalMovingOffer E d θ S i e : ℝ) =
      u e * ψ (max (out.headD 0) z - z) at h₂
    have heq : (fun e => (T.amount i e : ℝ)) = (fun e => if e = c then offer else a e) := funext hnew
    rw [heq] at h₁
    have hle : (rationalMovingOffer E d θ T i e : ℝ) ≤ (rationalMovingOffer E d θ S i e : ℝ) := by
      rw [h₁, h₂]
      exact mul_le_mul_of_nonneg_left hg.2.2 (R.utility_nonneg i e)
    exact_mod_cast hle

/-- Adding an outside candidate removes exactly its utility from the reserve
maximum. -/
theorem rationalReserve_insert_max (E : RationalElection n m) (W : Finset (Fin m)) (i : Fin n)
    {c : Fin m} (hc : c ∉ W) :
    E.reserveSize W i = max (E.reserveSize (insert c W) i) (E.utility i c) := by
  let a := E.reserveSize (insert c W) i
  let b := E.reserveSize W i
  have hW := foldLargest_spec (List.finRange m) (E.utility i) (fun d => d ∉ W) E.phantom
  have hI := foldLargest_spec (List.finRange m) (E.utility i) (fun d => d ∉ insert c W) E.phantom
  simp only [ite_not] at hW hI
  change E.phantom ≤ b ∧ (∀ d ∈ List.finRange m, d ∉ W → E.utility i d ≤ b) ∧ _ at hW
  change E.phantom ≤ a ∧ (∀ d ∈ List.finRange m, d ∉ insert c W → E.utility i d ≤ a) ∧ _ at hI
  have hWa : (b : ℝ) ≤ (max a (E.utility i c) : ℚ) := by
    apply hW.2.2
    · exact_mod_cast (hI.1.trans (le_max_left a (E.utility i c)))
    · intro d _ hd
      by_cases hdc : d = c
      · subst d
        exact_mod_cast (le_max_right a (E.utility i c))
      · have hnot : d ∉ insert c W := by simpa only [mem_insert, not_or] using ⟨hdc, hd⟩
        exact_mod_cast ((hI.2.1 d (List.mem_finRange d) hnot).trans (le_max_left a (E.utility i c)))
  have hIa : (a : ℝ) ≤ (b : ℝ) := by
    apply hI.2.2
    · exact_mod_cast hW.1
    · intro d _ hd
      have hnot : d ∉ W := fun h => hd (mem_insert_of_mem h)
      exact_mod_cast hW.2.1 d (List.mem_finRange d) hnot
  have hqwa : b ≤ max a (E.utility i c) := by exact_mod_cast hWa
  have hqia : a ≤ b := by exact_mod_cast hIa
  exact le_antisymm hqwa (max_le hqia (hW.2.1 c (List.mem_finRange c) hc))

/-- At the end of the removal the executable moving offer is the ordinary
offer from the final clipped state. -/
theorem rationalMovingOffer_end (E : RationalElection n m) (S : RationalSearchState n m)
    (hp : ∀ i c, 0 ≤ S.amount i c) {d : Fin m} (hd : d ∉ S.selected)
    (i : Fin n) (c : Fin m) :
    rationalMovingOffer E d 1 S i c = rationalOffer E (rationalClip E S) i c := by
  let t := E.reserveSize S.selected i
  let a := E.reserveSize (insert d S.selected) i
  let s := E.utility i d
  let r := rationalClipScanRate S.selected (E.utility i) (S.amount i) t
  have ht : 0 < t := rationalReserve_pos E _ i
  have ha : max 0 (a - s) + s = t := by
    have hh : t = max a s := rationalReserve_insert_max E S.selected i hd
    rw [hh]
    rcases le_total a s with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right h, zero_add]
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left h, sub_add_cancel]
  have hmass : t * r + (∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * r)) = 1 := by
    dsimp only [r]
    rw [rationalClipScanRate_eq _ _ _ ht (E.utility_nonneg i) (hp i)]
    exact (rationalClipRate_spec _ _ _ ht (E.utility_nonneg i) (hp i)).2
  have hres : rationalUnspent (rationalClip E S) i = t * r := by
    change 1 - (∑ c ∈ S.selected, if c ∈ S.selected then
      min (S.amount i c) (E.utility i c * r) else 0) = _
    have he : (∑ c ∈ S.selected, if c ∈ S.selected then
        min (S.amount i c) (E.utility i c * r) else 0) =
      ∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * r) :=
      sum_congr rfl (fun c hc => if_pos hc)
    rw [he]
    linarith only [hmass]
  change E.utility i c * rationalClipScanRate S.selected (E.utility i) (S.amount i)
      (max 0 (a - 1 * s) + s) =
    E.utility i c * rationalUnspent (rationalClip E S) i / t
  rw [one_mul, ha, hres]
  change E.utility i c * r = _
  field_simp

private theorem movingUtility_zero {out : List ℝ} (ψ : ℝ → ℝ)
    (hsorted : out.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ out, 0 ≤ x) :
    movingUtility out ψ 0 = rectangleScore out ψ := by
  have hp : (0 :: out).Perm (out ++ [0]) := by
    simpa only [List.nil_append, List.append_nil] using
      (List.perm_middle (a := (0 : ℝ)) (l₁ := out) (l₂ := [])).symm
  have hsort : (out ++ [0]).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨hsorted, by simp, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact hpos x hx
  rw [movingUtility_of_sorted_perm hp hsort]
  simp only [sub_zero]
  rw [rectangleScore_append]
  have h : rectangleScore [0] (fun t => ψ (t + out.sum)) = 0 := by
    simp [rectangleScore]
  rw [h, add_zero]

/-- The moving terminal utility is the ordinary ordered objective evaluated
against the final raw amount matrix before clipping. -/
theorem rationalMovingTerminalUtility_eq_ordered (E : RationalElection n m)
    (S : RationalSearchState n m) {d : Fin m} (hd : d ∉ S.selected) (i : Fin n) :
    rationalMovingTerminalUtility E d S i =
      E.toElection.orderedUtility (E.phantom : ℝ) S.selected (fun j c => (S.amount j c : ℝ)) i := by
  let R := E.toElection
  let φ : ℝ := E.phantom
  let X := S.selected
  let u := R.utility i
  let a (c : Fin m) : ℝ := S.amount i c
  let s := u d
  let f := movingRate X u a s
  let out := R.orderedList φ (insert d X) i
  let L := R.orderedList φ X i
  have hsort : L.Pairwise (· ≥ ·) := orderedList_pairwise i
  have hp := orderedList_permutation (E := R) (φ := φ) i hd
  have hfun : (fun t => f (t - s)) = clipRate X u a := by
    funext t
    simp only [f, movingRate, sub_add_cancel]
  change movingUtility out f s = rectangleScore L (clipRate X u a)
  by_cases hs : 0 < s
  · have hperm : (s :: out).Perm L := by
      change L.Perm (if 0 < s then s :: out else out) at hp
      rw [if_pos hs] at hp
      exact hp.symm
    rw [movingUtility_of_sorted_perm hperm hsort, hfun]
  · have hs₀ : s = 0 := le_antisymm (le_of_not_gt hs) (R.utility_nonneg i d)
    have hL : out = L := orderedList_insert_zero (E := R) (φ := φ) i hd hs₀
    rw [hL, hs₀]
    rw [movingUtility_zero f hsort (fun v hv => (orderedList_pos (rationalPhantom_isPhantom E) hv).le)]
    have hf : f = clipRate X u a := by
      funext t
      simp only [f, movingRate, hs₀, add_zero]
    rw [hf]

/-- Exact correspondence between final rational clipping and the real payment
construction at the ordinary phantom reserve. -/
theorem rationalClip_amount_cast (E : RationalElection n m) (S : RationalSearchState n m)
    (hp : ∀ i c, 0 ≤ S.amount i c) (i : Fin n) (c : Fin m) :
    ((rationalClip E S).amount i c : ℝ) =
      clipPayment S.selected (E.toElection.utility i) (fun e => (S.amount i e : ℝ))
        (E.toElection.phantomReserve (E.phantom : ℝ) S.selected i) c := by
  let W := S.selected
  have ht := rationalReserve_pos E W i
  have hr := rationalScanRate_cast W (E.utility i) (S.amount i) ht (E.utility_nonneg i) (hp i)
  rw [rationalReserve_eq E W i] at hr
  by_cases hc : c ∈ S.selected
  · unfold rationalClip clipPayment
    simp only [if_pos hc, Rat.cast_min, Rat.cast_mul]
    rw [hr]
    rfl
  · unfold rationalClip clipPayment
    simp only [if_neg hc, Rat.cast_zero]

/-- Clipping a valid raw amount matrix with exterior offers inside their
caps gives an eligible state. -/
theorem rationalClip_eligible_of_caps (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (ha : ∀ i c, 0 ≤ S.amount i c)
    (hcol : ∀ c ∈ S.selected, (∑ i, S.amount i c) ≤ q * (E.cost c : ℚ))
    (hout : ∀ c ∉ S.selected,
      (∑ i, rationalOffer E (rationalClip E S) i c) ≤ q * (E.cost c : ℚ)) :
    (rationalClip E S).Eligible E q := by
  let R := E.toElection
  let T := rationalClip E S
  let t := R.phantomReserve (E.phantom : ℝ) T.selected
  let a (i : Fin n) (c : Fin m) := (S.amount i c : ℝ)
  have ht (i : Fin n) : 0 < t i := (rationalPhantom_isPhantom E).1.trans_le (le_max_right _ _)
  have ha' (i : Fin n) (c : Fin m) : 0 ≤ a i c := by
    dsimp [a]
    exact_mod_cast ha i c
  have hc' (c : Fin m) (hc : c ∈ S.selected) : (∑ i, a i c) ≤ (q : ℝ) * R.cost c := by
    change (∑ i, (S.amount i c : ℝ)) ≤ (q : ℝ) * (E.cost c : ℝ)
    exact_mod_cast hcol c hc
  let P : PaymentSystem R (q : ℝ) T.selected t := clipSystem a ht (fun i c _ => ha' i c) hc'
  have hpay (i : Fin n) (c : Fin m) : P.payment i c = (T.amount i c : ℝ) :=
    (rationalClip_amount_cast E S ha i c).symm
  apply eligible_of_paymentSystem (S := T) P hpay
  intro c hc
  simp_rw [paymentSystem_offer_cast (S := T) P hpay]
  change (∑ i, (rationalOffer E T i c : ℝ)) ≤ (q : ℝ) * (E.cost c : ℝ)
  exact_mod_cast hout c hc

/-- Final clipping changes none of the ordered objective rectangles. Their
right endpoints are all at least the first reserve size. -/
theorem rationalClip_score_eq (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (ha : ∀ i c, 0 ≤ S.amount i c) :
    (rationalClip E S).score E q = S.score E q := by
  let R := E.toElection
  let φ : ℝ := E.phantom
  let W := S.selected
  let a (i : Fin n) (c : Fin m) := (S.amount i c : ℝ)
  let T := rationalClip E S
  have hφ : R.IsPhantom φ := rationalPhantom_isPhantom E
  change (∑ i, R.orderedUtility φ W (fun i c => (T.amount i c : ℝ)) i) -
      (S.capCost E q : ℝ) =
    (∑ i, R.orderedUtility φ W a i) - (S.capCost E q : ℝ)
  congr 1
  apply sum_congr rfl
  intro i _
  let L := R.orderedList φ W i
  let t := R.phantomReserve φ W i
  have ht : 0 < t := hφ.1.trans_le (le_max_right _ _)
  unfold Election.orderedUtility rectangleScore
  congr 1
  apply sum_congr rfl
  intro j _
  let z := (L.take (j.val + 1)).sum
  have hhead : L.headD 0 = t := orderedList_head hφ i
  have hmem : L.headD 0 ∈ L.take (j.val + 1) := by
    cases hL : L with
    | nil => exact (orderedList_ne_nil (E := R) (φ := φ) (W := W) i hL).elim
    | cons b bs => simp [hL, List.take_succ_cons]
  have hsum : t ≤ z := by
    rw [← hhead]
    exact List.single_le_sum (fun v hv =>
      (orderedList_pos hφ ((List.take_sublist ..).subset hv)).le) _ hmem
  change L[j] * clipRate W (R.utility i) (fun c => (T.amount i c : ℝ)) z =
    L[j] * clipRate W (R.utility i) (a i) z
  have hpay : (fun c => (T.amount i c : ℝ)) =
      clipPayment W (R.utility i) (a i) t := funext (rationalClip_amount_cast E S ha i)
  rw [hpay, clipRate_clipPayment (fun c _ => R.utility_nonneg i c) ht hsum]

/-- An insertion at a grid time never raises the terminal offer, including for
the removed candidate who is excluded from the intermediate cap checks. -/
theorem rationalMovingInsert_end_offer_le (E : RationalElection n m)
    (S : RationalSearchState n m) (hp : ∀ i c, 0 ≤ S.amount i c)
    {d c : Fin m} (hd : c ≠ d) (hc : c ∉ S.selected)
    (i : Fin n) (e : Fin m) {θ : ℚ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let T : RationalSearchState n m := ⟨insert c S.selected, fun j x =>
      if x = c then rationalMovingOffer E d θ S j c else S.amount j x⟩
    rationalMovingOffer E d 1 T i e ≤ rationalMovingOffer E d 1 S i e := by
  let R := E.toElection
  let φ : ℝ := E.phantom
  let X := S.selected
  let u := R.utility i
  let s := u d
  let z := (θ : ℝ) * s
  let p (x : Fin m) : ℝ := S.amount i x
  let a := R.phantomReserve φ (insert d X) i
  let b := R.phantomReserve φ (insert d (insert c X)) i
  let τ := max a z - z
  let t := max a s - s
  let t' := max b s - s
  let ψ := movingRate X u p s
  let offer := u c * ψ τ
  let ψ' := movingRate (insert c X) u (fun x => if x = c then offer else p x) s
  let T : RationalSearchState n m := ⟨insert c X, fun j x =>
    if x = c then rationalMovingOffer E d θ S j c else S.amount j x⟩
  have hS : 0 ≤ s := R.utility_nonneg i d
  have hz : 0 ≤ z := mul_nonneg (by exact_mod_cast hθ₀) hS
  have hzle : z ≤ s := mul_le_of_le_one_left hS (by exact_mod_cast hθ₁)
  have hT (j : Fin n) (x : Fin m) : 0 ≤ T.amount j x := by
    by_cases hxc : x = c
    · simpa only [T, if_pos hxc] using (rationalMovingOffer_bounds E S hp d j c hθ₁).1
    · simpa only [T, if_neg hxc] using hp j x
  have ha : 0 < a := (rationalPhantom_isPhantom E).1.trans_le (le_max_right _ _)
  have hb : 0 < b := (rationalPhantom_isPhantom E).1.trans_le (le_max_right _ _)
  have hτ : 0 < τ + s := by
    have hx := le_max_left a z
    dsimp [τ]
    linarith only [ha, hzle, hx]
  have ht' : 0 < t' + s := by simpa [t'] using hb.trans_le (le_max_left b s)
  have ht : 0 < t + s := by simpa [t] using ha.trans_le (le_max_left a s)
  have hcI : c ∉ insert d X := by simpa only [mem_insert, not_or] using ⟨hd, hc⟩
  have hab : a = max b (u c) := by
    have h := rationalReserve_insert_max E (insert d X) i hcI
    rw [insert_comm c d X] at h
    have h' : (E.reserveSize (insert d X) i : ℝ) =
        max (E.reserveSize (insert d (insert c X)) i : ℝ) (E.utility i c : ℝ) := by exact_mod_cast h
    rw [rationalReserve_eq, rationalReserve_eq] at h'
    exact h'
  have hrate : ψ' t' ≤ ψ t := by
    have h := movingRate_add (X := X) (a := p) (u := u) hc (fun x _ => R.utility_nonneg i x) hτ ht'
    dsimp only at h
    change ψ' t' ≤ ψ t' ∧ (τ ≤ t' + u c → ψ' t' = ψ (t' + u c)) at h
    by_cases he : a = b
    · have htEq : t = t' := by simp only [t, t', he]
      rw [htEq]
      exact h.1
    · have hac : a = u c := by
        rcases le_total (u c) b with hl | hl
        · exact (he (hab.trans (max_eq_left hl))).elim
        · exact hab.trans (max_eq_right hl)
      have hτa : τ ≤ a := by
        dsimp [τ]
        rcases le_total a z with hl | hl
        · rw [max_eq_right hl, sub_self]
          exact ha.le
        · rw [max_eq_left hl]
          exact sub_le_self _ hz
      have htt : 0 ≤ t' := sub_nonneg.mpr (le_max_right b s)
      have hsum : τ ≤ t' + u c := by rw [← hac]; exact hτa.trans (le_add_of_nonneg_left htt)
      rw [h.2 hsum]
      apply (clipRate_strictAnti (p := p) (fun j (_ : j ∈ X) => R.utility_nonneg i j)).antitoneOn ht
      · exact hτ.trans_le (add_le_add hsum le_rfl)
      · apply add_le_add _ le_rfl
        have hta : t ≤ a := by
          dsimp [t]
          rcases le_total a s with hl | hl
          · rw [max_eq_right hl, sub_self]
            exact ha.le
          · rw [max_eq_left hl]
            exact sub_le_self _ hS
        rw [← hac]
        exact hta.trans (le_add_of_nonneg_left htt)
  have hAmt : ∀ x, (T.amount i x : ℝ) = if x = c then offer else p x := by
    intro x
    by_cases hxc : x = c
    · have h := rationalMovingOffer_cast E S hp d i c hθ₁
      dsimp only at h
      rw [orderedList_head (rationalPhantom_isPhantom E) i] at h
      have ho : (rationalMovingOffer E d θ S i c : ℝ) = offer := h
      simp only [T, if_pos hxc, ho]
    · simp only [T, p, if_neg hxc]
  have hOld := rationalMovingOffer_cast E S hp d i e (by norm_num : (1 : ℚ) ≤ 1)
  have hNew := rationalMovingOffer_cast E T hT d i e (by norm_num : (1 : ℚ) ≤ 1)
  dsimp only at hOld hNew
  simp only [Rat.cast_one, one_mul, orderedList_head (rationalPhantom_isPhantom E)] at hOld hNew
  rw [show (fun x => (T.amount i x : ℝ)) = (fun x => if x = c then offer else p x) from funext hAmt] at hNew
  change (rationalMovingOffer E d 1 T i e : ℝ) = u e * ψ' t' at hNew
  change (rationalMovingOffer E d 1 S i e : ℝ) = u e * ψ t at hOld
  have hle : (rationalMovingOffer E d 1 T i e : ℝ) ≤ (rationalMovingOffer E d 1 S i e : ℝ) := by
    rw [hNew, hOld]
    exact mul_le_mul_of_nonneg_left hrate (R.utility_nonneg i e)
  exact_mod_cast hle

/-- A zero-utility entry with zero amount does not enter the clipping equation. -/
private theorem clipRate_insert_zero_row {ι : Type*} [DecidableEq ι] {W : Finset ι}
    {c : ι} {u a b : ι → ℝ} {t : ℝ} (ht : 0 < t) (hc : c ∉ W)
    (hu : ∀ e, 0 ≤ u e) (huc : u c = 0) (hbc : b c = 0)
    (hab : ∀ d ∈ W, b d = a d) : clipRate (insert c W) u b t = clipRate W u a t := by
  apply clipRate_eq_of_load (fun d _ => hu d) ht
  let r := clipRate W u a t
  have hsum : (∑ e ∈ W, min (b e) (u e * r)) =
      ∑ e ∈ W, min (a e) (u e * r) := sum_congr rfl fun d hd => by rw [hab d hd]
  change clipLoad (insert c W) u b t r = 1
  rw [clipLoad, sum_insert hc, hbc, huc, zero_mul, min_self, zero_add, hsum]
  exact clipRate_spec (fun d _ => hu d) ht

/-- Selecting a candidate of zero utility leaves a voter's moving utility and
offers unchanged. -/
theorem rationalMovingInsert_voter_zero (E : RationalElection n m)
    (S : RationalSearchState n m) (hp : ∀ i c, 0 ≤ S.amount i c)
    {d c : Fin m} (hd : c ≠ d) (hc : c ∉ S.selected)
    (i : Fin n) (hci : E.utility i c = 0) {θ : ℚ} (hθ₁ : θ ≤ 1)
    (hpay : ∀ j x, 0 ≤ (if x = c then rationalMovingOffer E d θ S j c else S.amount j x)) :
    let T : RationalSearchState n m := ⟨insert c S.selected, fun j e =>
      if e = c then rationalMovingOffer E d θ S j c else S.amount j e⟩
    (rationalMovingOffer E d θ S i c : ℝ) ≤
      rationalMovingTerminalUtility E d T i - rationalMovingTerminalUtility E d S i ∧
    ∀ e, rationalMovingOffer E d θ T i e ≤ rationalMovingOffer E d θ S i e := by
  let R := E.toElection
  let φ : ℝ := E.phantom
  let X := S.selected
  let u := R.utility i
  let s := u d
  let z := (θ : ℝ) * s
  let T : RationalSearchState n m := ⟨insert c X, fun j x =>
    if x = c then rationalMovingOffer E d θ S j c else S.amount j x⟩
  let a (x : Fin m) : ℝ := S.amount i x
  let b (x : Fin m) : ℝ := T.amount i x
  let out := R.orderedList φ (insert d X) i
  let rest := R.orderedList φ (insert d (insert c X)) i
  let ψ := movingRate X u a s
  let ψ' := movingRate (insert c X) u b s
  have hu : u c = 0 := by
    change (E.utility i c : ℝ) = 0
    exact_mod_cast hci
  have hoff : rationalMovingOffer E d θ S i c = 0 := by
    unfold rationalMovingOffer
    rw [hci, zero_mul]
  have hb : b c = 0 := by simp [b, T, hoff]
  have hab (x : Fin m) (hx : x ∈ X) : b x = a x := by
    have hne : x ≠ c := fun h => hc (h ▸ hx)
    simp only [b, a, T, if_neg hne]
  have hsame : rest = out := by
    have hcI : c ∉ insert d X := by simpa only [mem_insert, not_or] using ⟨hd, hc⟩
    have h := orderedList_insert_zero (E := R) (φ := φ) i hcI hu
    rw [insert_comm c d X] at h
    exact h
  have hRate (t : ℝ) (ht : 0 < t + s) : ψ' t = ψ t :=
    clipRate_insert_zero_row ht hc (R.utility_nonneg i) hu hb hab
  have hterminal : rationalMovingTerminalUtility E d T i = rationalMovingTerminalUtility E d S i := by
    change movingUtility rest ψ' s = movingUtility out ψ s
    rw [hsame]
    classical
    let L := (s :: out).mergeSort (· ≥ ·)
    change rectangleScore L (fun t => ψ' (t - s)) =
      rectangleScore L (fun t => ψ (t - s))
    have hnonneg (v : ℝ) (hv : v ∈ L) : 0 ≤ v := by
      have hx : v ∈ s :: out := List.mem_mergeSort.mp hv
      rcases List.mem_cons.mp hx with rfl | h
      · exact R.utility_nonneg i d
      · exact (orderedList_pos (rationalPhantom_isPhantom E) h).le
    unfold rectangleScore
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases hj : L[j] = 0
    · rw [hj, zero_mul, zero_mul]
    · let l := L.take (j.val + 1)
      have hm : L[j] ∈ l := by
        have hl : j.val < l.length := by simp [l, j.isLt, Nat.lt_min]
        have hh := List.getElem_mem (l := l) hl
        simpa only [l, List.getElem_take, Fin.getElem_fin] using hh
      have hv : 0 < L[j] := lt_of_le_of_ne (hnonneg _ (List.getElem_mem j.isLt)) (Ne.symm hj)
      have hsum : L[j] ≤ l.sum := List.single_le_sum
        (fun x hx => hnonneg x ((List.take_sublist ..).subset hx)) _ hm
      change L[j] * ψ' (l.sum - s) = L[j] * ψ (l.sum - s)
      rw [hRate _ (by rw [sub_add_cancel]; exact hv.trans_le hsum)]
  change (rationalMovingOffer E d θ S i c : ℝ) ≤
    rationalMovingTerminalUtility E d T i - rationalMovingTerminalUtility E d S i ∧ _
  refine ⟨?_, ?_⟩
  · rw [hoff, Rat.cast_zero, hterminal, sub_self]
  · intro e
    let t := max (out.headD 0) z - z
    have hP : 0 < t + s := by
      dsimp [t]
      rw [orderedList_head (rationalPhantom_isPhantom E) i]
      have ha : 0 < R.phantomReserve φ (insert d X) i :=
        (rationalPhantom_isPhantom E).1.trans_le (le_max_right _ _)
      have hz : z ≤ s := mul_le_of_le_one_left (R.utility_nonneg i d) (by exact_mod_cast hθ₁)
      have hh := le_max_left (R.phantomReserve φ (insert d X) i) z
      linarith only [ha, hz, hh]
    have h₁ := rationalMovingOffer_cast E T hpay d i e hθ₁
    have h₂ := rationalMovingOffer_cast E S hp d i e hθ₁
    change (rationalMovingOffer E d θ T i e : ℝ) = u e * ψ' (max (rest.headD 0) z - z) at h₁
    change (rationalMovingOffer E d θ S i e : ℝ) = u e * ψ t at h₂
    rw [hsame] at h₁
    have hreal : (rationalMovingOffer E d θ T i e : ℝ) = (rationalMovingOffer E d θ S i e : ℝ) := by
      rw [h₁, h₂, hRate _ hP]
    exact_mod_cast hreal.le

/-- Cap conditions during the grid removal, with the removed candidate's cap
retained at the terminal time. -/
structure RationalSearchState.ValidGridState (E : RationalElection n m) (q θ : ℚ)
    (d : Fin m) (S : RationalSearchState n m) : Prop where
  removed : d ∉ S.selected
  nonneg : ∀ i c, 0 ≤ S.amount i c
  cap : ∀ c ∈ S.selected, (∑ i, S.amount i c) ≤ q * (E.cost c : ℚ)
  outside : ∀ c, c ≠ d → c ∉ S.selected →
    (∑ i, rationalMovingOffer E d θ S i c) ≤ q * (E.cost c : ℚ)
  target_end : (∑ i, rationalMovingOffer E d 1 S i d) ≤ q * (E.cost d : ℚ)

noncomputable def rationalMovingTerminalScore (E : RationalElection n m) (q : ℚ)
    (d : Fin m) (S : RationalSearchState n m) : ℝ :=
  (∑ i, rationalMovingTerminalUtility E d S i) - (S.capCost E q : ℝ)

/-- One complete fixed-time scan realizes the greedy insertion loop. Its fuel
counts remaining candidates and the error accounts for exactly the inserted set. -/
theorem rationalMovingAdds_of_step {E : RationalElection n m} {q : ℚ}
    {d : Fin m} {time nextTime : ℚ} {loss : ℝ}
    (hstep : ∀ S : RationalSearchState n m, S.ValidGridState E q time d →
      ∀ c, c ≠ d → c ∉ S.selected →
      q * (E.cost c : ℚ) < ∑ i, rationalMovingOffer E d nextTime S i c →
      let T : RationalSearchState n m := ⟨insert c S.selected, fun i x =>
        if x = c then rationalMovingOffer E d time S i c else S.amount i x⟩
      T.ValidGridState E q time d ∧ q * (E.cost c : ℚ) ≤ n ∧
        rationalMovingTerminalScore E q d S - loss ≤ rationalMovingTerminalScore E q d T)
    (fuel : ℕ) (S : RationalSearchState n m) (hS : S.ValidGridState E q time d)
    (hfuel : m ≤ S.selected.card + fuel) :
    let T := rationalMovingAdds E q d time nextTime fuel S
    T.ValidGridState E q nextTime d ∧ S.selected ⊆ T.selected ∧
      (∀ c ∈ T.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
      rationalMovingTerminalScore E q d S -
        loss * ((T.selected.card : ℝ) - (S.selected.card : ℝ)) ≤
          rationalMovingTerminalScore E q d T := by
  classical
  induction fuel generalizing S with
  | zero =>
    have hcard : (univ : Finset (Fin m)).card ≤ S.selected.card := by simpa using hfuel
    have he : S.selected = univ := eq_of_subset_of_card_le (subset_univ _) hcard
    exact (hS.removed (he ▸ mem_univ d)).elim
  | succ fuel ih =>
    let excessive (c : Fin m) : Bool := decide (c ≠ d ∧ c ∉ S.selected ∧
      q * (E.cost c : ℚ) < ∑ i, rationalMovingOffer E d nextTime S i c)
    have heval : rationalMovingAdds E q d time nextTime (fuel+1) S =
      match (List.finRange m).find? excessive with
      | none => S
      | some c => rationalMovingAdds E q d time nextTime fuel
          ⟨insert c S.selected, fun i x =>
            if x = c then rationalMovingOffer E d time S i c else S.amount i x⟩ := rfl
    dsimp only
    rw [heval]
    cases hfind : (List.finRange m).find? excessive with
    | none =>
      have hcap (c : Fin m) (hd : c ≠ d) (hc : c ∉ S.selected) :
          (∑ i, rationalMovingOffer E d nextTime S i c) ≤ q * (E.cost c : ℚ) := by
        apply le_of_not_gt
        intro hbad
        exact (List.find?_eq_none.mp hfind c (List.mem_finRange c))
          (show excessive c = true from decide_eq_true ⟨hd, hc, hbad⟩)
      refine ⟨⟨hS.removed, hS.nonneg, hS.cap, hcap, hS.target_end⟩, Subset.rfl, ?_, ?_⟩
      · simp
      · simp
    | some c =>
      have hgood : excessive c = true := List.find?_some hfind
      have ⟨hd, hc, hbad⟩ : c ≠ d ∧ c ∉ S.selected ∧
          q * (E.cost c : ℚ) < ∑ i, rationalMovingOffer E d nextTime S i c :=
        of_decide_eq_true hgood
      let U : RationalSearchState n m := ⟨insert c S.selected, fun i x =>
        if x = c then rationalMovingOffer E d time S i c else S.amount i x⟩
      let T := rationalMovingAdds E q d time nextTime fuel U
      have ⟨hU, hccap, hscore⟩ := hstep S hS c hd hc hbad
      have hu : U.selected.card = S.selected.card + 1 := card_insert_of_notMem hc
      have hufuel : m ≤ U.selected.card + fuel := by rw [hu]; omega
      have ⟨hvalid, hsub, hnewcap, hscore'⟩ := ih U hU hufuel
      have hsub' : S.selected ⊆ U.selected := subset_insert _ _
      refine ⟨hvalid, hsub'.trans hsub, ?_, ?_⟩
      · intro x hx
        obtain ⟨hxT, hxS⟩ := mem_sdiff.mp hx
        by_cases hxU : x ∈ U.selected
        · change x ∈ insert c S.selected at hxU
          rcases mem_insert.mp hxU with rfl | h
          · exact hccap
          · exact (hxS h).elim
        · exact hnewcap x (mem_sdiff.mpr ⟨hxT, hxU⟩)
      · change rationalMovingTerminalScore E q d S -
          loss * ((T.selected.card : ℝ) - (S.selected.card : ℝ)) ≤
            rationalMovingTerminalScore E q d T
        change rationalMovingTerminalScore E q d U -
          loss * ((T.selected.card : ℝ) - (U.selected.card : ℝ)) ≤
            rationalMovingTerminalScore E q d T at hscore'
        rw [hu, Nat.cast_add, Nat.cast_one] at hscore'
        linarith only [hscore, hscore']

/-- A concrete insertion on the grid respects the current caps and costs at
most the sum of the individual changes between adjacent grid times. -/
theorem rationalMovingInsert_step {E : RationalElection n m} {q θ θ' : ℚ}
    {d : Fin m} (hθ : 0 ≤ θ) (htimes : θ ≤ θ') (hθ' : θ' ≤ 1)
    (S : RationalSearchState n m) (hS : S.ValidGridState E q θ d)
    (c : Fin m) (hd : c ≠ d) (hc : c ∉ S.selected)
    (hbad : q * (E.cost c : ℚ) < ∑ i, rationalMovingOffer E d θ' S i c) :
    let T : RationalSearchState n m := ⟨insert c S.selected, fun i x =>
      if x = c then rationalMovingOffer E d θ S i c else S.amount i x⟩
    T.ValidGridState E q θ d ∧ q * (E.cost c : ℚ) ≤ n ∧
      rationalMovingTerminalScore E q d S - (n : ℝ) * ((θ' : ℝ) - (θ : ℝ)) ≤
        rationalMovingTerminalScore E q d T := by
  let T : RationalSearchState n m := ⟨insert c S.selected, fun i x =>
    if x = c then rationalMovingOffer E d θ S i c else S.amount i x⟩
  let X := S.selected
  have hTsel : T.selected = insert c X := rfl
  have hθ₁ := htimes.trans hθ'
  have ha (i : Fin n) (e : Fin m) : 0 ≤ T.amount i e := by
    by_cases he : e = c
    · simpa only [T, if_pos he] using (rationalMovingOffer_bounds E S hS.nonneg d i c hθ₁).1
    · simpa only [T, if_neg he] using hS.nonneg i e
  have hrow (i : Fin n) :
      (rationalMovingOffer E d θ S i c : ℝ) ≤
        rationalMovingTerminalUtility E d T i - rationalMovingTerminalUtility E d S i ∧
      ∀ e, rationalMovingOffer E d θ T i e ≤ rationalMovingOffer E d θ S i e := by
    by_cases hi : 0 < E.utility i c
    · exact rationalMovingInsert_voter_pos E S hS.nonneg hd hc i hi hθ hθ₁
    · have hz : E.utility i c = 0 := le_antisymm (le_of_not_gt hi) (E.utility_nonneg i c)
      exact rationalMovingInsert_voter_zero E S hS.nonneg hd hc i hz hθ₁ ha
  have hcap' : q * (E.cost c : ℚ) ≤ n := by
    apply hbad.le.trans
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℚ) :=
        sum_le_sum (fun i _ => (rationalMovingOffer_bounds E S hS.nonneg d i c hθ').2 hc)
      _ = _ := by simp
  have hvalid : T.ValidGridState E q θ d := by
    refine ⟨?_, ha, ?_, ?_, ?_⟩
    · rw [hTsel, mem_insert, not_or]
      exact ⟨Ne.symm hd, hS.removed⟩
    · intro e he
      by_cases hec : e = c
      · subst e
        have he : ∀ i, T.amount i c = rationalMovingOffer E d θ S i c := fun i => by simp [T]
        simp_rw [he]
        exact hS.outside c hd hc
      · have heq : ∀ i, T.amount i e = S.amount i e := fun i => by simp [T, hec]
        simp_rw [heq]
        apply hS.cap
        rw [hTsel, mem_insert] at he
        exact he.resolve_left hec
    · intro e he heT
      have heX : e ∉ S.selected := fun h => heT (mem_insert_of_mem h)
      exact (sum_le_sum (fun i _ => (hrow i).2 e)).trans (hS.outside e he heX)
    · exact (sum_le_sum (fun i _ =>
        rationalMovingInsert_end_offer_le E S hS.nonneg hd hc i d hθ hθ₁)).trans hS.target_end
  refine ⟨hvalid, hcap', ?_⟩
  have hscore : (∑ i, (rationalMovingOffer E d θ S i c : ℝ)) ≤
      (∑ i, rationalMovingTerminalUtility E d T i) -
        (∑ i, rationalMovingTerminalUtility E d S i) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum (fun i _ => (hrow i).1)
  have hcost : T.capCost E q = S.capCost E q + q * (E.cost c : ℚ) := by
    unfold RationalSearchState.capCost
    rw [hTsel, sum_insert hc]
    exact add_comm _ _
  have harr := (rationalMovingOffers_lipschitz (E := E) S hS.nonneg hd hc htimes hθ').2
  have hloss : q * (E.cost c : ℚ) - (n : ℚ) * (θ' - θ) ≤ ∑ i, rationalMovingOffer E d θ S i c := by
    linarith only [hbad, harr]
  have hloss' : (q : ℝ) * (E.cost c : ℝ) - (n : ℝ) * ((θ' : ℝ) - (θ : ℝ)) ≤
      ∑ i, (rationalMovingOffer E d θ S i c : ℝ) := by exact_mod_cast hloss
  change rationalMovingTerminalScore E q d S - _ ≤ rationalMovingTerminalScore E q d T
  rw [rationalMovingTerminalScore, rationalMovingTerminalScore, hcost]
  push_cast
  linarith only [hscore, hloss']

/-- The actual fold over the uniform grid inherits the insertion-count error
bound and never raises the protected deleted candidate's terminal offer. -/
theorem rationalGridScan_of_moves {E : RationalElection n m} {q : ℚ}
    {d : Fin m} (J : ℕ) (hJ : 0 < J) {loss : ℝ}
    (hstep : ∀ (j : ℕ), j < J → ∀ S : RationalSearchState n m,
      S.ValidGridState E q ((j : ℚ) / J) d →
      let T := rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m S
      T.ValidGridState E q ((Nat.succ j : ℚ) / J) d ∧ S.selected ⊆ T.selected ∧
        (∀ c ∈ T.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
        rationalMovingTerminalScore E q d S -
          loss * ((T.selected.card : ℝ) - (S.selected.card : ℝ)) ≤
            rationalMovingTerminalScore E q d T)
    (S : RationalSearchState n m) (hS : S.ValidGridState E q 0 d) :
    let T := (List.range J).foldl (fun current (j : ℕ) =>
      rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m current) S
    T.ValidGridState E q 1 d ∧ S.selected ⊆ T.selected ∧
      (∀ c ∈ T.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
      rationalMovingTerminalScore E q d S -
        loss * ((T.selected.card : ℝ) - (S.selected.card : ℝ)) ≤
          rationalMovingTerminalScore E q d T := by
  let move (current : RationalSearchState n m) (j : ℕ) :=
    rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m current
  let z (l : ℕ) := (List.range l).foldl move S
  have hrun (l : ℕ) (hl : l ≤ J) :
      (z l).ValidGridState E q ((l : ℚ) / J) d ∧ S.selected ⊆ (z l).selected ∧
        (∀ c ∈ (z l).selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
        rationalMovingTerminalScore E q d S -
          loss * (((z l).selected.card : ℝ) - (S.selected.card : ℝ)) ≤
            rationalMovingTerminalScore E q d (z l) := by
    induction l with
    | zero => simpa [z] using hS
    | succ l ih =>
      have ⟨hU, hsub, hcap, hcost⟩ := ih (Nat.le_of_succ_le hl)
      have ⟨hT, hsub', hcap', hcost'⟩ := hstep l (Nat.lt_of_succ_le hl) (z l) hU
      have hrun' : z (l+1) = move (z l) l := by simp [z, List.range_succ, List.foldl_append]
      rw [hrun']
      refine ⟨hT, hsub.trans hsub', ?_, ?_⟩
      · intro c hc
        obtain ⟨hcT, hcS⟩ := mem_sdiff.mp hc
        by_cases hcU : c ∈ (z l).selected
        · exact hcap c (mem_sdiff.mpr ⟨hcU, hcS⟩)
        · exact hcap' c (mem_sdiff.mpr ⟨hcT, hcU⟩)
      · change rationalMovingTerminalScore E q d (z l) -
          loss * (((move (z l) l).selected.card : ℝ) - ((z l).selected.card : ℝ)) ≤
            rationalMovingTerminalScore E q d (move (z l) l) at hcost'
        linarith only [hcost, hcost']
  have hJq : (J : ℚ) ≠ 0 := by exact_mod_cast hJ.ne'
  have h := hrun J le_rfl
  rwa [div_self hJq] at h

/-- The uniform grid has additive error at most the number of additions
times n/J, with preservation of the actual column cap invariants. -/
theorem rationalGridScan_valid {E : RationalElection n m} {q : ℚ}
    {d : Fin m} (J : ℕ) (hJ : 0 < J) (S : RationalSearchState n m)
    (hS : S.ValidGridState E q 0 d) :
    let T := (List.range J).foldl (fun current (j : ℕ) =>
      rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m current) S
    T.ValidGridState E q 1 d ∧ S.selected ⊆ T.selected ∧
      (∀ c ∈ T.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
      rationalMovingTerminalScore E q d S -
        ((n : ℝ) / J) * ((T.selected.card : ℝ) - (S.selected.card : ℝ)) ≤
          rationalMovingTerminalScore E q d T := by
  refine rationalGridScan_of_moves J hJ (loss := (n : ℝ) / J) ?_ S hS
  intro j hj U hU
  refine rationalMovingAdds_of_step (time := (j : ℚ) / J) (nextTime := (Nat.succ j : ℚ) / J)
    (loss := (n : ℝ) / J) ?_ m U hU (by omega)
  intro V hV c hcd hc hbad
  have hJq : (0 : ℚ) < J := by exact_mod_cast hJ
  have htop : (Nat.succ j : ℚ) / J ≤ 1 :=
    (div_le_one₀ hJq).mpr (by exact_mod_cast Nat.succ_le_iff.mpr hj)
  have hzero : 0 ≤ (j : ℚ) / J := div_nonneg (Nat.cast_nonneg _) hJq.le
  have htimes : (j : ℚ) / J ≤ (Nat.succ j : ℚ) / J :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hJq.le
  have h := rationalMovingInsert_step hzero htimes htop V hV c hcd hc hbad
  have hJr : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hdif : (n : ℝ) *
      ((((Nat.succ j : ℚ) / J : ℚ) : ℝ) - ((((j : ℚ) / J : ℚ) : ℝ))) =
      (n : ℝ) / J := by
    push_cast
    field_simp
    <;> ring
  simpa only [hdif] using h

/-- Final clipping turns the terminal grid caps into ordinary eligibility and
retains the terminal score. -/
theorem rationalClip_of_valid_grid_end (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (T : RationalSearchState n m) (hT : T.ValidGridState E q 1 d) :
    (rationalClip E T).Eligible E q ∧
      (rationalClip E T).score E q = rationalMovingTerminalScore E q d T := by
  refine ⟨rationalClip_eligible_of_caps E q T hT.nonneg hT.cap ?_, ?_⟩
  · intro c hc
    simp_rw [← rationalMovingOffer_end E T hT.nonneg hT.removed]
    by_cases hcd : c = d
    · subst c
      exact hT.target_end
    · exact hT.outside c hcd hc
  · rw [rationalClip_score_eq E q T hT.nonneg]
    simp only [RationalSearchState.score, rationalMovingTerminalScore,
      rationalMovingTerminalUtility_eq_ordered E T hT.removed]


/-- When the removed entry is paid at the highest row rate and the row is
fully allocated, treating that entry as added reserve leaves the initial rate
unchanged and bounds every final offer to that entry by its prepared amount.
The zero-utility case requires only that its prepared amount is zero. -/
theorem preparedMovingRate {ι : Type*} [DecidableEq ι] {W : Finset ι}
    {d : ι} {u p a : ι → ℝ} (hd : d ∈ W) (hu : ∀ e ∈ W, 0 ≤ u e)
    (hp : ∀ e ∈ W, 0 ≤ p e) (ha : ∀ e ∈ W.erase d, a e = p e)
    (hzero : u d = 0 → p d = 0)
    (hfull : 0 < u d → (∑ e ∈ W, p e) = 1 ∧ ∃ H : ℝ, 0 ≤ H ∧
      p d = u d * H ∧ ∀ e ∈ W, p e ≤ u e * H) :
    (∀ t, 0 < t → movingRate (W.erase d) u a (u d) t = clipRate W u p t) ∧
    (∀ t, 0 ≤ t → u d * movingRate (W.erase d) u a (u d) t ≤ p d) := by
  let V := W.erase d
  let s := u d
  have hs : 0 ≤ s := hu d hd
  have huV (e : ι) (he : e ∈ V) : 0 ≤ u e := hu e (mem_of_mem_erase he)
  constructor
  · intro t ht
    let r := clipRate W u p t
    have hmin : min (p d) (s * r) = s * r := by
      rcases hs.eq_or_lt with hs | hs
      · have h0 : u d = 0 := hs.symm
        simp only [s, h0, hzero h0, zero_mul, min_self]
      · obtain ⟨hbudget, H, hH, hdH, htop⟩ := hfull hs
        have hload : 1 ≤ clipLoad W u p t H := by
          rw [clipLoad, sum_congr rfl (fun e he => min_eq_left (htop e he)), hbudget]
          exact le_add_of_nonneg_left (mul_nonneg ht.le hH)
        have hrate : r ≤ H := clipRate_le_of_one_le_load hu ht hload
        rw [hdH]
        exact min_eq_right (mul_le_mul_of_nonneg_left hrate (hu d hd))
    change clipRate V u a (t + s) = r
    apply clipRate_eq_of_load huV (add_pos_of_pos_of_nonneg ht hs)
    have hspec := clipRate_spec (p := p) hu ht
    have hrewrite : (∑ e ∈ V, min (a e) (u e * r)) = ∑ e ∈ V, min (p e) (u e * r) :=
      sum_congr rfl (fun e he => by rw [ha e he])
    rw [clipLoad, hrewrite, add_mul]
    change t * r + (∑ e ∈ W, min (p e) (u e * r)) = 1 at hspec
    rw [← sum_erase_add W (fun e => min (p e) (u e * r)) hd, hmin] at hspec
    linarith only [hspec]
  · intro t ht
    rcases hs.eq_or_lt with hs | hs
    · have hs₀ : u d = 0 := hs.symm
      rw [hs₀, zero_mul, hzero hs₀]
    · obtain ⟨hbudget, H, hH, hdH, htop⟩ := hfull hs
      have hcap : 1 ≤ clipLoad V u a (t + s) H := by
        have hsum : (∑ e ∈ V, min (a e) (u e * H)) = ∑ e ∈ V, p e := by
          apply sum_congr rfl
          intro e he
          rw [ha e he, min_eq_left (htop e (mem_of_mem_erase he))]
        rw [clipLoad, hsum, add_mul]
        have hB : (∑ e ∈ V, p e) + p d = 1 :=
          (sum_erase_add W p hd).trans hbudget
        change p d = s * H at hdH
        linarith only [hB, hdH, mul_nonneg ht hH]
      have hr := clipRate_le_of_one_le_load huV (add_pos_of_nonneg_of_pos ht hs) hcap
      rw [hdH]
      exact mul_le_mul_of_nonneg_left hr hs.le

/-- Beginning the executable grid at the erased committee keeps all relevant
caps, and the score gain after moving the deleted project alone is its deficit. -/
theorem rationalGridOrigin {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (hprep : PreparedDeletion E q δ S) (hδ : 0 ≤ δ) :
    let d := hprep.target
    let A : RationalSearchState n m := ⟨S.selected, hprep.amounts⟩
    let U : RationalSearchState n m := ⟨S.selected.erase d, fun i c =>
      if c = d then 0 else hprep.amounts i c⟩
    U.ValidGridState E q 0 d ∧
      S.score E q + (δ : ℝ) / 2 ≤ rationalMovingTerminalScore E q d U := by
  let R := E.toElection
  let φ : ℝ := E.phantom
  let d := hprep.target
  let W := S.selected
  let V := W.erase d
  let A : RationalSearchState n m := ⟨W, hprep.amounts⟩
  let U : RationalSearchState n m := ⟨V, fun i c => if c = d then 0 else hprep.amounts i c⟩
  let a (i : Fin n) (c : Fin m) : ℝ := A.amount i c
  let b (i : Fin n) (c : Fin m) : ℝ := U.amount i c
  let t := R.phantomReserve φ W
  let out := R.orderedList φ W
  let ψ (i : Fin n) := movingRate V (R.utility i) (b i) (R.utility i d)
  let Pq := rationalClip E A
  have hφ : R.IsPhantom φ := rationalPhantom_isPhantom E
  have hd : d ∈ W := hprep.target_selected
  have hW : insert d V = W := insert_erase hd
  have ha (i : Fin n) (c : Fin m) : 0 ≤ a i c := by
    dsimp [a, A]
    exact_mod_cast hprep.amount_nonneg i c
  have hb (i : Fin n) (c : Fin m) : 0 ≤ U.amount i c := by
    by_cases hc : c = d
    · simp [U, hc]
    · simpa [U, hc] using hprep.amount_nonneg i c
  have hab (i : Fin n) (c : Fin m) (hc : c ∈ V) : b i c = a i c := by
    simp only [a, b, U, A, if_neg (mem_erase.mp hc).1]
  have hsupport (i : Fin n) (c : Fin m) (hc : R.utility i c = 0) : a i c = 0 := by
    change (E.utility i c : ℝ) = 0 at hc
    have he : E.utility i c = 0 := by exact_mod_cast hc
    change (hprep.amounts i c : ℝ) = 0
    exact_mod_cast hprep.amount_support i c (Or.inr he)
  have hfull (i : Fin n) (hs : 0 < R.utility i d) :
      (∑ e ∈ W, a i e) = 1 ∧ ∃ H : ℝ, 0 ≤ H ∧
        a i d = R.utility i d * H ∧ ∀ e ∈ W, a i e ≤ R.utility i e * H := by
    have hsQ : 0 < E.utility i d := by
      change 0 < (E.utility i d : ℝ) at hs
      exact_mod_cast hs
    let H := a i d / R.utility i d
    refine ⟨?_, H, div_nonneg (ha i d) hs.le, ?_, ?_⟩
    · change (∑ e ∈ W, (hprep.amounts i e : ℝ)) = 1
      exact_mod_cast hprep.target_tight i hsQ
    · dsimp only [H]
      rw [mul_comm, div_mul_cancel₀ _ hs.ne']
    · intro e he
      rcases (R.utility_nonneg i e).eq_or_lt with he0 | hepos
      · rw [← he0, hsupport i e he0.symm, zero_mul]
      · have heQ : 0 < E.utility i e := by
          change 0 < (E.utility i e : ℝ) at hepos
          exact_mod_cast hepos
        have h : a i e / R.utility i e ≤ a i d / R.utility i d := by
          change (hprep.amounts i e : ℝ) / (E.utility i e : ℝ) ≤
            (hprep.amounts i d : ℝ) / (E.utility i d : ℝ)
          exact_mod_cast hprep.target_max_ratio i e he hsQ heQ
        simpa only [H, mul_comm] using (div_le_iff₀ hepos).mp h
  have hrate (i : Fin n) :=
    preparedMovingRate (p := a i) (a := b i) hd (fun c _ => R.utility_nonneg i c)
      (fun c _ => ha i c) (hab i) (hsupport i d) (hfull i)
  have hpos (i : Fin n) : 0 < t i := hφ.1.trans_le (le_max_right _ _)
  have hcol (c : Fin m) (hc : c ∈ W) : (∑ i, a i c) ≤ (q : ℝ) * R.cost c := by
    change (∑ i, (hprep.amounts i c : ℝ)) ≤ (q : ℝ) * (E.cost c : ℝ)
    exact_mod_cast hprep.col_cap c hc
  let P : PaymentSystem R (q : ℝ) Pq.selected t := clipSystem a hpos (fun i c _ => ha i c) hcol
  have hpay (i : Fin n) (c : Fin m) : P.payment i c = (Pq.amount i c : ℝ) :=
    (rationalClip_amount_cast E A hprep.amount_nonneg i c).symm
  have hPc (i : Fin n) : P.rate i = clipRate W (R.utility i) (a i) (t i) := by
    change t i * clipRate W (R.utility i) (a i) (t i) / t i = _
    exact mul_div_cancel_left₀ _ (hpos i).ne'
  have hPoff (i : Fin n) (c : Fin m) :
      (rationalOffer E Pq i c : ℝ) = R.utility i c * clipRate W (R.utility i) (a i) (t i) := by
    have he := paymentSystem_offer_cast (S := Pq) P hpay i c
    rw [← he]
    change 1 * P.rate i * R.utility i c = _
    rw [one_mul, hPc, mul_comm]
  have hUeq (i : Fin n) (c : Fin m) (θ : ℚ) (hθ : θ ≤ 1) :
      (rationalMovingOffer E d θ U i c : ℝ) =
      R.utility i c * ψ i (max (t i) ((θ : ℝ) * R.utility i d) - (θ : ℝ) * R.utility i d) := by
    have he := rationalMovingOffer_cast E U hb d i c hθ
    dsimp only at he
    change (rationalMovingOffer E d θ U i c : ℝ) =
      R.utility i c * ψ i (max ((R.orderedList φ (insert d V) i).headD 0)
        ((θ : ℝ) * R.utility i d) - (θ : ℝ) * R.utility i d) at he
    rw [hW, orderedList_head hφ] at he
    exact he
  have hU₀ (i : Fin n) (c : Fin m) : rationalMovingOffer E d 0 U i c = rationalOffer E Pq i c := by
    have h := hUeq i c 0 zero_le_one
    simp only [Rat.cast_zero, zero_mul, sub_zero, max_eq_left (hpos i).le] at h
    change (rationalMovingOffer E d 0 U i c : ℝ) = R.utility i c * ψ i (t i) at h
    have he : ψ i (t i) = clipRate W (R.utility i) (a i) (t i) := (hrate i).1 _ (hpos i)
    rw [he, ← hPoff] at h
    exact_mod_cast h
  have hU₁ (i : Fin n) : rationalMovingOffer E d 1 U i d ≤ hprep.amounts i d := by
    have h := hUeq i d 1 le_rfl
    have he : (rationalMovingOffer E d 1 U i d : ℝ) ≤ (hprep.amounts i d : ℝ) := by
      rw [h]
      change _ ≤ a i d
      exact (hrate i).2 _ (sub_nonneg.mpr (le_max_right _ _))
    exact_mod_cast he
  have hscore (i : Fin n) :
      R.orderedUtility φ W (fun j c => (Pq.amount j c : ℝ)) i -
        rationalMovingTerminalUtility E d U i ≤ a i d := by
    let s := R.utility i d
    have hOld : R.orderedUtility φ W (fun j c => (Pq.amount j c : ℝ)) i =
        movingUtility (out i) (ψ i) 0 := by
      rw [movingUtility_zero (ψ i) (orderedList_pairwise i) (fun x hx => (orderedList_pos hφ hx).le)]
      unfold Election.orderedUtility rectangleScore
      congr 1
      apply sum_congr rfl
      intro j _
      have hpre : t i ≤ ((out i).take (j.val + 1)).sum := by
        have hh : (out i).headD 0 = t i := orderedList_head hφ i
        rw [← hh]
        exact headD_le_prefix_sum (fun x hx => (orderedList_pos hφ hx).le) j
      have he1 : (fun c => (Pq.amount i c : ℝ)) =
          clipPayment W (R.utility i) (a i) (t i) := funext (rationalClip_amount_cast E A hprep.amount_nonneg i)
      let x := ((out i).take (j.val + 1)).sum
      change (out i)[j] * clipRate W (R.utility i) (fun c => (Pq.amount i c : ℝ)) x =
        (out i)[j] * ψ i x
      have he2 : ψ i x = clipRate W (R.utility i) (a i) x :=
        (hrate i).1 _ ((hpos i).trans_le hpre)
      rw [he1, clipRate_clipPayment (fun c _ => R.utility_nonneg i c) (hpos i) hpre, he2]
    have hNew : rationalMovingTerminalUtility E d U i = movingUtility (out i) (ψ i) s := by
      unfold rationalMovingTerminalUtility
      change movingUtility (R.orderedList φ (insert d V) i) (ψ i) s = _
      rw [hW]
    rw [hOld, hNew]
    rcases (R.utility_nonneg i d).eq_or_lt with hz | hz
    · have hz' : s = 0 := hz.symm
      rw [hz', sub_self]
      exact ha i d
    · have hδt (x : ℝ) (hx : x ∈ Set.Ici 0) : 0 < x + s :=
        add_pos_of_nonneg_of_pos (Set.mem_Ici.mp hx) hz
      have hanti : AntitoneOn (ψ i) (Set.Ici 0) := by
        intro x hx y hy hxy
        exact (clipRate_strictAnti (p := b i) (fun c (_ : c ∈ V) => R.utility_nonneg i c)).antitoneOn
          (hδt x hx) (hδt y hy) (add_le_add hxy le_rfl)
      have hconv : ConvexOn ℝ (Set.Ici 0) (ψ i) := by
        refine ⟨convex_Ici _, ?_⟩
        intro x hx y hy a₁ a₂ h₁ h₂ hh
        have he : a₁ • x + a₂ • y + s = a₁ • (x + s) + a₂ • (y + s) := by
          simp only [smul_eq_mul]
          linear_combination -(s * hh)
        change clipRate V (R.utility i) (b i) (a₁ • x + a₂ • y + s) ≤
          a₁ • clipRate V (R.utility i) (b i) (x + s) +
            a₂ • clipRate V (R.utility i) (b i) (y + s)
        rw [he]
        exact (clipRate_convex (p := b i) (fun c (_ : c ∈ V) => R.utility_nonneg i c)).2
          (hδt x hx) (hδt y hy) h₁ h₂ hh
      exact (movingRemoval_loss hz.le (fun w hw => orderedList_pos hφ hw)
        (orderedList_ne_nil i) hanti hconv).trans ((hrate i).2 0 le_rfl)
  have hValid : U.ValidGridState E q 0 d := by
    refine ⟨notMem_erase _ _, hb, ?_, ?_, ?_⟩
    · intro c hc
      have hc' : c ∈ V := hc
      have hcc := (mem_erase.mp hc').1
      simpa only [U, if_neg hcc] using hprep.col_cap c (mem_of_mem_erase hc')
    · intro c hcd hc
      have hcW : c ∉ W := fun h => hc (mem_erase.mpr ⟨hcd, h⟩)
      simp_rw [hU₀]
      exact hprep.clipped_eligible.2.2.2.2.2 c hcW
    · exact (sum_le_sum (fun i _ => hU₁ i)).trans
        ((le_add_of_nonneg_right (div_nonneg hδ (by norm_num : (0 : ℚ) ≤ 2))).trans hprep.deficit)
  refine ⟨hValid, ?_⟩
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hscore i)
  rw [sum_sub_distrib] at hsum
  have hbudget : U.capCost E q + q * (E.cost d : ℚ) = Pq.capCost E q :=
    sum_erase_add W (fun c => q * (E.cost c : ℚ)) hd
  have hbudget' : (U.capCost E q : ℝ) + (q : ℝ) * (E.cost d : ℝ) = (Pq.capCost E q : ℝ) := by
    exact_mod_cast hbudget
  have hdef : (∑ i, a i d) + (δ : ℝ) / 2 ≤ (q : ℝ) * (E.cost d : ℝ) := by
    change (∑ i, (hprep.amounts i d : ℝ)) + (δ : ℝ) / 2 ≤ _
    exact_mod_cast hprep.deficit
  have hS : S.score E q ≤ Pq.score E q := hprep.score_le
  change S.score E q + (δ : ℝ) / 2 ≤
    (∑ i, rationalMovingTerminalUtility E d U i) - (U.capCost E q : ℝ)
  change S.score E q ≤ (∑ i, R.orderedUtility φ W (fun j c => (Pq.amount j c : ℝ)) i) -
    (Pq.capCost E q : ℝ) at hS
  linarith only [hsum, hbudget', hdef, hS]


/-- A row's contribution to the finite preparation potential. -/
def transferGammaRow {ι : Type*} (W : Finset ι) (u p : ι → ℚ) (M : ℕ) : ℚ :=
  ∑ c ∈ W.filter (fun c => 0 < u c), ∑ ell ∈ Icc 1 M,
    (1 - ∑ e ∈ W, min (p e) (u e * ((ell : ℚ) / ((M : ℚ) * u c))))

/-- Each sampled unspent fraction lies in [0,1]. -/
theorem transferGammaRow_bounds {ι : Type*} (W : Finset ι) (u p : ι → ℚ) (M : ℕ)
    (hu : ∀ c ∈ W, 0 ≤ u c) (hp : ∀ c ∈ W, 0 ≤ p c)
    (hrow : (∑ c ∈ W, p c) ≤ 1) :
    0 ≤ transferGammaRow W u p M ∧
      transferGammaRow W u p M ≤ (W.card : ℚ) * M := by
  let U := W.filter (fun c => 0 < u c)
  let entry (c : ι) (ell : ℕ) :=
    1 - ∑ e ∈ W, min (p e) (u e * ((ell : ℚ) / ((M : ℚ) * u c)))
  have hentry (c : ι) (hc : c ∈ U) (ell : ℕ) :
      0 ≤ entry c ell ∧ entry c ell ≤ 1 := by
    have hσ : 0 ≤ (ell : ℚ) / ((M : ℚ) * u c) :=
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mem_filter.mp hc).2.le)
    have hl : 0 ≤ ∑ e ∈ W, min (p e) (u e * ((ell : ℚ) / ((M : ℚ) * u c))) :=
      sum_nonneg (fun e he => le_min (hp e he) (mul_nonneg (hu e he) hσ))
    have hr : (∑ e ∈ W, min (p e) (u e * ((ell : ℚ) / ((M : ℚ) * u c)))) ≤ 1 :=
      (sum_le_sum (fun e _ => min_le_left _ _)).trans hrow
    exact ⟨sub_nonneg.mpr hr, sub_le_self _ hl⟩
  constructor
  · exact sum_nonneg (fun c hc => sum_nonneg (fun ell _ => (hentry c hc ell).1))
  · have hcard : (U.card : ℚ) ≤ W.card := by exact_mod_cast card_filter_le W (fun c => 0 < u c)
    change (∑ c ∈ U, ∑ ell ∈ Icc 1 M, entry c ell) ≤ _
    calc
      _ ≤ ∑ _c ∈ U, ∑ _ell ∈ Icc 1 M, (1 : ℚ) :=
        sum_le_sum (fun c hc => sum_le_sum (fun ell _ => (hentry c hc ell).2))
      _ = (U.card : ℚ) * M := by simp [Nat.card_Icc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)

/-- A row transfer decreases its finite potential by the recipient's gain,
up to one grid spacing. -/
theorem transferGammaRow_gain {ι : Type*} [DecidableEq ι] {W : Finset ι}
    {u old new : ι → ℚ} {d : ι} (hd : d ∈ W) (hdu : 0 < u d)
    (M : ℕ) (hM : 0 < M) {h : ℚ}
    (hu : ∀ e ∈ W, 0 ≤ u e) (hold : 0 ≤ old d)
    (hraise : old d ≤ new d) (hunit : new d ≤ 1) (hroom : new d ≤ u d * h)
    (hsources : ∀ c ∈ W.erase d, new c ≤ old c ∧ (new c < old c → u c * h ≤ new c))
    (hsum : (∑ c ∈ W.erase d, (old c - new c)) ≤ new d - old d) :
    new d - old d - 1 / (M : ℚ) ≤ transferGammaRow W u old M - transferGammaRow W u new M := by
  let U := W.filter (fun c => 0 < u c)
  let slope (c : ι) (ell : ℕ) := (ell : ℚ) / ((M : ℚ) * u c)
  let diff (c : ι) (ell : ℕ) := (∑ e ∈ W, min (new e) (u e * slope c ell)) -
    ∑ e ∈ W, min (old e) (u e * slope c ell)
  have hdiff (c : ι) (ell : ℕ) : 0 ≤ diff c ell :=
    sub_nonneg.mpr (transfer_clippedSum_mono hd hdu hu hraise hroom hsources hsum (slope c ell))
  have hG : transferGammaRow W u old M - transferGammaRow W u new M =
      ∑ c ∈ U, ∑ ell ∈ Icc 1 M, diff c ell := by
    unfold transferGammaRow
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro c hc
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro ell hell
    dsimp [diff, slope]
    ring
  rw [hG]
  rcases transfer_grid_point M hM (hold.trans hraise) hunit with hsmall | ⟨ell, hell, hell₁, hell₂⟩
  · have h₀ := sum_nonneg (s := U) fun c _ => sum_nonneg (s := Icc 1 M) fun ell _ => hdiff c ell
    linarith only [hold, hsmall, h₀]
  · have huc : d ∈ U := mem_filter.mpr ⟨hd, hdu⟩
    have hprod : u d * slope d ell = (ell : ℚ) / M := by
      have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
      dsimp [slope]
      field_simp
    have hleb : u d * slope d ell ≤ new d := hprod ▸ hell₂
    have hσ : slope d ell ≤ h := by
      apply (mul_le_mul_iff_right₀ hdu).mp
      exact hleb.trans hroom
    have htest := transfer_clippedSum_gain hd hu hsources hσ hleb
    have htest' : new d - old d - 1/(M : ℚ) ≤ diff d ell := by
      change u d * slope d ell - old d ≤ diff d ell at htest
      rw [hprod] at htest
      linarith only [htest, hell₁]
    exact htest'.trans
      ((single_le_sum (f := diff d) (fun j _ => hdiff d j) hell).trans
        (single_le_sum (f := fun c => ∑ j ∈ Icc 1 M, diff c j)
          (fun c _ => sum_nonneg (fun j _ => hdiff c j)) huc))

/-- A payment that decreases in a transfer retains at least the source
threshold. -/
theorem rationalVoterTransfer_source_threshold (E : RationalElection n m)
    (q h : ℚ) (S : RationalSearchState n m) {d : Fin m} (i : Fin n)
    (hdi : 0 < E.utility i d) {c : Fin m} (hc : c ∈ S.selected.erase d)
    (hdec : (rationalVoterTransfer E q d h S i).amount i c < S.amount i c) :
    E.utility i c * h ≤ (rationalVoterTransfer E q d h S i).amount i c := by
  let source (e : Fin m) :=
    if e ∈ S.selected.erase d then max 0 (S.amount i e - E.utility i e * h) else 0
  let paid := ∑ j, S.amount j d
  let increase := min (max 0 (q * (E.cost d : ℚ) - paid)) (max 0 (E.utility i d * h - S.amount i d))
  let left := max 0 (increase - rationalUnspent S i)
  let take := min (source c) (max 0 (left - ∑ e ∈ univ.filter (fun e : Fin m => e < c), source e))
  have hT : (rationalVoterTransfer E q d h S i).amount i c = S.amount i c - take := by
    simp only [rationalVoterTransfer, if_pos hdi, Function.update_self, if_neg (mem_erase.mp hc).1]
    rfl
  rw [hT] at hdec ⊢
  have ht : 0 < take := by linarith only [hdec]
  have hts : take ≤ source c := min_le_left _ _
  have hsrc : source c = S.amount i c - E.utility i c * h := by
    have hx := ht.trans_le hts
    simp only [source, if_pos hc, lt_max_iff, lt_self_iff_false, false_or] at hx
    simp only [source, if_pos hc, max_eq_right hx.le]
  rw [hsrc] at hts
  linarith only [hts]

/-- A sequence of voter transfers modifies only rows in the sequence. -/
theorem rationalVoterTransfers_frame (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (rate : Fin n → ℚ) (xs : List (Fin n)) (S : RationalSearchState n m)
    (j : Fin n) (hj : j ∉ xs) :
    (xs.foldl (fun T i => rationalVoterTransfer E q d (rate i) T i) S).amount j =
      S.amount j := by
  induction xs generalizing S with
  | nil => rfl
  | cons i xs ih =>
    have h1 : j ≠ i := fun h => hj (List.mem_cons.mpr (Or.inl h))
    have h2 : j ∉ xs := fun h => hj (List.mem_cons_of_mem _ h)
    let T := rationalVoterTransfer E q d (rate i) S i
    exact (ih T h2).trans ((rationalVoterTransfer_frame E q (rate i) S d i).2 j h1)

/-- When the combined target fits under the cap, every supporting voter
makes the full prescribed transfer in the actual preparation pass. -/
theorem rationalPreparationPass_full {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (hS : S.PreparedAmounts E q) {d : Fin m}
    (hd : d ∈ S.selected) (hδ : 0 ≤ δ)
    (hfinish : (rationalPreparationPass E q δ d S).2 = true) :
    let T := (rationalPreparationPass E q δ d S).1
    ∀ i, 0 < E.utility i d →
      rationalUnspent T i = 0 ∧
      T.amount i d = E.utility i d * rationalTargetRate E S d i ∧
      ∀ c ∈ S.selected.erase d, T.amount i c ≤ E.utility i c * rationalTargetRate E S d i := by
  let rate := rationalTargetRate E S d
  let target (i : Fin n) := E.utility i d * rate i
  let move (T : RationalSearchState n m) (i : Fin n) := rationalVoterTransfer E q d (rate i) T i
  have hfit' : (∑ i, target i) ≤ q * (E.cost d : ℚ) - δ / 2 := of_decide_eq_true hfinish
  have hfit : (∑ i, target i) ≤ q * (E.cost d : ℚ) :=
    hfit'.trans (sub_le_self _ (div_nonneg hδ (by norm_num : (0 : ℚ) ≤ 2)))
  have hinit (i : Fin n) : S.amount i d ≤ target i := by
    by_cases hi : 0 < E.utility i d
    · exact (rationalTargetRate_capacity E hd i hi (hS.nonneg i) (hS.unspent i)).1
    · have hz := le_antisymm (le_of_not_gt hi) (E.utility_nonneg i d)
      simp only [target, hz, zero_mul, hS.support i d (Or.inr hz), le_refl]
  have hfold (xs : List (Fin n)) (hnd : xs.Nodup) (T : RationalSearchState n m)
      (hsel : T.selected = S.selected) (hT : T.PreparedAmounts E q)
      (hTtle : ∀ i, T.amount i d ≤ target i)
      (hFrame : ∀ i ∈ xs, T.amount i = S.amount i) :
      let Z := xs.foldl move T
      Z.selected = S.selected ∧
      ∀ i ∈ xs, 0 < E.utility i d → rationalUnspent Z i = 0 ∧ Z.amount i d = target i ∧
        ∀ c ∈ S.selected.erase d, Z.amount i c ≤ E.utility i c * rate i := by
    induction xs generalizing T with
    | nil => exact ⟨hsel, by simp⟩
    | cons j xs ih =>
      let T' := move T j
      have hj := hFrame j List.mem_cons_self
      have hr : rationalTargetRate E T d j = rate j := by
        unfold rationalTargetRate
        rw [hsel, hj]
        rfl
      have hpres := rationalVoterTransfer_preserves hT (hsel.symm ▸ hd) j
      dsimp only at hpres
      rw [hr, hsel] at hpres
      have ⟨hT', _, hnew, hfull⟩ := hpres
      have ⟨hsel', hframe'⟩ := rationalVoterTransfer_frame E q (rate j) T d j
      have hnd' := List.nodup_cons.mp hnd
      have ht (i : Fin n) : T'.amount i d ≤ target i := by
        by_cases hi : i = j
        · subst i
          exact hnew
        · rw [hframe' i hi]
          exact hTtle i
      have hnxt (i : Fin n) (hi : i ∈ xs) : T'.amount i = S.amount i := by
        have hij : i ≠ j := fun h => hnd'.1 (h ▸ hi)
        exact (hframe' i hij).trans (hFrame i (List.mem_cons_of_mem _ hi))
      have havail : target j - T.amount j d ≤ q * (E.cost d : ℚ) - ∑ i, T.amount i d := by
        have hsum0 := sum_erase_add univ (fun i : Fin n => T.amount i d) (mem_univ j)
        have hsum1 := sum_erase_add univ target (mem_univ j)
        have hsumle : (∑ i ∈ (univ : Finset (Fin n)).erase j, T.amount i d) ≤
            ∑ i ∈ (univ : Finset (Fin n)).erase j, target i :=
          sum_le_sum (fun i _ => hTtle i)
        linarith only [hsum0, hsum1, hsumle, hfit]
      obtain ⟨hZ, hpost⟩ := ih hnd'.2 T' (hsel'.trans hsel) hT' ht hnxt
      dsimp only [List.foldl_cons]
      refine ⟨hZ, ?_⟩
      intro i hi hu
      rcases List.mem_cons.mp hi with hji | hi
      · subst i
        have hpostj := hfull havail hu
        have hsame : (xs.foldl move T').amount j = T'.amount j :=
          rationalVoterTransfers_frame E q d rate xs T' j hnd'.1
        have hres : rationalUnspent (xs.foldl move T') j = rationalUnspent T' j := by
          unfold rationalUnspent
          rw [hZ, hsel', hsel, hsame]
        change rationalUnspent (xs.foldl move T') j = 0 ∧
          (xs.foldl move T').amount j d = target j ∧
          ∀ c ∈ S.selected.erase d, (xs.foldl move T').amount j c ≤ E.utility j c * rate j
        rw [hres, hsame]
        exact hpostj
      · exact hpost i hi hu
  have hh := hfold (List.finRange n) (List.nodup_finRange n) S rfl hS hinit (fun _ _ => rfl)
  exact fun i hi => hh.2 i (List.mem_finRange i) hi

/-- The successful exit of preparation converts the actual returned amounts
to the mathematical deletion witness. -/
theorem preparedDeletion_of_finished_pass {E : RationalElection n m} {q δ : ℚ}
    {S U : RationalSearchState n m} (hS : S.Eligible E q) (hU : U.PreparedAmounts E q)
    (hsel : U.selected = S.selected) (hδ : 0 ≤ δ)
    (hload : ∀ i (σ : ℚ),
      (∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * σ)) ≤
        ∑ c ∈ S.selected, min (U.amount i c) (E.utility i c * σ))
    {d : Fin m} (hd : d ∈ U.selected) (hdone : (rationalPreparationPass E q δ d U).2 = true) :
    ∃ P : PreparedDeletion E q δ S,
      P.target = d ∧ P.amounts = (rationalPreparationPass E q δ d U).1.amount := by
  let Z := (rationalPreparationPass E q δ d U).1
  let target (i : Fin n) := E.utility i d * rationalTargetRate E U d i
  obtain ⟨hselZ, hZ, hZload⟩ := rationalPreparationPass_preserves (δ := δ) hU hd
  have hZsel : Z.selected = S.selected := hselZ.trans hsel
  have hload' (i : Fin n) (σ : ℚ) :
      (∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * σ)) ≤
        ∑ c ∈ S.selected, min (Z.amount i c) (E.utility i c * σ) := by
    apply (hload i σ).trans
    simpa only [hsel] using hZload i σ
  have hcap (c : Fin m) (hc : c ∈ S.selected) :
      (∑ i, Z.amount i c) ≤ q * (E.cost c : ℚ) := hZ.cap c (hZsel.symm ▸ hc)
  have ⟨hclip, hscore⟩ := rationalClip_of_larger_load hS Z.amount hZ.nonneg hcap hload'
  have hfull := rationalPreparationPass_full hU hd hδ hdone
  have hdone' : (∑ i, target i) ≤ q * (E.cost d : ℚ) - δ / 2 := of_decide_eq_true hdone
  have htarg := rationalPreparationPass_target_total E q δ U d hU.nonneg
    hU.unspent hd (fun i hi => hU.support i d (Or.inr hi)) (hU.cap d hd)
  have hD : (∑ i, Z.amount i d) + δ / 2 ≤ q * (E.cost d : ℚ) := by
    have hle : (∑ i, Z.amount i d) ≤ ∑ i, target i := htarg.trans_le (min_le_right _ _)
    linarith only [hle, hdone']
  have hrow (i : Fin n) : (∑ c ∈ S.selected, Z.amount i c) ≤ 1 := by
    rw [← hZsel]
    exact sub_nonneg.mp (hZ.unspent i)
  have hsup (i : Fin n) (c : Fin m)
      (hc : c ∉ S.selected ∨ E.utility i c = 0) : Z.amount i c = 0 := by
    apply hZ.support i c
    change c ∉ Z.selected ∨ E.utility i c = 0
    rw [hZsel]
    exact hc
  have htight (i : Fin n) (hi : 0 < E.utility i d) : (∑ c ∈ S.selected, Z.amount i c) = 1 := by
    have h := (hfull i hi).1
    change 1 - (∑ c ∈ Z.selected, Z.amount i c) = 0 at h
    rw [hZsel] at h
    linarith only [h]
  have hr (i : Fin n) (c : Fin m) (hc : c ∈ S.selected)
      (hi : 0 < E.utility i d) (hcu : 0 < E.utility i c) :
      Z.amount i c / E.utility i c ≤ Z.amount i d / E.utility i d := by
    by_cases hd' : c = d
    · subst c
      exact le_rfl
    · have h := hfull i hi
      have hm : c ∈ U.selected.erase d := mem_erase.mpr ⟨hd', hsel.symm ▸ hc⟩
      have hx := (div_le_iff₀ hcu).mpr (by simpa only [mul_comm] using h.2.2 c hm)
      have hy : Z.amount i d / E.utility i d = rationalTargetRate E U d i := by
        rw [h.2.1, mul_comm, mul_div_cancel_right₀ _ hi.ne']
      exact hx.trans_eq hy.symm
  exact ⟨⟨d, hsel ▸ hd, Z.amount, hZ.nonneg, hrow, hsup, hcap, hD, htight, hr, hclip, hscore⟩,
    rfl, rfl⟩

/-- The finite preparation potential across all voter rows. -/
def RationalSearchState.transferGamma (E : RationalElection n m) (M : ℕ)
    (S : RationalSearchState n m) : ℚ :=
  ∑ i, transferGammaRow S.selected (E.utility i) (S.amount i) M

theorem RationalSearchState.transferGamma_bounds {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m} (hS : S.PreparedAmounts E q) (M : ℕ) :
    0 ≤ S.transferGamma E M ∧ S.transferGamma E M ≤ (n : ℚ) * m * M := by
  have hB (i : Fin n) := transferGammaRow_bounds S.selected (E.utility i) (S.amount i) M
    (fun c _ => E.utility_nonneg i c) (fun c _ => hS.nonneg i c) (sub_nonneg.mp (hS.unspent i))
  refine ⟨sum_nonneg (fun i _ => (hB i).1), ?_⟩
  have hm : (S.selected.card : ℚ) ≤ m := by exact_mod_cast (show S.selected.card ≤ m by simpa using card_le_univ S.selected)
  calc
    _ ≤ ∑ _i : Fin n, (m : ℚ) * M := sum_le_sum (fun i _ =>
      (hB i).2.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)))
    _ = _ := by simp [mul_assoc]

/-- The executed transfer at a voter's own target pays for its target-column
increase by the global finite potential, up to one grid point. -/
theorem rationalVoterTransfer_gamma {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m} (hS : S.PreparedAmounts E q) {d : Fin m}
    (hd : d ∈ S.selected) (i : Fin n) (M : ℕ) (hM : 0 < M) :
    let h := rationalTargetRate E S d i
    let T := rationalVoterTransfer E q d h S i
    (∑ j, T.amount j d) - (∑ j, S.amount j d) - 1 / (M : ℚ) ≤
      S.transferGamma E M - T.transferGamma E M := by
  let h := rationalTargetRate E S d i
  let T := rationalVoterTransfer E q d h S i
  have ⟨hsel, hframe⟩ := rationalVoterTransfer_frame E q h S d i
  change (∑ j, T.amount j d) - (∑ j, S.amount j d) - 1/(M : ℚ) ≤
    S.transferGamma E M - T.transferGamma E M
  by_cases hdi : 0 < E.utility i d
  · obtain ⟨hroom, hcapacity⟩ := rationalTargetRate_capacity E hd i hdi (hS.nonneg i) (hS.unspent i)
    have hh : 0 ≤ h :=
      nonneg_of_mul_nonneg_right ((hS.nonneg i d).trans hroom) hdi
    have ⟨hn, hr, hlower, _, he, _, hspent, _⟩ :=
      rationalVoterTransfer_row E q h S hd i hdi hh (hS.nonneg i) (hS.unspent i) hroom hcapacity.le
    have hraise : S.amount i d ≤ T.amount i d := by
      rw [he]
      exact le_add_of_nonneg_right (le_min (le_max_left _ _) (sub_nonneg.mpr hroom))
    have htop : T.amount i d ≤ E.utility i d * h := by
      rw [he]
      have he' := min_le_right (max 0 (q * (E.cost d : ℚ) - ∑ j, S.amount j d))
        (E.utility i d * h - S.amount i d)
      linarith only [he']
    have hunit : T.amount i d ≤ 1 := by
      have hdt : d ∈ T.selected := hsel.symm ▸ hd
      have hTotal : (∑ c ∈ T.selected, T.amount i c) ≤ 1 := sub_nonneg.mp hr
      exact (single_le_sum (fun c _ => hn c) hdt).trans hTotal
    have hsrc (c : Fin m) (hc : c ∈ S.selected.erase d) :
        T.amount i c ≤ S.amount i c ∧ (T.amount i c < S.amount i c → E.utility i c * h ≤ T.amount i c) :=
      ⟨hlower c (mem_erase.mp hc).1, rationalVoterTransfer_source_threshold E q h S i hdi hc⟩
    have hG := transferGammaRow_gain hd hdi M hM (fun c _ => E.utility_nonneg i c)
      (hS.nonneg i d) hraise hunit htop hsrc hspent
    have hcost : (∑ j, T.amount j d) - (∑ j, S.amount j d) = T.amount i d - S.amount i d := by
      rw [← sum_sub_distrib, sum_eq_single i]
      · intro j _ hj
        rw [hframe j hj, sub_self]
      · simp
    unfold RationalSearchState.transferGamma
    have hsame : (∑ j, transferGammaRow S.selected (E.utility j) (S.amount j) M) -
        (∑ j, transferGammaRow T.selected (E.utility j) (T.amount j) M) =
        transferGammaRow S.selected (E.utility i) (S.amount i) M -
          transferGammaRow S.selected (E.utility i) (T.amount i) M := by
      rw [hsel, ← sum_sub_distrib, sum_eq_single i]
      · intro j _ hj
        rw [hframe j hj, sub_self]
      · simp
    rw [hcost, hsame]
    exact hG
  · have hSame : T = S := by simp only [T, rationalVoterTransfer, if_neg hdi]
    rw [hSame, sub_self, sub_self]
    exact sub_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg _))

/-- A whole executable pass improves the finite potential by its column
increase up to n/M. -/
theorem rationalPreparationPass_gamma {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (hS : S.PreparedAmounts E q) {d : Fin m}
    (hd : d ∈ S.selected) (M : ℕ) (hM : 0 < M) :
    let T := (rationalPreparationPass E q δ d S).1
    (∑ j, T.amount j d) - (∑ j, S.amount j d) - (n : ℚ) / M ≤
      S.transferGamma E M - T.transferGamma E M := by
  let rate := rationalTargetRate E S d
  let move (T : RationalSearchState n m) (i : Fin n) := rationalVoterTransfer E q d (rate i) T i
  have hfold (xs : List (Fin n)) (hnd : xs.Nodup) (T : RationalSearchState n m)
      (hsel : T.selected = S.selected) (hT : T.PreparedAmounts E q)
      (hframe : ∀ i ∈ xs, T.amount i = S.amount i) :
      let Z := xs.foldl move T
      (∑ j, Z.amount j d) - (∑ j, T.amount j d) - (xs.length : ℚ) / M ≤
        T.transferGamma E M - Z.transferGamma E M := by
    induction xs generalizing T with
    | nil => simp
    | cons i xs ih =>
      let T' := move T i
      have hx := hframe i List.mem_cons_self
      have hRate : rationalTargetRate E T d i = rate i := by
        unfold rationalTargetRate
        rw [hsel, hx]
        rfl
      have hdT : d ∈ T.selected := hsel.symm ▸ hd
      have hγ := rationalVoterTransfer_gamma hT hdT i M hM
      dsimp only at hγ
      rw [hRate] at hγ
      have hpres := rationalVoterTransfer_preserves hT hdT i
      dsimp only at hpres
      rw [hRate] at hpres
      have ⟨hsel', hframe'⟩ := rationalVoterTransfer_frame E q (rate i) T d i
      have hnd' := List.nodup_cons.mp hnd
      have hnxt (j : Fin n) (hj : j ∈ xs) : T'.amount j = S.amount j :=
        (hframe' j (fun h => hnd'.1 (h ▸ hj))).trans (hframe j (List.mem_cons_of_mem _ hj))
      have htail := ih hnd'.2 T' (hsel'.trans hsel) hpres.1 hnxt
      dsimp only at htail
      dsimp only [List.foldl_cons, List.length_cons]
      rw [Nat.cast_add, Nat.cast_one, add_div]
      change (∑ j, T'.amount j d) - (∑ j, T.amount j d) - 1 / (M : ℚ) ≤
        T.transferGamma E M - T'.transferGamma E M at hγ
      linarith only [hγ, htail]
  let Z := (List.finRange n).foldl move S
  change (∑ j, Z.amount j d) - (∑ j, S.amount j d) - (n : ℚ) / M ≤
    S.transferGamma E M - Z.transferGamma E M
  simpa only [List.length_finRange] using
    hfold (List.finRange n) (List.nodup_finRange n) S rfl hS (fun _ _ => rfl)

/-- The fuelled preparation returns an actual deletion witness once the fuel
strictly exceeds the finite potential divided by the per-pass decrease. -/
theorem prepareDeletion_run {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (hS : S.Eligible E q) (hδ : 0 < δ)
    (hgap : (n : ℚ) < S.capCost E q)
    (hmargin : (n : ℚ) + (S.selected.card : ℚ) * δ ≤ S.capCost E q)
    (M : ℕ) (hM : (4 * n : ℚ) ≤ δ * (M : ℚ))
    (fuel : ℕ) (hfuel : S.transferGamma E M < (fuel : ℚ) * (δ / 4)) :
    ∃ P : PreparedDeletion E q δ S, rationalPrepare E q δ fuel S =
      some (P.target, ⟨S.selected, P.amounts⟩) := by
  have hM0 : 0 < M := by
    by_contra! hm
    have he : M = 0 := Nat.eq_zero_of_le_zero hm
    rw [he, Nat.cast_zero, mul_zero] at hM
    have hn : (0 : ℚ) < n := by exact_mod_cast E.voters_pos
    linarith only [hM, hn]
  have hmQ : (0 : ℚ) < M := by exact_mod_cast hM0
  have herror : (n : ℚ) / M ≤ δ / 4 := by
    rw [div_le_div_iff₀ hmQ (by norm_num : (0 : ℚ) < 4)]
    linarith only [hM]
  have hW : S.selected.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    have h0 := hgap
    simp only [RationalSearchState.capCost, he, sum_empty] at h0
    exact (not_lt_of_ge (Nat.cast_nonneg _)) h0
  have hloop (fuel : ℕ) (U : RationalSearchState n m)
      (hU : U.PreparedAmounts E q) (hsel : U.selected = S.selected)
      (hload : ∀ i (σ : ℚ),
        (∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * σ)) ≤
          ∑ c ∈ S.selected, min (U.amount i c) (E.utility i c * σ))
      (hFuel : U.transferGamma E M < (fuel : ℚ) * (δ / 4)) :
      ∃ P : PreparedDeletion E q δ S, rationalPrepare E q δ fuel U =
        some (P.target, ⟨S.selected, P.amounts⟩) := by
    induction fuel generalizing U with
    | zero =>
      have hz := (RationalSearchState.transferGamma_bounds hU M).1
      simp only [Nat.cast_zero, zero_mul] at hFuel
      exact (not_lt_of_ge hz hFuel).elim
    | succ fuel ih =>
      have hW' : U.selected.Nonempty := hsel.symm ▸ hW
      have hmargin' : (n : ℚ) + (U.selected.card : ℚ) * δ ≤
          ∑ c ∈ U.selected, q * (E.cost c : ℚ) := by
        rw [hsel]
        exact hmargin
      obtain ⟨d, hd, hselect, hdef⟩ := mostUnderfunded_margin E q δ U hW' hU.unspent hmargin'
      let Z := (rationalPreparationPass E q δ d U).1
      let done := (rationalPreparationPass E q δ d U).2
      have hprepare : rationalPrepare E q δ (fuel + 1) U =
          if done then some (d, Z) else rationalPrepare E q δ fuel Z := by
        rw [rationalPrepare, hselect]
        rfl
      rw [hprepare]
      cases hdone : done with
      | true =>
        have hdone' : (rationalPreparationPass E q δ d U).2 = true := hdone
        obtain ⟨P, htarget, hamt⟩ :=
          preparedDeletion_of_finished_pass hS hU hsel hδ.le hload hd hdone'
        have hselZ := (rationalPreparationPass_preserves (δ := δ) hU hd).1.trans hsel
        have heq : Z = ⟨S.selected, P.amounts⟩ := calc
          Z = ⟨Z.selected, Z.amount⟩ := by cases Z; rfl
          _ = _ := congrArg₂ RationalSearchState.mk hselZ hamt.symm
        exact ⟨P, by simp [htarget, heq]⟩
      | false =>
        have hdone' : (rationalPreparationPass E q δ d U).2 = false := hdone
        let target (i : Fin n) := E.utility i d * rationalTargetRate E U d i
        have hnogap : ¬ ((∑ i, target i) ≤ q * (E.cost d : ℚ) - δ / 2) := of_decide_eq_false hdone'
        have htarget := rationalPreparationPass_target_total E q δ U d hU.nonneg
          hU.unspent hd (fun i hi => hU.support i d (Or.inr hi)) (hU.cap d hd)
        have hafter : q * (E.cost d : ℚ) - δ / 2 ≤ ∑ j, Z.amount j d := by
          have htarget' : (∑ j, Z.amount j d) =
              min (q * (E.cost d : ℚ)) (∑ j, target j) := htarget
          rw [htarget']
          exact le_min (sub_le_self _ (div_nonneg hδ.le (by norm_num)))
            (le_of_lt (lt_of_not_ge hnogap))
        have hΔ : δ / 2 ≤ (∑ j, Z.amount j d) - (∑ j, U.amount j d) := by
          linarith only [hdef, hafter]
        have hγ := rationalPreparationPass_gamma (δ := δ) hU hd M hM0
        change (∑ j, Z.amount j d) - (∑ j, U.amount j d) - (n : ℚ) / M ≤
          U.transferGamma E M - Z.transferGamma E M at hγ
        have hFuel' : Z.transferGamma E M < (fuel : ℚ) * (δ / 4) := by
          change U.transferGamma E M < ((fuel + 1 : ℕ) : ℚ) * (δ / 4) at hFuel
          push_cast at hFuel
          linarith only [hΔ, hγ, hFuel, herror]
        obtain ⟨hselZ, hZ, hloadZ⟩ := rationalPreparationPass_preserves (δ := δ) hU hd
        have hload' (i : Fin n) (σ : ℚ) :
            (∑ c ∈ S.selected, min (S.amount i c) (E.utility i c * σ)) ≤
              ∑ c ∈ S.selected, min (Z.amount i c) (E.utility i c * σ) := by
          apply (hload i σ).trans
          simpa only [hsel] using hloadZ i σ
        exact ih Z hZ (hselZ.trans hsel) hload' hFuel'
  exact hloop fuel S hS.preparedAmounts rfl (fun _ _ => le_rfl) hfuel

theorem prepareDeletion_progress {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (hS : S.Eligible E q) (hδ : 0 < δ)
    (hgap : (n : ℚ) < S.capCost E q)
    (hmargin : (n : ℚ) + (S.selected.card : ℚ) * δ ≤ S.capCost E q)
    (M : ℕ) (hM : (4 * n : ℚ) ≤ δ * (M : ℚ)) :
    Nonempty (PreparedDeletion E q δ S) := by
  obtain ⟨fuel, hf⟩ := exists_nat_gt (S.transferGamma E M / (δ / 4))
  have hf' : S.transferGamma E M < (fuel : ℚ) * (δ / 4) :=
    (div_lt_iff₀ (div_pos hδ (by norm_num))).mp hf
  obtain ⟨P, _⟩ := prepareDeletion_run hS hδ hgap hmargin M hM fuel hf'
  exact ⟨P⟩

/-- The actual grid deletion preserves eligibility and gains at least 3δ/8. -/
theorem gridRemoval_progress_run {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (hprep : PreparedDeletion E q δ S)
    (hδ : 0 < δ) (J : ℕ) (hJ : ((8 * n * m : ℕ) : ℚ) ≤ δ * (J : ℚ)) :
    let T := rationalRemoveOnGrid E q hprep.target J ⟨S.selected, hprep.amounts⟩
    T.Eligible E q ∧ S.selected.erase hprep.target ⊆ T.selected ∧
      hprep.target ∉ T.selected ∧
      (∀ c ∈ T.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
      S.score E q + 3 * (δ : ℝ) / 8 ≤ T.score E q := by
  let d := hprep.target
  let U : RationalSearchState n m := ⟨S.selected.erase d, fun i c =>
    if c = d then 0 else hprep.amounts i c⟩
  let move (current : RationalSearchState n m) (j : ℕ) :=
    rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m current
  let Z := (List.range J).foldl move U
  let T := rationalClip E Z
  have hJpos : 0 < J := by
    by_contra! h
    have hJ0 : J = 0 := Nat.eq_zero_of_le_zero h
    rw [hJ0, Nat.cast_zero, mul_zero] at hJ
    have hpositive : 0 < 8 * n * m := Nat.mul_pos (Nat.mul_pos (by decide) E.voters_pos) E.candidates_pos
    have h : (0 : ℚ) < ((8 * n * m : ℕ) : ℚ) := by exact_mod_cast hpositive
    exact (not_lt_of_ge hJ) h
  have ⟨hU, hSscore⟩ := rationalGridOrigin hprep hδ.le
  have ⟨hZ, hsub, hnew, hscore⟩ := rationalGridScan_valid J hJpos U hU
  obtain ⟨hT, hTscore⟩ := rationalClip_of_valid_grid_end E q d Z hZ
  change T.Eligible E q ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨hT, hsub, hZ.removed, ?_, ?_⟩
  · intro c hc
    have ⟨hcT, hcS⟩ := mem_sdiff.mp hc
    have hU : c ∉ U.selected := fun h => hcS (mem_of_mem_erase h)
    exact hnew c (mem_sdiff.mpr ⟨hcT, hU⟩)
  · have hcard (x : RationalSearchState n m) : (x.selected.card : ℝ) ≤ m := by
      exact_mod_cast (show x.selected.card ≤ m by simpa using card_le_univ x.selected)
    have hcard' : (Z.selected.card : ℝ) - (U.selected.card : ℝ) ≤ m :=
      (sub_le_self _ (Nat.cast_nonneg _)).trans (hcard Z)
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJpos
    have hJreal : 8 * (n : ℝ) * (m : ℝ) ≤ (δ : ℝ) * (J : ℝ) := by exact_mod_cast hJ
    have hquarter : (n : ℝ) / J * (m : ℝ) ≤ (δ : ℝ) / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hJr (by norm_num : (0 : ℝ) < 8)]
      linarith only [hJreal]
    have herror := (mul_le_mul_of_nonneg_left hcard'
      (div_nonneg (Nat.cast_nonneg _) hJr.le)).trans hquarter
    change S.score E q + (δ : ℝ) / 2 ≤ rationalMovingTerminalScore E q d U at hSscore
    change rationalMovingTerminalScore E q d U - (n : ℝ) / J *
      ((Z.selected.card : ℝ) - (U.selected.card : ℝ)) ≤ rationalMovingTerminalScore E q d Z at hscore
    change S.score E q + 3 * (δ : ℝ) / 8 ≤ T.score E q
    rw [hTscore]
    linarith only [hSscore, hscore, herror]

theorem gridRemoval_progress {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (hprep : PreparedDeletion E q δ S)
    (hδ : 0 < δ) (J : ℕ) (hJ : ((8 * n * m : ℕ) : ℚ) ≤ δ * (J : ℚ)) :
    ∃ S' : RationalSearchState n m, S'.Eligible E q ∧
      S.selected.erase hprep.target ⊆ S'.selected ∧ hprep.target ∉ S'.selected ∧
      (∀ c ∈ S'.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
      S.score E q + (3 * δ / 8 : ℚ) ≤ S'.score E q := by
  let T := rationalRemoveOnGrid E q hprep.target J ⟨S.selected, hprep.amounts⟩
  have h := gridRemoval_progress_run hprep hδ J hJ
  exact ⟨T, by simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using h⟩


end AdditamentPB
