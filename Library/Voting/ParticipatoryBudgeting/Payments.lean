import Voting.ParticipatoryBudgeting.Core

/-! Reserve-based payment systems and their fractional Hare certificates. -/

namespace AdditamentPB

open Finset

variable {n m : ℕ} {E : Election n m} {q : ℝ} {W : Finset (Fin m)}
  {t κ : Fin n → ℝ}

/-- Each voter spends one unit across the committee and a positive-size reserve. -/
structure PaymentSystem (E : Election n m) (q : ℝ) (W : Finset (Fin m))
    (t : Fin n → ℝ) where
  payment : Fin n → Fin m → ℝ
  reserve : Fin n → ℝ
  reserveSize_pos : ∀ i, 0 < t i
  payment_nonneg : ∀ i c, 0 ≤ payment i c
  payment_outside : ∀ i c, c ∉ W → payment i c = 0
  reserve_nonneg : ∀ i, 0 ≤ reserve i
  budget : ∀ i, reserve i + ∑ c ∈ W, payment i c = 1
  cap : ∀ c ∈ W, ∑ i, payment i c ≤ q * E.cost c
  payment_le : ∀ i c, c ∈ W → payment i c ≤ (reserve i / t i) * E.utility i c

namespace PaymentSystem

noncomputable def rate (P : PaymentSystem E q W t) (i : Fin n) : ℝ :=
  P.reserve i / t i

noncomputable def offer (P : PaymentSystem E q W t) (κ : Fin n → ℝ)
    (i : Fin n) (c : Fin m) : ℝ :=
  κ i * P.rate i * E.utility i c

def Stable (P : PaymentSystem E q W t) (κ : Fin n → ℝ) : Prop :=
  ∀ c ∉ W, ∑ i, P.offer κ i c < q * E.cost c

def WeaklyStable (P : PaymentSystem E q W t) (κ : Fin n → ℝ) : Prop :=
  ∀ c ∉ W, ∑ i, P.offer κ i c ≤ q * E.cost c

theorem rate_lower (P : PaymentSystem E q W t) (i : Fin n) :
    0 < 1 / (t i + E.value i W) ∧ 1 / (t i + E.value i W) ≤ P.rate i := by
  have hvalue : 0 ≤ E.value i W := sum_nonneg (fun c _ => E.utility_nonneg i c)
  have hden : 0 < t i + E.value i W := add_pos_of_pos_of_nonneg (P.reserveSize_pos i) hvalue
  have hreserve : P.rate i * t i = P.reserve i :=
    div_mul_cancel₀ _ (P.reserveSize_pos i).ne'
  have hpay : (∑ c ∈ W, P.payment i c) ≤ P.rate i * E.value i W := by
    rw [show E.value i W = ∑ c ∈ W, E.utility i c from rfl, mul_sum]
    exact sum_le_sum (P.payment_le i)
  refine ⟨one_div_pos.mpr hden, (div_le_iff₀ hden).mpr ?_⟩
  calc
    1 = P.reserve i + ∑ c ∈ W, P.payment i c := (P.budget i).symm
    _ ≤ P.rate i * t i + P.rate i * E.value i W := by linarith
    _ = P.rate i * (t i + E.value i W) := (mul_add ..).symm

/-- All voters retain their whole unit of money in reserve. -/
noncomputable def zero (hq : 0 ≤ q) (ht : ∀ i, 0 < t i) : PaymentSystem E q W t where
  payment _ _ := 0
  reserve _ := 1
  reserveSize_pos := ht
  payment_nonneg _ _ := le_rfl
  payment_outside _ _ _ := rfl
  reserve_nonneg _ := zero_le_one
  budget _ := by simp
  cap c _ := by simpa using mul_nonneg hq (E.cost_pos c).le
  payment_le i c _ := mul_nonneg (one_div_pos.mpr (ht i)).le (E.utility_nonneg i c)

end PaymentSystem

/-- The reserve determined by a matrix of voter payments. -/
noncomputable def paymentReserve (W : Finset (Fin m)) (p : Fin n → Fin m → ℝ) (i : Fin n) :
    ℝ :=
  1 - ∑ c ∈ W, p i c

/-- The payment vectors admitting a valid reserve-based payment system. -/
def paymentDomain (E : Election n m) (q : ℝ) (W : Finset (Fin m)) (t : Fin n → ℝ) :
    Set (Fin n → Fin m → ℝ) :=
  {p | (∀ i c, 0 ≤ p i c) ∧
    (∀ i c, c ∉ W → p i c = 0) ∧
    (∀ i, 0 ≤ paymentReserve W p i) ∧
    (∀ c ∈ W, ∑ i, p i c ≤ q * E.cost c) ∧
    ∀ i c, c ∈ W → p i c ≤ (paymentReserve W p i / t i) * E.utility i c}

namespace PaymentSystem

theorem reserve_eq_paymentReserve (P : PaymentSystem E q W t) (i : Fin n) :
    P.reserve i = paymentReserve W P.payment i := by
  unfold paymentReserve
  linarith [P.budget i]

theorem payment_mem_domain (P : PaymentSystem E q W t) :
    P.payment ∈ paymentDomain E q W t := by
  refine ⟨P.payment_nonneg, P.payment_outside, ?_, P.cap, ?_⟩
  · intro i
    rw [← P.reserve_eq_paymentReserve i]
    exact P.reserve_nonneg i
  · intro i c hc
    rw [← P.reserve_eq_paymentReserve i]
    exact P.payment_le i c hc

noncomputable def ofPaymentDomain {p : Fin n → Fin m → ℝ}
    (ht : ∀ i, 0 < t i) (hp : p ∈ paymentDomain E q W t) :
    PaymentSystem E q W t where
  payment := p
  reserve := paymentReserve W p
  reserveSize_pos := ht
  payment_nonneg := hp.1
  payment_outside := hp.2.1
  reserve_nonneg := hp.2.2.1
  budget i := by simp [paymentReserve]
  cap := hp.2.2.2.1
  payment_le := hp.2.2.2.2

end PaymentSystem

theorem continuous_paymentReserve (W : Finset (Fin m)) (i : Fin n) :
    Continuous (fun p : Fin n → Fin m → ℝ => paymentReserve W p i) := by
  exact continuous_const.sub
    (continuous_finsetSum _ (fun c _ => (continuous_apply c).comp (continuous_apply i)))

theorem isCompact_paymentDomain : IsCompact (paymentDomain E q W t) := by
  have hentry (i : Fin n) (c : Fin m) : Continuous (fun p : Fin n → Fin m → ℝ => p i c) :=
    (continuous_apply c).comp (continuous_apply i)
  have hclosed : IsClosed (paymentDomain E q W t) := by
    simp only [paymentDomain, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter (fun i => isClosed_iInter (fun c =>
      isClosed_le continuous_const (hentry i c)))) ?_
    refine IsClosed.inter (isClosed_iInter (fun i => isClosed_iInter (fun c =>
      isClosed_iInter (fun _ => isClosed_eq (hentry i c) continuous_const)))) ?_
    refine IsClosed.inter (isClosed_iInter (fun i =>
      isClosed_le continuous_const (continuous_paymentReserve W i))) ?_
    refine IsClosed.inter (isClosed_iInter (fun c => isClosed_iInter (fun _ =>
      isClosed_le (continuous_finsetSum _ (fun i _ => hentry i c)) continuous_const))) ?_
    exact isClosed_iInter (fun i => isClosed_iInter (fun c => isClosed_iInter (fun _ =>
      isClosed_le (hentry i c) (((continuous_paymentReserve W i).div_const
        (t i)).mul continuous_const))))
  let row : Set (Fin m → ℝ) := {v | ∀ c, v c ∈ Set.Icc 0 1}
  let box : Set (Fin n → Fin m → ℝ) := {p | ∀ i, p i ∈ row}
  have hrow : IsCompact row := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hbox : IsCompact box := isCompact_pi_infinite (fun _ => hrow)
  refine hbox.of_isClosed_subset hclosed ?_
  intro p hp i c
  refine ⟨hp.1 i c, ?_⟩
  by_cases hc : c ∈ W
  · have hsum : p i c ≤ ∑ d ∈ W, p i d := single_le_sum (fun d _ => hp.1 i d) hc
    have hreserve := hp.2.2.1 i
    unfold paymentReserve at hreserve
    linarith
  · rw [hp.2.1 i c hc]
    exact zero_le_one

/-- If all proposed amounts outside the committee with positive utility vanish, a voter
cannot strictly improve on her incumbent utility. -/
theorem deviationValue_le_of_no_outside_gain (D : Deviation n m) (i : Fin n)
    (hzero : ∀ c ∉ W, D.z c * E.utility i c = 0) :
    E.deviationValue W D i ≤ E.value i W * D.y i := by
  classical
  change (∑ c, (if c ∈ W then min (D.y i) (D.z c) else D.z c) * E.utility i c) ≤
    (∑ c ∈ W, E.utility i c) * D.y i
  rw [sum_mul, ← sum_subset (subset_univ W) (f := fun c =>
    (if c ∈ W then min (D.y i) (D.z c) else D.z c) * E.utility i c)
    (fun c _ hc => by simp [hc, hzero c hc])]
  apply sum_le_sum
  intro c hc
  simp only [hc, ite_true]
  rw [mul_comm (E.utility i c)]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (E.utility_nonneg i c)

/-- The common, weak affordability inequality suffices at any cost rate with strict outsider
offers. Feasibility is unnecessary for this inequality itself. -/
theorem payment_certificate (P : PaymentSystem E q W t) (hstable : P.Stable κ)
    (hκ : ∀ i, 1 ≤ κ i) (D : Deviation n m)
    (hD : q * E.deviationCost D ≤ ∑ i, D.y i) :
    ∃ i, 0 < D.y i ∧
      E.deviationValue W D i < (E.value i W + t i / κ i) * D.y i := by
  classical
  by_contra! hall
  let willingness : Fin n → Fin m → ℝ :=
    fun i c => if c ∈ W then P.payment i c else P.offer κ i c
  have hκpos (i) : 0 < κ i := zero_lt_one.trans_le (hκ i)
  have hr (i) : 0 ≤ P.rate i := div_nonneg (P.reserve_nonneg i) (P.reserveSize_pos i).le
  have hwillingness (i c) : 0 ≤ willingness i c := by
    by_cases hc : c ∈ W
    · simpa [willingness, hc] using P.payment_nonneg i c
    · simp [willingness, hc, PaymentSystem.offer,
        mul_nonneg (mul_nonneg (hκpos i).le (hr i)) (E.utility_nonneg i c)]
  have hout : ∃ c ∉ W, 0 < D.z c := by
    by_contra! hzero
    obtain ⟨i, hi⟩ := D.participant
    have hlow := hall i hi
    have hhigh := deviationValue_le_of_no_outside_gain (E := E) (W := W) D i
      (fun c hc => by rw [le_antisymm (hzero c hc) (D.z_nonneg c), zero_mul])
    have hd := mul_pos (div_pos (P.reserveSize_pos i) (hκpos i)) hi
    linarith [add_mul (E.value i W) (t i / κ i) (D.y i)]
  have hcharge (i : Fin n) : D.y i ≤ ∑ c, willingness i c * D.z c := by
    by_cases hpos : 0 < D.y i
    · let k := κ i * P.rate i
      let obtained := fun c => (if c ∈ W then min (D.y i) (D.z c) else D.z c) *
        E.utility i c
      let incumbent := fun c => if c ∈ W then D.y i * E.utility i c else 0
      have hk : 0 ≤ k := mul_nonneg (hκpos i).le (hr i)
      have hp_le (c : Fin m) (hc : c ∈ W) : P.payment i c ≤ k * E.utility i c := by
        calc
          P.payment i c ≤ P.rate i * E.utility i c := P.payment_le i c hc
          _ ≤ k * E.utility i c :=
            mul_le_mul_of_nonneg_right
              (by simpa [k] using mul_le_mul_of_nonneg_right (hκ i) (hr i))
              (E.utility_nonneg i c)
      have hterms (c : Fin m) :
          P.payment i c * D.y i + k * (obtained c - incumbent c) ≤
            willingness i c * D.z c := by
        by_cases hc : c ∈ W
        · let a := min (D.y i) (D.z c)
          have h₁ := mul_le_mul_of_nonneg_left (min_le_right (D.y i) (D.z c))
            (P.payment_nonneg i c)
          have h₂ := mul_le_mul_of_nonneg_right (hp_le c hc)
            (sub_nonneg.mpr (min_le_left (D.y i) (D.z c)))
          simp only [obtained, incumbent, willingness, hc, ite_true]
          nlinarith only [h₁, h₂]
        · simp [obtained, incumbent, willingness, hc, P.payment_outside i c hc,
            k, PaymentSystem.offer, mul_left_comm, mul_comm]
      have hsum := sum_le_sum (s := (univ : Finset (Fin m))) (fun c _ => hterms c)
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib] at hsum
      have hp_total : (∑ c, P.payment i c) = 1 - P.reserve i := by
        rw [← sum_subset (subset_univ W) (fun c _ hc => P.payment_outside i c hc)]
        linarith [P.budget i]
      have hincumbent : (∑ c, incumbent c) = E.value i W * D.y i := by
        rw [← sum_subset (subset_univ W) (fun c _ hc => by simp [incumbent, hc])]
        change (∑ c ∈ W, incumbent c) = (∑ c ∈ W, E.utility i c) * D.y i
        rw [sum_mul]
        exact sum_congr rfl (fun c hc => by simp [incumbent, hc, mul_comm])
      rw [hp_total, hincumbent] at hsum
      change (1 - P.reserve i) * D.y i + k *
        (E.deviationValue W D i - E.value i W * D.y i) ≤ _ at hsum
      have hbonus : t i / κ i * D.y i ≤
          E.deviationValue W D i - E.value i W * D.y i := by
        linarith [hall i hpos, add_mul (E.value i W) (t i / κ i) (D.y i)]
      have hmul := mul_le_mul_of_nonneg_left hbonus hk
      have hbudget : k * (t i / κ i * D.y i) = P.reserve i * D.y i := by
        simp only [k, PaymentSystem.rate]
        field_simp [(hκpos i).ne', (P.reserveSize_pos i).ne']
      rw [hbudget] at hmul
      linarith [sub_mul 1 (P.reserve i) (D.y i)]
    · rw [le_antisymm (le_of_not_gt hpos) (D.y_nonneg i)]
      exact sum_nonneg (fun c _ => mul_nonneg (hwillingness i c) (D.z_nonneg c))
  have hcost (c : Fin m) : (∑ i, willingness i c) ≤ q * E.cost c := by
    by_cases hc : c ∈ W
    · simpa [willingness, hc] using P.cap c hc
    · simpa [willingness, hc] using (hstable c hc).le
  obtain ⟨c, hc, hzc⟩ := hout
  have htotal : (∑ d, (∑ i, willingness i d) * D.z d) <
      ∑ d, (q * E.cost d) * D.z d := by
    refine sum_lt_sum (fun d _ => mul_le_mul_of_nonneg_right (hcost d) (D.z_nonneg d))
      ⟨c, mem_univ c, mul_lt_mul_of_pos_right ?_ hzc⟩
    simpa [willingness, hc] using hstable c hc
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hcharge i)
  rw [sum_comm] at hsum
  simp_rw [← sum_mul] at hsum
  have hfac : (∑ d, (q * E.cost d) * D.z d) = q * E.deviationCost D := by
    simp only [Election.deviationCost, mul_sum, mul_assoc]
  exact (not_lt_of_ge hsum) ((htotal.trans_le (hfac.trans_le hD)))

namespace Election

def IsPhantom (E : Election n m) (φ : ℝ) : Prop :=
  0 < φ ∧ ∀ i c, 0 < E.utility i c → φ < E.utility i c

noncomputable def phantomReserve (E : Election n m) (φ : ℝ)
    (W : Finset (Fin m)) (i : Fin n) : ℝ :=
  max (E.favorite i W) φ

theorem exists_phantom (E : Election n m) : ∃ φ, E.IsPhantom φ := by
  classical
  let positive := ((univ : Finset (Fin n × Fin m)).image
    (fun ic => E.utility ic.1 ic.2)).filter (fun x => 0 < x)
  let endpoints := insert 1 positive
  have hne : endpoints.Nonempty := insert_nonempty _ _
  let t := endpoints.min' hne
  have ht : 0 < t := by
    have hm := endpoints.min'_mem hne
    rcases mem_insert.mp hm with h | h
    · change 0 < endpoints.min' hne
      rw [h]
      exact zero_lt_one
    · exact (mem_filter.mp h).2
  refine ⟨t / 2, by positivity, ?_⟩
  intro i c hc
  have hm : E.utility i c ∈ endpoints :=
    mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨(i, c), mem_univ _, rfl⟩, hc⟩)
  exact (half_lt_self ht).trans_le (min'_le _ _ hm)

end Election

/-- Stable favorite-utility reserves rule out exact fractional objections at any weak rate. -/
theorem exact_payment_no_block {φ : ℝ} (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hstable : P.Stable (fun _ => 1))
    (D : Deviation n m) (hD : q * E.deviationCost D ≤ ∑ i, D.y i) :
    ¬ E.blocks W D (fun i => E.favorite i W) 1 := by
  intro hb
  obtain ⟨i, hi, hlt⟩ := payment_certificate P hstable (fun _ => le_rfl) D hD
  have hout : ∃ c ∉ W, 0 < E.utility i c := by
    by_contra! hzero
    have hle := deviationValue_le_of_no_outside_gain (E := E) (W := W) D i (fun c hc => by
      rw [le_antisymm (hzero c hc) (E.utility_nonneg i c), mul_zero])
    exact (not_lt_of_ge hle) (hb i hi).1
  obtain ⟨c, hc, hu⟩ := hout
  have hf : E.utility i c ≤ E.favorite i W := by
    unfold Election.favorite Election.favoriteIn
    exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨c, by simp [hc], rfl⟩))
  have hmax : E.phantomReserve φ W i = E.favorite i W :=
    max_eq_left ((hφ.2 i c hu).le.trans hf)
  rw [hmax, div_one] at hlt
  exact (not_le_of_gt hlt) (by simpa only [one_mul] using (hb i hi).2)

theorem exact_payment_certificate {φ : ℝ} (hφ : E.IsPhantom φ) (hW : E.feasible W)
    (P : PaymentSystem E (E.rate .hare) W (E.phantomReserve φ W))
    (hstable : P.Stable (fun _ => 1)) : E.additamentCorePlus .hare 1 W :=
  ⟨hW, fun D hD => exact_payment_no_block hφ P hstable D hD⟩

end AdditamentPB
