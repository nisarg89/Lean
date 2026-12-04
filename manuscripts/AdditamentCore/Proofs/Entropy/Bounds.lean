import Voting.ParticipatoryBudgeting.HarmonicEntropy
import Voting.ParticipatoryBudgeting.ReserveExtension

/-! The ordinary harmonic entropy rule and both fractional Hare bounds in Appendix A. -/

namespace AdditamentPB

open Finset

variable {n m : ℕ} {E : Election n m} {W : Finset (Fin m)} {c : Fin m}

theorem exists_harmonicEntropy_max (E : Election n m) (W : Finset (Fin m)) :
    ∃ P : OrdinaryPayments E W, E.totalHarmonic W P.payment = E.harmonicEntropy W := by
  have ht : ∀ _ : Fin n, (0 : ℝ) < 1 := fun _ => zero_lt_one
  let Q : OrdinaryPayments E W := PaymentSystem.zero (E.rate_nonneg .hare) ht
  have hcont : ContinuousOn (E.totalHarmonic W) (paymentDomain E (E.rate .hare) W (fun _ => 1)) := by
    unfold Election.totalHarmonic
    apply continuousOn_finsetSum
    intro i _
    exact (harmonicUtility_continuous (fun c _ => E.utility_nonneg i c)).comp
      (continuous_apply i).continuousOn (fun p hp c _ => hp.1 i c)
  obtain ⟨p, hp, hmax⟩ := isCompact_paymentDomain.exists_isMaxOn
    ⟨Q.payment, Q.payment_mem_domain⟩ hcont
  let P : OrdinaryPayments E W := PaymentSystem.ofPaymentDomain ht hp
  have hbound (P' : OrdinaryPayments E W) :
      E.totalHarmonic W P'.payment ≤ E.totalHarmonic W p :=
    hmax P'.payment_mem_domain
  refine ⟨P, ?_⟩
  unfold Election.harmonicEntropy
  apply le_antisymm
  · exact le_csSup ⟨E.totalHarmonic W p, fun _ ⟨P', hP'⟩ => hP' ▸ hbound P'⟩ ⟨P, rfl⟩
  · exact csSup_le ⟨E.totalHarmonic W P.payment, ⟨P, rfl⟩⟩
      (fun _ ⟨P', hP'⟩ => hP' ▸ hbound P')

theorem exists_harmonicWinner (E : Election n m) : ∃ W, E.HarmonicWinner W := by
  obtain ⟨W, _, hw⟩ := (univ : Finset (Finset (Fin m))).exists_max_image
    (fun X => toLex (E.harmonicScore X, E.costOf X)) ⟨∅, mem_univ _⟩
  exact ⟨W, fun X => Prod.Lex.toLex_le_toLex'.mp (hw X (mem_univ X))⟩

theorem totalHarmonic_le_entropy (P : OrdinaryPayments E W) :
    E.totalHarmonic W P.payment ≤ E.harmonicEntropy W := by
  unfold Election.harmonicEntropy
  refine le_csSup ⟨∑ i, harmonicExtension (E.value i W), ?_⟩ ⟨P, rfl⟩
  rintro x ⟨P', rfl⟩
  exact sum_le_sum (fun i _ => harmonicUtility_le (fun c _ => E.utility_nonneg i c)
    (fun c _ => P'.payment_nonneg i c))

private theorem harmonicUtility_insert_zero {ι : Type*} [DecidableEq ι]
    {X : Finset ι} {c : ι} {u p : ι → ℝ} (hc : c ∉ X)
    (hu : ∀ d ∈ insert c X, 0 ≤ u d) (hp : p c = 0) :
    harmonicUtility (insert c X) u p = harmonicUtility X u p := by
  unfold harmonicUtility
  congr 1
  funext k
  congr 1
  have huX (d) (hd : d ∈ X) := hu d (mem_insert_of_mem hd)
  have ht : 0 < 1 + (k : ℝ) := by positivity
  let r := residual X u p k
  have hr : 0 ≤ r := (clipRate_pos huX ht).le
  change clipRate (insert c X) u p (1 + (k : ℝ)) = r
  apply clipRate_eq_of_load hu ht
  rw [clipLoad, sum_insert hc, hp, min_eq_left (mul_nonneg (hu c (mem_insert_self ..)) hr), zero_add]
  exact clipRate_spec huX ht

theorem harmonicEntropy_addition {P : OrdinaryPayments E W}
    (hP : E.totalHarmonic W P.payment = E.harmonicEntropy W) (hc : c ∉ W)
    (hc' : E.rate .hare * E.cost c ≤
      ∑ i, entropyGain W (E.utility i) (P.payment i) (E.utility i c)) :
    E.harmonicScore W ≤ E.harmonicScore (insert c W) := by
  let Z := insert c W
  let v := fun i => E.utility i c
  let r := fun i => residual W (E.utility i) (P.payment i) (v i)
  let a := fun i d => if d = c then v i * r i else min (P.payment i d) (E.utility i d * r i)
  let G := fun i => entropyGain W (E.utility i) (P.payment i) (v i)
  let S := ∑ i, a i c
  let price := E.rate .hare * E.cost c
  let η := if S ≤ price then (1 : ℝ) else price / S
  have hp0 : 0 < price := by
    have hn : (0 : ℝ) < n := by exact_mod_cast E.voters_pos
    exact mul_pos (div_pos hn E.budget_pos) (E.cost_pos c)
  have hjoin (i : Fin n) : 0 ≤ r i :=
    (clipRate_pos (fun d _ => E.utility_nonneg i d) (add_pos_of_pos_of_nonneg zero_lt_one (E.utility_nonneg i c))).le
  have ha0 (i : Fin n) (d : Fin m) : 0 ≤ a i d := by
    unfold a
    split
    · exact mul_nonneg (E.utility_nonneg i c) (hjoin i)
    · exact le_min (P.payment_nonneg i d) (mul_nonneg (E.utility_nonneg i d) (hjoin i))
  have hstay (i : Fin n) (d : Fin m) (hd : d ∉ Z) : a i d = 0 := by
    have hne' : d ≠ c := fun h => hd (h.symm ▸ mem_insert_self c W)
    have hW : d ∉ W := fun h => hd (mem_insert_of_mem h)
    simp [a, hne', P.payment_outside i d hW, min_eq_left (mul_nonneg (E.utility_nonneg i d) (hjoin i))]
  have hcap (i : Fin n) (d : Fin m) : a i d ≤ r i * E.utility i d := by
    by_cases hd : d = c
    · subst d
      simp [a, v, mul_comm]
    · simpa only [a, hd, ite_false, mul_comm (E.utility i d)] using
        min_le_right (P.payment i d) (E.utility i d * r i)
  have hrow (i : Fin n) : r i + ∑ d ∈ Z, a i d = 1 := by
    have hload := clipRate_spec (p := P.payment i) (W := W) (fun d _ => E.utility_nonneg i d)
      (add_pos_of_pos_of_nonneg zero_lt_one (E.utility_nonneg i c))
    change (1 + v i) * r i + ∑ d ∈ W, min (P.payment i d) (E.utility i d * r i) = 1 at hload
    rw [show Z = insert c W from rfl, sum_insert hc]
    simp only [a, ite_true]
    have hs : (∑ d ∈ W, a i d) = ∑ d ∈ W, min (P.payment i d) (E.utility i d * r i) := by
      exact sum_congr rfl (fun d hd => by simp [a, ne_of_mem_of_not_mem hd hc])
    change r i + (v i * r i + ∑ d ∈ W, a i d) = 1
    rw [hs]
    nlinarith only [hload]
  have hpay (i : Fin n) : a i c ≤ G i := by
    have hanti : r i ≤ residual W (E.utility i) (P.payment i) 0 :=
      residual_antitone (fun d _ => E.utility_nonneg i d) (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (E.utility_nonneg i c)) (E.utility_nonneg i c)
    have hG := entropyGain_basic (W := W) (fun d _ => E.utility_nonneg i d) (fun d _ => P.payment_nonneg i d)
      (E.utility_nonneg i c) (E.utility_le_one i c)
    simpa only [a, v, G, ite_true] using
      (mul_le_mul_of_nonneg_left hanti (E.utility_nonneg i c)).trans hG
  have hS : S ≤ ∑ i, G i := sum_le_sum (fun i _ => hpay i)
  have hη : 0 ≤ η ∧ η ≤ 1 ∧ η * S ≤ price ∧ price ≤ η * ∑ i, G i := by
    by_cases hallow : S ≤ price
    · simp only [η, hallow, ite_true, one_mul]
      exact ⟨zero_le_one, le_rfl, trivial, hc'⟩
    · have hSP : 0 < S := hp0.trans (lt_of_not_ge hallow)
      have hη0 : 0 ≤ price / S := div_nonneg hp0.le hSP.le
      have hηS : price / S * S = price := div_mul_cancel₀ _ hSP.ne'
      simp only [η, hallow, ite_false]
      exact ⟨hη0, (div_le_one hSP).mpr (le_of_not_ge hallow), hηS.le,
        hηS.ge.trans (mul_le_mul_of_nonneg_left hS hη0)⟩
  have hη' : 0 ≤ 1 - η := sub_nonneg.mpr hη.2.1
  have hProw (i : Fin n) : P.reserve i + ∑ d ∈ Z, P.payment i d = 1 := by
    rw [show Z = insert c W from rfl, sum_insert hc, P.payment_outside i c hc, zero_add]
    exact P.budget i
  let Q : OrdinaryPayments E Z :=
    { payment := fun i d => η * a i d + (1 - η) * P.payment i d
      reserve := fun i => η * r i + (1 - η) * P.reserve i
      reserveSize_pos := fun _ => zero_lt_one
      payment_nonneg := fun i d =>
        add_nonneg (mul_nonneg hη.1 (ha0 i d)) (mul_nonneg hη' (P.payment_nonneg i d))
      payment_outside := by
        intro i d hd
        simp [hstay i d hd, P.payment_outside i d (fun h => hd (mem_insert_of_mem h))]
      reserve_nonneg := fun i =>
        add_nonneg (mul_nonneg hη.1 (hjoin i)) (mul_nonneg hη' (P.reserve_nonneg i))
      budget := by
        intro i
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        nlinarith only [congrArg (η * ·) (hrow i), congrArg ((1 - η) * ·) (hProw i)]
      cap := by
        intro d hd
        by_cases heq : d = c
        · subst d
          simpa only [P.payment_outside _ _ hc, mul_zero, add_zero, ← mul_sum] using hη.2.2.1
        · have hdW := (mem_insert.mp hd).resolve_left heq
          apply le_trans _ (P.cap d hdW)
          apply sum_le_sum
          intro i _
          have hle : a i d ≤ P.payment i d := by simp [a, heq]
          have hh := mul_le_mul_of_nonneg_left hle hη.1
          nlinarith only [hh]
      payment_le := by
        intro i d hd
        have hle : P.payment i d ≤ P.reserve i * E.utility i d := by
          by_cases hdW : d ∈ W
          · simpa only [div_one] using P.payment_le i d hdW
          · simpa [P.payment_outside i d hdW] using mul_nonneg (P.reserve_nonneg i) (E.utility_nonneg i d)
        rw [div_one, add_mul]
        exact add_le_add
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hcap i d) hη.1)
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hle hη') }
  have hsum : (∑ i, (η * G i + harmonicUtility W (E.utility i) (P.payment i))) ≤
      E.totalHarmonic Z Q.payment := by
    apply sum_le_sum
    intro i _
    have hrowConv := (harmonicUtility_concave (W := Z) (u := E.utility i)
      (fun d _ => E.utility_nonneg i d)).2 (x := a i) (y := P.payment i)
      (fun d _ => ha0 i d) (fun d _ => P.payment_nonneg i d)
      hη.1 hη' (add_sub_cancel ..)
    have hzero := harmonicUtility_insert_zero (u := E.utility i) hc (fun d _ => E.utility_nonneg i d)
      (P.payment_outside i c hc)
    have hshift := harmonicUtility_thin_gain hc (u := E.utility i)
      (p := P.payment i) (fun d _ => E.utility_nonneg i d) (fun d _ => P.payment_nonneg i d)
    change harmonicUtility Z (E.utility i) (a i) -
      harmonicUtility W (E.utility i) (P.payment i) = G i at hshift
    change η * harmonicUtility Z (E.utility i) (a i) +
        (1 - η) * harmonicUtility Z (E.utility i) (P.payment i) ≤
      harmonicUtility Z (E.utility i) (Q.payment i) at hrowConv
    rw [hzero] at hrowConv
    nlinarith only [hrowConv, congrArg (η * ·) hshift]
  rw [sum_add_distrib, ← mul_sum] at hsum
  change η * (∑ i, G i) + E.totalHarmonic W P.payment ≤ E.totalHarmonic Z Q.payment at hsum
  rw [hP] at hsum
  have hfinal := hsum.trans (totalHarmonic_le_entropy Q)
  unfold Election.harmonicScore
  rw [show Z = insert c W from rfl] at hfinal
  simp only [Election.costOf, sum_insert hc]
  nlinarith only [hfinal, hη.2.2.2, show price = E.rate .hare * E.cost c from rfl]

theorem harmonicEntropy_underfunded_payment {P : OrdinaryPayments E W}
    (hP : E.totalHarmonic W P.payment = E.harmonicEntropy W)
    (hc : c ∈ W) (hunder : (∑ i, P.payment i c) < E.rate .hare * E.cost c) (i : Fin n) :
    P.payment i c = P.reserve i * E.utility i c := by
  by_contra hne
  have hpay : P.payment i c < P.rate i * E.utility i c := by
    exact lt_of_le_of_ne (P.payment_le i c hc) (by simpa [PaymentSystem.rate] using hne)
  obtain ⟨Q, hmono, hstrict⟩ := clipping_unsaturated_payment P hc hunder hpay
  let f := fun (P : OrdinaryPayments E W) i (k : ℕ) =>
    1 / ((k : ℝ) + 1) - residual W (E.utility i) (P.payment i) k
  have hpoint (j : Fin n) (k : ℕ) : f P j k ≤ f Q j k :=
    sub_le_sub_left (hmono j _ (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) k))) _
  have hfirst : f P i 0 < f Q i 0 := by
    have h₀ : residual W (E.utility i) (Q.payment i) 0 <
        residual W (E.utility i) (P.payment i) 0 := by
      simpa only [residual, add_zero, clipRate_paymentSystem] using hstrict
    simpa only [f, Nat.cast_zero] using sub_lt_sub_left h₀ (1 / ((0 : ℝ) + 1))
  have hSummable (P : OrdinaryPayments E W) (j : Fin n) : Summable (f P j) :=
    summable_harmonicUtility (fun d _ => E.utility_nonneg j d) (fun d _ => P.payment_nonneg j d)
  have hrow (j : Fin n) : harmonicUtility W (E.utility j) (P.payment j) ≤
      harmonicUtility W (E.utility j) (Q.payment j) :=
    Summable.tsum_le_tsum (hpoint j) (hSummable P j) (hSummable Q j)
  have hri : harmonicUtility W (E.utility i) (P.payment i) <
      harmonicUtility W (E.utility i) (Q.payment i) :=
    Summable.tsum_lt_tsum (hpoint i) hfirst (hSummable P i) (hSummable Q i)
  have hgain : E.totalHarmonic W P.payment < E.totalHarmonic W Q.payment :=
    sum_lt_sum (fun j _ => hrow j) ⟨i, mem_univ i, hri⟩
  exact (not_lt_of_ge ((totalHarmonic_le_entropy Q).trans_eq hP.symm)) hgain

theorem harmonicUtility_deletion_bound_of_residuals {ι : Type*} [DecidableEq ι]
    {W X : Finset ι} {u p p' : ι → ℝ}
    (hu : ∀ c ∈ W, 0 ≤ u c) (hu' : ∀ c ∈ X, 0 ≤ u c)
    (hp : ∀ c ∈ W, 0 ≤ p c) (hp' : ∀ c ∈ X, 0 ≤ p' c)
    {ρ : ℝ → ℝ} (hcv : ConvexOn ℝ (Set.Ici 0) ρ)
    (hρ : ∀ k : ℕ, 0 ≤ ρ k) {s : ℝ} (hs : 0 ≤ s) (hsone : s ≤ 1)
    (hOld : ∀ k : ℕ, residual W u p k = ρ ((k : ℝ) + 1))
    (hNew : ∀ k : ℕ, residual X u p' k = ρ ((k : ℝ) + 1 - s)) :
    harmonicUtility W u p - harmonicUtility X u p' ≤ s * ρ 0 := by
  let f := fun k : ℕ => 1 / ((k : ℝ) + 1) - residual W u p k
  let g := fun k : ℕ => 1 / ((k : ℝ) + 1) - residual X u p' k
  have hf : Summable f := summable_harmonicUtility hu hp
  have hg : Summable g := summable_harmonicUtility hu' hp'
  have hl : Filter.Tendsto (fun N : ℕ => ∑ k ∈ range N, (f k - g k))
      Filter.atTop (nhds ((∑' k, f k) - ∑' k, g k)) := by
    rw [← Summable.tsum_sub hf hg]
    exact (hf.sub hg).hasSum.tendsto_sum_nat
  have hstep (k : ℕ) : f k - g k ≤ s * (ρ k - ρ ((k : ℝ) + 1)) := by
    have hk : (k : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (Nat.cast_nonneg k)
    have hk' : (k : ℝ) + 1 ∈ Set.Ici 0 := Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp hk) zero_le_one)
    have h := hcv.2 hk hk' hs (sub_nonneg.mpr hsone) (add_sub_cancel ..)
    simp only [smul_eq_mul] at h
    have hid : s * k + (1 - s) * ((k : ℝ) + 1) = (k : ℝ) + 1 - s := by ring
    rw [hid] at h
    change (1 / ((k : ℝ) + 1) - residual W u p k) -
      (1 / ((k : ℝ) + 1) - residual X u p' k) ≤ _
    rw [hOld, hNew]
    linarith only [h]
  have htel (N : ℕ) : (∑ k ∈ range N, (ρ k - ρ ((k : ℝ) + 1))) = ρ 0 - ρ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  change (∑' k, f k) - (∑' k, g k) ≤ s * ρ 0
  apply le_of_tendsto hl
  exact Filter.Eventually.of_forall fun N => calc
    (∑ k ∈ range N, (f k - g k)) ≤ ∑ k ∈ range N, s * (ρ k - ρ ((k : ℝ) + 1)) :=
      sum_le_sum (fun k _ => hstep k)
    _ = s * (ρ 0 - ρ N) := by rw [← mul_sum, htel]
    _ ≤ s * ρ 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (hρ N)) hs

/-- With fixed full amounts, a deleted top-ratio candidate contributes the same
clipped load as adding its utility to the remaining reserve size. -/
theorem clipRate_erase_top {ι : Type*} [DecidableEq ι] {W : Finset ι} {d : ι}
    {u a : ι → ℝ} (hd : d ∈ W) (hu : ∀ c ∈ W, 0 ≤ u c) (hdpos : 0 < u d)
    (htotal : ∑ c ∈ W, a c = 1) {H : ℝ}
    (htop : ∀ c ∈ W, a c ≤ u c * H) (hda : a d = u d * H)
    (hzero : clipRate W u a 0 = H)
    (hanti : AntitoneOn (clipRate W u a) (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    clipRate (W.erase d) u a (x + u d) = clipRate W u a x := by
  let r := clipRate W u a x
  have hbound : r ≤ H := by
    rw [← hzero]
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hload : clipLoad W u a x r = 1 := by
    rcases hx.eq_or_lt with hx | hx
    · have hr : r = H := by simpa only [r, ← hx] using hzero
      simp only [← hx, hr, clipLoad, zero_mul, zero_add]
      rw [sum_congr rfl (fun c hc => min_eq_left (htop c hc))]
      exact htotal
    · exact clipRate_spec hu hx
  have hsplit : (∑ c ∈ W, min (a c) (u c * r)) =
      u d * r + ∑ c ∈ W.erase d, min (a c) (u c * r) := by
    have hcl : min (a d) (u d * r) = u d * r := by
      rw [hda]
      exact min_eq_right (mul_le_mul_of_nonneg_left hbound hdpos.le)
    rw [← W.add_sum_erase (fun c => min (a c) (u c * r)) hd, hcl]
  apply clipRate_eq_of_load (fun c hc => hu c (mem_of_mem_erase hc))
    (add_pos_of_nonneg_of_pos hx hdpos)
  rw [clipLoad]
  rw [clipLoad, hsplit] at hload
  linarith only [hload, add_mul x (u d) r]

theorem harmonicEntropy_deletion (hover : (n : ℝ) < E.rate .hare * E.costOf W) :
    ∃ d ∈ W, E.harmonicScore (W.erase d) - E.harmonicScore W ≥
      (E.rate .hare * E.costOf W - n) / W.card := by
  classical
  obtain ⟨P, hP⟩ := exists_harmonicEntropy_max E W
  let cap := fun c => E.rate .hare * E.cost c
  obtain ⟨a, ha, hzero, hrow, hcol, hrecover, htop⟩ := reserveExtension P
    (fun _ => 1) cap
    (fun i => by linarith only [P.reserve_nonneg i, P.budget i])
    (fun _ => le_rfl) P.cap
    (fun _ hc hdef i => by
      simpa only [PaymentSystem.rate, div_one] using harmonicEntropy_underfunded_payment hP hc hdef i)
  have hcostSum : (∑ c ∈ W, cap c) = E.rate .hare * E.costOf W := by
    simp only [cap, Election.costOf, mul_sum]
  obtain ⟨d, hd, hdef⟩ := reserveDeficit a cap hrow (by rwa [hcostSum])
  have hcard : (0 : ℝ) < W.card := by exact_mod_cast (show W.Nonempty from ⟨d, hd⟩).card_pos
  have hdefPos : (∑ i, a i d) < cap d := by
    rw [hcostSum] at hdef
    exact sub_pos.mp ((div_pos (sub_pos.mpr hover) hcard).trans_le hdef)
  let X := W.erase d
  let b := fun i c => if 0 < E.utility i d then a i c else P.payment i c
  have hnonneg (i : Fin n) (c : Fin m) : 0 ≤ b i c := by
    unfold b
    split
    · exact (P.payment_nonneg _ _).trans (ha _ _)
    · exact P.payment_nonneg _ _
  have hle (i : Fin n) (c : Fin m) : b i c ≤ a i c := by
    unfold b
    split
    · exact le_rfl
    · exact ha _ _
  let Q : OrdinaryPayments E X := clipSystem b (fun _ => zero_lt_one)
    (fun i c _ => hnonneg i c)
    (fun c hc => (sum_le_sum (fun i _ => hle i c)).trans (hcol c (mem_of_mem_erase hc)))
  have hQ_residual (i : Fin n) (k : ℕ) :
      residual X (E.utility i) (Q.payment i) k =
        clipRate X (E.utility i) (b i) (1 + k) := by
    exact clipRate_clipPayment (fun c _ => E.utility_nonneg i c) zero_lt_one
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) k))
  have hrowLoss (i : Fin n) :
      harmonicUtility W (E.utility i) (P.payment i) -
        harmonicUtility X (E.utility i) (Q.payment i) ≤ a i d := by
    by_cases hv : 0 < E.utility i d
    · let v := E.utility i d
      let u := E.utility i
      let ρ := clipRate W u (a i)
      let H := a i d / v
      have hv₁ : v ≤ 1 := E.utility_le_one i d
      have ht := (htop d hd hdefPos i hv).1
      have hH : 0 ≤ H := div_nonneg ((P.payment_nonneg _ _).trans (ha _ _)) hv.le
      have hdH : a i d = u d * H := by
        change a i d = v * (a i d / v)
        rw [mul_comm, div_mul_cancel₀ _ hv.ne']
      have htH (c : Fin m) (hc : c ∈ W) : a i c ≤ u c * H := by
        rcases (E.utility_nonneg i c).eq_or_lt with hc₀ | hc₁
        · rw [hzero i c hc₀.symm]
          exact mul_nonneg (E.utility_nonneg i c) hH
        · rw [mul_comm]
          exact (div_le_iff₀ hc₁).mp ((htop d hd hdefPos i hv).2 c hc hc₁)
      have hshape := clipRate_full_shape (W := W) (u := u) (p := a i)
        (fun c _ => E.utility_nonneg i c)
        (fun c _ => (P.payment_nonneg i c).trans (ha i c))
        (fun c _ => hzero i c) ht
      have hρ₀ : ρ 0 = H :=
        clipRate_full_zero ht (fun c _ => E.utility_nonneg i c) hd hv hH htH hdH
      have hρnonneg (k : ℕ) : 0 ≤ ρ k := by
        cases k with
        | zero => simpa [hρ₀] using hH
        | succ k => exact (clipRate_pos (fun c _ => E.utility_nonneg i c)
            (by positivity : (0 : ℝ) < (Nat.succ k : ℕ))).le
      have hρ₁ : ρ 1 = P.rate i := by
        apply clipRate_eq_of_load (fun c _ => E.utility_nonneg i c) zero_lt_one
        have hsum : (∑ c ∈ W, min (a i c) (u c * P.rate i)) = ∑ c ∈ W, P.payment i c := by
          exact sum_congr rfl (fun c hc => by
            rw [mul_comm]
            exact hrecover i c hc)
        rw [clipLoad, one_mul, hsum]
        simpa only [PaymentSystem.rate, div_one] using P.budget i
      have hclipped : clipPayment W u (a i) 1 = P.payment i := by
        funext c
        by_cases hc : c ∈ W
        · rw [clipPayment, ite_eq_left hc]
          change min (a i c) (u c * ρ 1) = P.payment i c
          rw [hρ₁, mul_comm]
          exact hrecover i c hc
        · rw [clipPayment, ite_eq_right hc, P.payment_outside _ _ hc]
      have hOld (k : ℕ) : residual W u (P.payment i) k = ρ ((k : ℝ) + 1) := by
        unfold residual
        rw [← hclipped, add_comm (k : ℝ) 1]
        exact clipRate_clipPayment (fun c _ => E.utility_nonneg i c) zero_lt_one
          (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) k))
      have hNew (k : ℕ) : residual X u (Q.payment i) k = ρ ((k : ℝ) + 1 - v) := by
        rw [hQ_residual, show b i = a i by funext c; simp [b, hv]]
        have hx : 0 ≤ (k : ℝ) + 1 - v := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have he := clipRate_erase_top hd (fun c _ => E.utility_nonneg i c) hv ht
          htH hdH hρ₀ hshape.2 hx
        change clipRate X u (a i) ((k : ℝ) + 1 - v + v) = _ at he
        rw [sub_add_cancel] at he
        simpa only [add_comm (1 : ℝ) (k : ℝ), ρ] using he
      have hloss := harmonicUtility_deletion_bound_of_residuals
        (fun c _ => E.utility_nonneg i c) (fun c _ => E.utility_nonneg i c)
        (fun c _ => P.payment_nonneg i c) (fun c _ => Q.payment_nonneg i c)
        hshape.1 hρnonneg hv.le hv₁ hOld hNew
      change _ ≤ u d * ρ 0 at hloss
      rw [hρ₀, ← hdH] at hloss
      exact hloss
    · have hvz : E.utility i d = 0 := le_antisymm (le_of_not_gt hv) (E.utility_nonneg i d)
      have hpd : P.payment i d = 0 := le_antisymm
        (by simpa [hvz] using P.payment_le i d hd) (P.payment_nonneg i d)
      have hsame (k : ℕ) : residual W (E.utility i) (P.payment i) k =
          residual X (E.utility i) (Q.payment i) k := by
        rw [hQ_residual, show b i = P.payment i by funext c; simp [b, hv]]
        unfold residual
        apply clipRate_eq_of_load (fun c _ => E.utility_nonneg i c)
          (add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg (α := ℝ) k))
        rw [clipLoad, ← W.add_sum_erase (fun c => min (P.payment i c)
          (E.utility i c * clipRate X (E.utility i) (P.payment i) (1 + k))) hd]
        simp only [hpd, hvz, zero_mul, min_self, zero_add]
        exact clipRate_spec (fun c _ => E.utility_nonneg i c)
          (add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg (α := ℝ) k))
      unfold harmonicUtility
      simp only [hsame, sub_self]
      exact (P.payment_nonneg _ _).trans (ha _ _)
  have hLoss : E.harmonicEntropy W - E.harmonicEntropy X ≤ ∑ i, a i d := by
    calc
      _ ≤ E.totalHarmonic W P.payment - E.totalHarmonic X Q.payment := by
        rw [hP]
        exact sub_le_sub_left (totalHarmonic_le_entropy Q) _
      _ ≤ _ := by
        simp only [Election.totalHarmonic, ← sum_sub_distrib]
        exact sum_le_sum (fun i _ => hrowLoss i)
  have hcost : E.costOf X + E.cost d = E.costOf W :=
    W.sum_erase_add E.cost hd
  refine ⟨d, hd, ?_⟩
  rw [hcostSum] at hdef
  change (E.rate .hare * E.costOf W - n) / W.card ≤
    E.harmonicEntropy X - E.rate .hare * E.costOf X -
      (E.harmonicEntropy W - E.rate .hare * E.costOf W)
  have hdiff : E.rate .hare * E.costOf W =
      E.rate .hare * E.costOf X + E.rate .hare * E.cost d := by rw [← mul_add, hcost]
  change (E.rate .hare * E.costOf W - n) / W.card ≤
    E.rate .hare * E.cost d - ∑ i, a i d at hdef
  linarith only [hLoss, hdiff, hdef]

private theorem harmonicLevel_denom_pos (E : Election n m) (W : Finset (Fin m)) (i : Fin n) :
    0 < entropyConstant * E.value i W + E.favorite i W := by
  obtain ⟨c, hc⟩ := E.utility_attains_one i
  by_cases hW : c ∈ W
  · have hu : 1 ≤ E.value i W := by
      change (1 : ℝ) ≤ ∑ d ∈ W, E.utility i d
      simpa only [hc] using
        (single_le_sum (f := E.utility i) (fun d _ => E.utility_nonneg i d) hW)
    exact add_pos_of_pos_of_nonneg (mul_pos entropyConstant_pos (zero_lt_one.trans_le hu))
      (E.favoriteIn_nonneg i W univ)
  · have ha : 1 ≤ E.favorite i W := by
      change (1 : ℝ) ≤ E.favoriteIn i W univ
      simpa only [hc] using E.utility_le_favoriteIn i (X := univ) (mem_sdiff.mpr ⟨mem_univ _, hW⟩)
    exact add_pos_of_nonneg_of_pos (mul_nonneg entropyConstant_pos.le (E.value_nonneg i W))
      (zero_lt_one.trans_le ha)

private theorem reciprocal_harmonicLevel (E : Election n m) (W : Finset (Fin m)) (i : Fin n) :
    1 / E.harmonicLevel W i = min 1 (entropyConstant * E.value i W + E.favorite i W) := by
  let d := entropyConstant * E.value i W + E.favorite i W
  have hd : 0 < d := harmonicLevel_denom_pos E W i
  change 1 / max 1 (1 / d) = min 1 d
  by_cases h : 1 ≤ d
  · rw [max_eq_left ((div_le_one hd).mpr h), min_eq_left h]
    norm_num
  · have h' : d ≤ 1 := le_of_not_ge h
    rw [max_eq_right ((le_div_iff₀ hd).mpr (by simpa using h')),
      min_eq_right h', one_div_one_div]

/-- Stable ordinary payments at the calibrated levels give the joint fractional bound. -/
theorem harmonicPayment_fractional_bound {P : OrdinaryPayments E W}
    (hstable : P.Stable (E.harmonicLevel W)) (D : Deviation n m)
    (hD : E.affordable .hare D) :
    ∃ i, 0 < D.y i ∧ E.deviationValue W D i <
      (E.value i W + min 1 (entropyConstant * E.value i W + E.favorite i W)) * D.y i := by
  obtain ⟨i, hi, hlt⟩ := payment_certificate P hstable
    (fun i => le_max_left _ _) D hD
  rw [reciprocal_harmonicLevel E W i] at hlt
  exact ⟨i, hi, hlt⟩

/-- Feasibility and stable ordinary payments at the calibrated levels certify both
whole-committee guarantees. -/
theorem harmonicPayment_guarantees {P : OrdinaryPayments E W}
    (hW : E.feasible W) (hstable : P.Stable (E.harmonicLevel W)) :
    E.coreUpToOne .hare W ∧ E.additamentCore .hare (1 + entropyConstant) W := by
  have hcommon (S : Finset (Fin n)) (T : Finset (Fin m))
      (h : E.affordableCommittee .hare S T) :
      ∃ i ∈ S, E.value i T <
        E.value i W + min 1 (entropyConstant * E.value i W + E.favorite i W) := by
    let D := Deviation.ofCommittee h.1 T
    have hD : E.affordable .hare D := (E.affordable_ofCommittee_iff .hare h.1 T).2 h
    obtain ⟨i, hi, hlt⟩ := harmonicPayment_fractional_bound hstable D hD
    have hiS : i ∈ S := by
      by_contra hn
      simpa [D, Deviation.ofCommittee, hn] using hi
    have hy : D.y i = 1 := by simp [D, Deviation.ofCommittee, hiS]
    rw [hy, mul_one, E.deviationValue_ofCommittee W T h.1 hiS] at hlt
    exact ⟨i, hiS, hlt⟩
  refine ⟨⟨hW, ?_⟩, ⟨hW, ?_⟩⟩
  · intro S T hD hb
    obtain ⟨i, hi, hlt⟩ := hcommon S T hD
    have hle : E.value i W + min 1 (entropyConstant * E.value i W + E.favorite i W) ≤
        E.value i W + 1 := add_le_add le_rfl (min_le_left ..)
    have hcontr := (hlt.trans_le hle)
    exact (not_le_of_gt hcontr) (by simpa only [one_mul] using (hb i hi).2)
  · intro S T hD hb
    obtain ⟨i, hi, hlt⟩ := hcommon S T hD
    have hle : E.value i W + min 1 (entropyConstant * E.value i W + E.favorite i W) ≤
        (1 + entropyConstant) * (E.value i W + E.favorite i W) := by
      have hm := min_le_right 1 (entropyConstant * E.value i W + E.favorite i W)
      have han : 0 ≤ E.favorite i W := E.favoriteIn_nonneg i W univ
      nlinarith only [hm, mul_nonneg entropyConstant_pos.le han]
    exact (not_le_of_gt (hlt.trans_le hle)) (hb i hi).2

/-- The cost tie-break makes every outside candidate's aggregate entropy gain strictly
smaller than its price in a maximizing payment system. -/
theorem harmonicWinner_outside_gain_lt (h : E.HarmonicWinner W)
    {P : OrdinaryPayments E W} (hP : E.totalHarmonic W P.payment = E.harmonicEntropy W)
    (hc : c ∉ W) :
    (∑ i, entropyGain W (E.utility i) (P.payment i) (E.utility i c)) < E.rate .hare * E.cost c := by
  by_contra! hge
  have ha := harmonicEntropy_addition hP hc hge
  have hb := h (insert c W)
  have hcost := hb.2 (le_antisymm hb.1 ha)
  simp only [Election.costOf, sum_insert hc] at hcost
  exact not_le_of_gt (E.cost_pos c) (by linarith)

/-- Every entropy-maximizing payment system of the chosen committee satisfies the calibrated
strict outsider caps. -/
theorem harmonicWinner_stable_payments (h : E.HarmonicWinner W) {P : OrdinaryPayments E W}
    (hP : E.totalHarmonic W P.payment = E.harmonicEntropy W) :
    P.Stable (E.harmonicLevel W) := by
  intro c hc
  have hpoint (i : Fin n) :
      P.offer (E.harmonicLevel W) i c ≤
        entropyGain W (E.utility i) (P.payment i) (E.utility i c) := by
    let U := E.value i W
    let a := E.favorite i W
    let v := E.utility i c
    let d := entropyConstant * U + a
    have hd : 0 < d := harmonicLevel_denom_pos E W i
    have hU : 0 ≤ U := E.value_nonneg i W
    have ha : 0 ≤ a := E.favoriteIn_nonneg i W univ
    have hv₀ : 0 ≤ v := E.utility_nonneg i c
    have hv₁ : v ≤ 1 := E.utility_le_one i c
    have hva : v ≤ a := E.utility_le_favoriteIn i (mem_sdiff.mpr ⟨mem_univ _, hc⟩)
    have hr : residual W (E.utility i) (P.payment i) 0 = P.reserve i := by
      unfold residual
      rw [add_zero, clipRate_paymentSystem P i]
      simp [PaymentSystem.rate]
    have hrate : P.rate i = P.reserve i := by simp [PaymentSystem.rate]
    by_cases hlarge : 1 ≤ d
    · have hκ : E.harmonicLevel W i = 1 :=
        max_eq_left ((div_le_one hd).mpr hlarge)
      rw [PaymentSystem.offer, hκ, one_mul, hrate, ← hr, mul_comm]
      exact entropyGain_basic (W := W) (fun d _ => E.utility_nonneg i d)
        (fun d _ => P.payment_nonneg i d) hv₀ hv₁
    · by_cases hv : 0 < v
      · have hsmall : a < 1 := by
          have h := mul_nonneg entropyConstant_pos.le hU
          dsimp only [d] at hlarge
          linarith
        have hU₁ : 1 ≤ U := by
          obtain ⟨e, he⟩ := E.utility_attains_one i
          have heW : e ∈ W := by
            by_contra hn
            have hfa : E.utility i e ≤ a :=
              E.utility_le_favoriteIn i (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
            rw [he] at hfa
            exact (not_lt_of_ge hfa) hsmall
          change 1 ≤ ∑ e ∈ W, E.utility i e
          simpa only [he] using single_le_sum (f := E.utility i) (fun e _ => E.utility_nonneg i e) heW
        have hκ : E.harmonicLevel W i = 1 / d :=
          max_eq_right ((le_div_iff₀ hd).mpr (by simpa using le_of_not_ge hlarge))
        rw [PaymentSystem.offer, hκ, hrate, ← hr]
        let r := residual W (E.utility i) (P.payment i) 0
        have hr₀ : 0 ≤ r := (clipRate_pos (p := P.payment i)
          (fun e _ => E.utility_nonneg i e) (t := 1 + 0) (by norm_num)).le
        have hGain := entropyGain_sharp_bound (W := W) (fun e _ => E.utility_nonneg i e)
          (fun e _ => P.payment_nonneg i e) hU₁ hv hv₁
        change (1 / d) * r * v ≤ entropyGain W (E.utility i) (P.payment i) v
        calc
          _ = r * v / d := by simp [div_eq_mul_inv]; ring
          _ ≤ r * v / (entropyConstant * U + v) :=
            div_le_div_of_nonneg_left (mul_nonneg hr₀ hv₀)
              (add_pos_of_nonneg_of_pos (mul_nonneg entropyConstant_pos.le hU) hv)
              (add_le_add le_rfl hva)
          _ ≤ _ := hGain
      · have hvz : E.utility i c = 0 := le_antisymm (le_of_not_gt hv) hv₀
        simp [PaymentSystem.offer, hvz, entropyGain]
  exact (sum_le_sum (fun i _ => hpoint i)).trans_lt (harmonicWinner_outside_gain_lt h hP hc)

theorem harmonicWinner_stable (h : E.HarmonicWinner W) :
    E.feasible W ∧ ∀ P : OrdinaryPayments E W,
      E.totalHarmonic W P.payment = E.harmonicEntropy W →
      P.Stable (E.harmonicLevel W) := by
  refine ⟨?_, fun P hP => harmonicWinner_stable_payments h hP⟩
  by_contra! hnf
  have hcost : E.budget < E.costOf W := lt_of_not_ge hnf
  have hn : (0 : ℝ) < n := by exact_mod_cast E.voters_pos
  have hover : (n : ℝ) < E.rate .hare * E.costOf W := by
    change (n : ℝ) < ((n : ℝ) / E.budget) * E.costOf W
    rw [div_mul_eq_mul_div, lt_div_iff₀ E.budget_pos]
    exact mul_lt_mul_of_pos_left hcost hn
  obtain ⟨d, hd, hgap⟩ := harmonicEntropy_deletion hover
  have hcard : (0 : ℝ) < W.card := by exact_mod_cast (show W.Nonempty from ⟨d, hd⟩).card_pos
  have hpos := div_pos (sub_pos.mpr hover) hcard
  linarith only [hpos, hgap, (h (W.erase d)).1]

theorem harmonicWinner_fractional_bound (h : E.HarmonicWinner W) (D : Deviation n m)
    (hD : E.affordable .hare D) :
    ∃ i, 0 < D.y i ∧ E.deviationValue W D i <
      (E.value i W + min 1 (entropyConstant * E.value i W + E.favorite i W)) * D.y i := by
  obtain ⟨P, hP⟩ := exists_harmonicEntropy_max E W
  exact harmonicPayment_fractional_bound (harmonicWinner_stable_payments h hP) D hD

theorem harmonicWinner_guarantees (h : E.HarmonicWinner W) :
    E.coreUpToOne .hare W ∧ E.additamentCore .hare (1 + entropyConstant) W := by
  obtain ⟨P, hP⟩ := exists_harmonicEntropy_max E W
  obtain ⟨hW, hstable⟩ := harmonicWinner_stable h
  exact harmonicPayment_guarantees hW (hstable P hP)

end AdditamentPB
