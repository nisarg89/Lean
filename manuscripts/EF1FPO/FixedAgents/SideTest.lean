import EF1FPO.FixedAgents.BlockScales

/-! The exact restricted-spending test for the side of a block ratio. -/

set_option autoImplicit false

open Filter
open scoped BigOperators Topology

namespace EF1FPO.FixedAgents.BlockData

variable {k : ℕ} (I : Instance) (P : BlockData ℚ I.n k)

def raise (h : Fin k → ℝ) (T : Finset (Fin k)) (ε : ℝ) : Fin k → ℝ :=
  fun B => if B ∈ T then (1 + ε) * h B else h B

def Raisable (h : Fin k → ℝ) (T : Finset (Fin k)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → P.Feasible I (raise h T ε)

noncomputable def restrictedGoods (h : Fin k → ℝ) (T : Finset (Fin k))
    (i : I.Agent) : Finset I.Good := by
  classical
  exact Finset.univ.filter fun g =>
    I.IsHighestBidder (P.weights h) i g ∧
      ∀ j, j ≠ i → P.block j ∈ T → I.bid (P.weights h) j g < I.bid (P.weights h) i g

noncomputable def restrictedSpend (h : Fin k → ℝ) (T : Finset (Fin k)) (i : I.Agent) : ℝ :=
  ∑ g ∈ P.restrictedGoods I h T i, I.bid (P.weights h) i g

private theorem eventually_small {p : ℝ → Prop} (hp : ∀ᶠ ε in 𝓝 (0 : ℝ), p ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → p ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hp
  exact ⟨δ, hδ, fun ε he hε => hball (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos he] using hε)⟩

private theorem raise_bid (h : Fin k → ℝ) (T : Finset (Fin k)) (ε : ℝ)
    (i : I.Agent) (g : I.Good) :
    I.bid (P.weights (raise h T ε)) i g =
      if P.block i ∈ T then (1 + ε) * I.bid (P.weights h) i g
      else I.bid (P.weights h) i g := by
  by_cases hi : P.block i ∈ T
  · simp only [Instance.bid, weights, raise, ite_eq_left hi]
    ring
  · simp [Instance.bid, weights, raise, hi]

private theorem strict_bids_persist (h : Fin k → ℝ) (T : Finset (Fin k)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (i j : I.Agent) (g : I.Good), I.bid (P.weights h) i g < I.bid (P.weights h) j g →
        I.bid (P.weights (raise h T ε)) i g < I.bid (P.weights (raise h T ε)) j g := by
  apply eventually_small
  simp only [Filter.eventually_all]
  intro i j g hij
  have hcont (a : I.Agent) :
      Continuous fun ε : ℝ => I.bid (P.weights (raise h T ε)) a g := by
    simp only [raise_bid]
    by_cases ha : P.block a ∈ T
    · have hf : Continuous (fun ε : ℝ => (1 + ε) * I.bid (P.weights h) a g) :=
        (continuous_const.add continuous_id).mul continuous_const
      simpa only [ite_eq_left ha] using hf
    · simpa only [ite_eq_right ha] using
        (continuous_const : Continuous fun _ : ℝ => I.bid (P.weights h) a g)
  have hzero (a : I.Agent) :
      I.bid (P.weights (raise h T 0)) a g = I.bid (P.weights h) a g := by
    by_cases ha : P.block a ∈ T <;> simp [raise_bid, ha]
  exact (hcont i).continuousAt.eventually_lt (x₀ := (0 : ℝ)) (hcont j).continuousAt
    (by simpa only [hzero] using hij)

private theorem forced_goods_sum_bids (w : I.Weights) (i : I.Agent) :
    I.bundlePrice w (I.forcedGoods w i) = ∑ g ∈ I.forcedGoods w i, I.bid w i g := by
  rw [forced_spend_eq]
  change (w i * ∑ g ∈ I.forcedGoods w i, I.value i g) =
    ∑ g ∈ I.forcedGoods w i, w i * I.value i g
  rw [Finset.mul_sum]

/-- Lemma on raisable collections. -/
theorem raisable_iff (hP : P.Valid) (hcol : PositiveColumns I) {h : Fin k → ℝ}
    (hh : P.Feasible I h) (hhpos : ∀ B, 0 < h B) (T : Finset (Fin k)) :
    P.Raisable I h T ↔ ∀ i, P.block i ∈ T → P.restrictedSpend I h T i < 1 := by
  classical
  let w := P.weights h
  have hw := weights_positive (I := I) hP hhpos
  have hbid (i : I.Agent) (g : I.Good) : 0 ≤ I.bid w i g :=
    mul_nonneg (hw i).le (by exact_mod_cast I.nonneg i g)
  obtain ⟨δ, hδ, hstrict⟩ := strict_bids_persist I P h T
  have inside (i : I.Agent) (hi : P.block i ∈ T) {ε : ℝ} (he : 0 < ε) (heδ : ε < δ) :
      I.forcedGoods (P.weights (raise h T ε)) i = P.restrictedGoods I h T i := by
    have hfactor : 0 < 1 + ε := by linarith
    ext g
    simp only [Instance.forcedGoods, restrictedGoods, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hg
      refine ⟨fun j => ?_, fun j hj hmem => ?_⟩
      · by_contra! hlt
        have hne : j ≠ i := fun e => by simp [e] at hlt
        exact (not_lt_of_ge (hstrict ε he heδ i j g hlt).le) (hg j hne)
      · simpa only [raise_bid, ite_eq_left hi, ite_eq_left hmem, mul_lt_mul_iff_of_pos_left hfactor]
          using hg j hj
    · rintro ⟨hwin, huniq⟩ j hj
      by_cases hmem : P.block j ∈ T
      · simpa only [raise_bid, ite_eq_left hi, ite_eq_left hmem, mul_lt_mul_iff_of_pos_left hfactor]
          using huniq j hj hmem
      · rw [raise_bid, raise_bid, ite_eq_right hmem, ite_eq_left hi]
        have hpos : 0 < I.bid w i g := by
          obtain ⟨r, hr⟩ := hcol g
          exact (mul_pos (hw r) (by exact_mod_cast hr)).trans_le (hwin r)
        exact (hwin j).trans_lt (by nlinarith)
  have insideSpend (i : I.Agent) (hi : P.block i ∈ T) {ε : ℝ} (he : 0 < ε) (heδ : ε < δ) :
      I.bundlePrice (P.weights (raise h T ε))
        (I.forcedGoods (P.weights (raise h T ε)) i) =
          (1 + ε) * P.restrictedSpend I h T i := by
    rw [forced_goods_sum_bids, inside i hi he heδ, restrictedSpend, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    simp [raise_bid, hi]
  have outside (i : I.Agent) (hi : P.block i ∉ T) {ε : ℝ} (he : 0 < ε) :
      I.bundlePrice (P.weights (raise h T ε))
        (I.forcedGoods (P.weights (raise h T ε)) i) ≤ 1 := by
    let u := P.weights (raise h T ε)
    have hsub : I.forcedGoods u i ⊆ I.forcedGoods w i := by
      intro g hg
      have hforce : ∀ j, j ≠ i → I.bid u j g < I.bid u i g := by
        simpa only [Instance.forcedGoods, Finset.mem_filter, Finset.mem_univ, true_and] using hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have hle : I.bid w j g ≤ I.bid u j g := by
        change I.bid w j g ≤ I.bid (P.weights (raise h T ε)) j g
        rw [raise_bid]
        by_cases hmem : P.block j ∈ T
        · rw [ite_eq_left hmem]
          nlinarith [mul_nonneg he.le (hbid j g)]
        · rw [ite_eq_right hmem]
      have hlt := hle.trans_lt (hforce j hj)
      simpa only [u, raise_bid, ite_eq_right hi, w] using hlt
    have hle := hh.2 i
    rw [forced_goods_sum_bids] at hle ⊢
    refine (?_ : ∑ g ∈ I.forcedGoods u i, I.bid u i g ≤
      ∑ g ∈ I.forcedGoods w i, I.bid w i g).trans hle
    simp only [u, raise_bid, ite_eq_right hi]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => hbid i g)
  constructor
  · rintro ⟨η, hη, hraise⟩ i hi
    let ε := min δ η / 2
    have he : 0 < ε := half_pos (lt_min hδ hη)
    have heδ : ε < δ := (half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)
    have heη : ε < η := (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
    have hspent := (hraise ε he heη).2 i
    rw [insideSpend i hi he heδ] at hspent
    by_contra! hn
    nlinarith [mul_pos he (zero_lt_one.trans_le hn)]
  · intro ht
    obtain ⟨η, hη, hspent⟩ := eventually_small
      (p := fun ε => ∀ i : I.Agent, P.block i ∈ T →
        (1 + ε) * P.restrictedSpend I h T i < 1) (by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : P.block i ∈ T
      · have hc : Continuous (fun ε : ℝ => (1 + ε) * P.restrictedSpend I h T i) :=
          (continuous_const.add continuous_id).mul continuous_const
        exact (hc.continuousAt.eventually_lt continuousAt_const
          (by simpa using ht i hi : (1 + (0 : ℝ)) * P.restrictedSpend I h T i < 1)).mono
            (fun _ h _ => h)
      · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim))
    refine ⟨min δ η, lt_min hδ hη, fun ε he hε => ?_⟩
    refine ⟨fun D => ?_, fun i => ?_⟩
    · by_cases hD : D ∈ T
      · simpa only [raise, ite_eq_left hD] using mul_nonneg (by linarith : 0 ≤ 1 + ε) (hh.1 D)
      · simpa only [raise, ite_eq_right hD] using hh.1 D
    · by_cases hi : P.block i ∈ T
      · rw [insideSpend i hi he (hε.trans_le (min_le_left _ _))]
        exact (hspent ε he (hε.trans_le (min_le_right _ _)) i hi).le
      · exact outside i hi he

theorem restrictedSpend_antitone (hP : P.Valid) {h : Fin k → ℝ} (hh : ∀ B, 0 < h B)
    {S T : Finset (Fin k)} (hST : S ⊆ T) (i : I.Agent) :
    P.restrictedSpend I h T i ≤ P.restrictedSpend I h S i := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro g hg
    simp only [restrictedGoods, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨hg.1, fun j hj hSj => hg.2 j hj (hST hSj)⟩
  · intro g _ _
    exact mul_nonneg ((weights_positive (I := I) hP hh i).le) (by exact_mod_cast I.nonneg i g)

theorem raisable_subset_erase (hP : P.Valid) (hcol : PositiveColumns I) {h : Fin k → ℝ}
    (hh : P.Feasible I h) (hhpos : ∀ B, 0 < h B)
    {S T : Finset (Fin k)} (hS : P.Raisable I h S) (hST : S ⊆ T)
    {i : I.Agent} (hi : 1 ≤ P.restrictedSpend I h T i) :
    S ⊆ T.erase (P.block i) := by
  intro D hD
  apply Finset.mem_erase.mpr
  refine ⟨fun h => ?_, hST hD⟩
  have hmem : P.block i ∈ S := h ▸ hD
  have hle := hi.trans (restrictedSpend_antitone I P hP hhpos hST i)
  exact (not_lt_of_ge hle) ((raisable_iff I P hP hcol hh hhpos S).mp hS i hmem)

/-- Empty, above-threshold, and below-threshold outcomes of the side test. -/
theorem exact_side_test (hP : P.Valid) {A B : Fin k} (hAB : A ≠ B)
    {ρ : ℝ} (hρ : 0 < ρ) {q h : Fin k → ℝ}
    (hq : P.IsGreatestScale I q) (hh : P.IsGreatestSlice I A B ρ h)
    (hhpos : ∀ D, 0 < h D) {T : Finset (Fin k)}
    (hT : IsGreatest {S | P.Raisable I h S} T) :
    (T = ∅ ↔ h = q) ∧ (h = q ↔ q A / q B = ρ) ∧
      (A ∈ T ↔ ρ < q A / q B) ∧ (B ∈ T ↔ q A / q B < ρ) := by
  classical
  have hhq : h ≤ q := hq.2 hh.1.1
  have hqp (D : Fin k) : 0 < q D := (hhpos D).trans_le (hhq D)
  have heq : h = q ↔ q A / q B = ρ := by
    constructor
    · intro he
      have hratio := hh.1.2
      rw [he] at hratio
      exact (div_eq_iff (hqp B).ne').mpr hratio
    · intro hr
      exact le_antisymm hhq (hh.2 ⟨hq.1, (div_eq_iff (hqp B).ne').mp hr⟩)
  have strict_raise {S : Finset (Fin k)} {ε : ℝ} (he : 0 < ε) (D : Fin k)
      (hD : D ∈ S) : h D < raise h S ε D := by
    simp only [raise, ite_eq_left hD]
    nlinarith [mul_pos he (hhpos D)]
  have xor_of_raise {S : Finset (Fin k)} (hS : S.Nonempty) (hr : P.Raisable I h S) :
      (A ∈ S ∧ B ∉ S) ∨ (B ∈ S ∧ A ∉ S) := by
    have forbidden (hsame : A ∈ S ↔ B ∈ S) : False := by
      obtain ⟨ε₀, hε₀, hraise⟩ := hr
      obtain ⟨D, hD⟩ := hS
      let ε := ε₀ / 2
      have he : 0 < ε := half_pos hε₀
      have hfeas := hraise ε he (half_lt_self hε₀)
      have hratio : raise h S ε A = ρ * raise h S ε B := by
        by_cases hb : B ∈ S
        · simp only [raise, ite_eq_left hb, ite_eq_left (hsame.mpr hb), hh.1.2]
          ring
        · have ha : A ∉ S := fun ha => hb (hsame.mp ha)
          simpa [raise, hb, ha] using hh.1.2
      exact (not_lt_of_ge ((hh.2 ⟨hfeas, hratio⟩) D)) (strict_raise he D hD)
    by_cases ha : A ∈ S <;> by_cases hb : B ∈ S
    · exact (forbidden (iff_of_true ha hb)).elim
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact (forbidden (iff_of_false ha hb)).elim
  by_cases hqeq : h = q
  · have hEmpty : T = ∅ := by
      by_contra hNon
      obtain ⟨D, hD⟩ := Finset.nonempty_iff_ne_empty.mpr hNon
      obtain ⟨η, hη, ht⟩ := hT.1
      have hle := (hq.2 (ht (η / 2) (half_pos hη) (half_lt_self hη))) D
      rw [← hqeq] at hle
      exact (not_lt_of_ge hle) (strict_raise (half_pos hη) D hD)
    have hRatio := heq.mp hqeq
    simp [hEmpty, hqeq, hRatio]
  let ratio (D : Fin k) := q D / h D
  let hn : (Finset.univ : Finset (Fin k)).Nonempty := ⟨A, Finset.mem_univ A⟩
  let d := Finset.univ.sup' hn ratio
  have hle (D : Fin k) : ratio D ≤ d := Finset.le_sup' ratio (Finset.mem_univ D)
  have hd : 1 < d := by
    by_contra! h
    apply hqeq
    refine le_antisymm hhq (fun D => ?_)
    have hD := (div_le_iff₀ (hhpos D)).mp ((hle D).trans h)
    simpa using hD
  have hdp : 0 < d := zero_lt_one.trans hd
  let S := Finset.univ.filter (fun D : Fin k => ratio D = d)
  have hS : ∀ D, D ∈ S ↔ ratio D = d := by
    intro D
    simp [S, Finset.mem_filter]
  have hnon : S.Nonempty := by
    obtain ⟨D, _, hD⟩ := Finset.exists_mem_eq_sup' hn ratio
    exact ⟨D, (hS D).mpr hD.symm⟩
  have hRaise : P.Raisable I h S := by
    let f (ε : ℝ) : ℝ := (1 + ε) / d
    have hf : Continuous f := (continuous_const.add continuous_id).div_const d
    obtain ⟨η, hη, hnear⟩ := eventually_small
      (p := fun ε => f ε < 1 ∧ ∀ D, D ∉ S → f ε * q D < h D) (by
      apply Filter.Eventually.and
      · exact hf.continuousAt.eventually_lt continuousAt_const (by
          simpa [f] using (div_lt_iff₀ hdp).mpr (by simpa using hd : (1 : ℝ) < 1 * d))
      · rw [Filter.eventually_all]
        intro D
        by_cases hD : D ∈ S
        · exact Filter.Eventually.of_forall (fun _ h => (h hD).elim)
        · have hlt : ratio D < d := lt_of_le_of_ne (hle D) (fun e => hD ((hS D).mpr e))
          have hprod := (div_lt_iff₀ (hhpos D)).mp hlt
          have hzero : f 0 * q D < h D := by
            simp only [f, add_zero, one_div, inv_mul_eq_div]
            exact (div_lt_iff₀ hdp).mpr (by simpa [mul_comm] using hprod)
          have hc : Continuous (fun ε => f ε * q D) := hf.mul continuous_const
          exact (hc.continuousAt.eventually_lt continuousAt_const hzero).mono (fun _ h _ => h))
    refine ⟨η, hη, fun ε he heη => ?_⟩
    have ⟨hf₁, hfS⟩ := hnear ε he heη
    have hf₀ : 0 < f ε := div_pos (by linarith) hdp
    have hz := feasible_scale_down hP hq.1 hf₀ hf₁.le
    have hjoin := feasible_sup hP hh.1.1 hz
    have heq_raise : raise h S ε = h ⊔ (fun D => f ε * q D) := by
      funext D
      rw [Pi.sup_apply]
      by_cases hD : D ∈ S
      · have hr : q D = d * h D := (div_eq_iff (hhpos D).ne').mp ((hS D).mp hD)
        have heqD : f ε * q D = (1 + ε) * h D := by
          unfold f
          rw [hr]
          field_simp [hdp.ne']
        rw [heqD, max_eq_right (by nlinarith [mul_pos he (hhpos D)])]
        simp [raise, hD]
      · rw [max_eq_left (hfS D hD).le]
        simp [raise, hD]
    exact heq_raise.symm ▸ hjoin
  have hST : S ⊆ T := hT.2 hRaise
  have hTnon : T.Nonempty := by
    obtain ⟨D, hD⟩ := hnon
    exact ⟨D, hST hD⟩
  have habove : A ∈ T ∧ B ∉ T → ρ < q A / q B := by
    intro hAT
    have hAS : A ∈ S := by
      rcases xor_of_raise hnon hRaise with ha | hb
      · exact ha.1
      · exact (hAT.2 (hST hb.1)).elim
    have hBS : B ∉ S := fun hB => hAT.2 (hST hB)
    have hlt : ratio B < ratio A := by
      rw [(hS A).mp hAS]
      exact lt_of_le_of_ne (hle B) (fun e => hBS ((hS B).mpr e))
    have hcross := (div_lt_div_iff₀ (hhpos B) (hhpos A)).mp hlt
    rw [hh.1.2] at hcross
    have hscaled : (ρ * q B) * h B < q A * h B := by simpa [mul_left_comm, mul_comm, mul_assoc] using hcross
    exact (lt_div_iff₀ (hqp B)).mpr ((mul_lt_mul_iff_of_pos_right (hhpos B)).mp hscaled)
  have hbelow : B ∈ T ∧ A ∉ T → q A / q B < ρ := by
    intro hBT
    have hBS : B ∈ S := by
      rcases xor_of_raise hnon hRaise with ha | hb
      · exact (hBT.2 (hST ha.1)).elim
      · exact hb.1
    have hAS : A ∉ S := fun hA => hBT.2 (hST hA)
    have hlt : ratio A < ratio B := by
      rw [(hS B).mp hBS]
      exact lt_of_le_of_ne (hle A) (fun e => hAS ((hS A).mpr e))
    have hcross := (div_lt_div_iff₀ (hhpos A) (hhpos B)).mp hlt
    rw [hh.1.2] at hcross
    have hscaled : q A * h B < (ρ * q B) * h B := by simpa [mul_left_comm, mul_comm, mul_assoc] using hcross
    exact (div_lt_iff₀ (hqp B)).mpr ((mul_lt_mul_iff_of_pos_right (hhpos B)).mp hscaled)
  refine ⟨iff_of_false hTnon.ne_empty hqeq, heq, ?_, ?_⟩
  · rcases xor_of_raise hTnon hT.1 with ha | hb
    · exact iff_of_true ha.1 (habove ha)
    · exact iff_of_false hb.2 (not_lt_of_ge (hbelow hb).le)
  · rcases xor_of_raise hTnon hT.1 with ha | hb
    · exact iff_of_false ha.2 (not_lt_of_ge (habove ha).le)
    · exact iff_of_true hb.1 (hbelow hb)

end EF1FPO.FixedAgents.BlockData
