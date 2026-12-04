import AdditamentCore.Proofs.Ordered.Removal

/-! Monotonicity of the exact plus condition and passage to strict Droop affordability. -/

namespace AdditamentPB

open Finset Filter

variable {n m : ℕ} {E : Election n m} {q : Quota} {W W' : Finset (Fin m)}

/-- A deviation that meets both exact blocking inequalities on an expanded committee meets
both inequalities against the original committee. -/
theorem blocking_exact_extension (hWW' : W ⊆ W') (D : Deviation n m)
    (hblocks : ∀ i, 0 < D.y i →
      E.value i W' * D.y i < E.deviationValue W' D i ∧
      (E.value i W' + E.favorite i W') * D.y i ≤ E.deviationValue W' D i) :
    ∀ i, 0 < D.y i →
      E.value i W * D.y i < E.deviationValue W D i ∧
      (E.value i W + E.favorite i W) * D.y i ≤ E.deviationValue W D i := by
  classical
  intro i hi
  have hdev : E.deviationValue W' D i ≤ E.deviationValue W D i := by
    unfold Election.deviationValue FairDivision.fractionalValue
    apply sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_right _ (E.utility_nonneg i c)
    by_cases hc : c ∈ W
    · simp [hc, hWW' hc]
    · by_cases hc' : c ∈ W'
      · simp [hc, hc']
      · simp [hc, hc']
  have hmono : E.value i W ≤ E.value i W' :=
    sum_le_sum_of_subset_of_nonneg hWW' (fun c _ _ => E.utility_nonneg i c)
  have hval : E.value i (W' \ W) + E.value i W = E.value i W' :=
    sum_sdiff hWW'
  have hnonneg : 0 ≤ E.value i (W' \ W) + E.favorite i W' :=
    add_nonneg (E.value_nonneg _ _) (E.favoriteIn_nonneg _ _ _)
  have hfavorite : E.favorite i W ≤ E.value i (W' \ W) + E.favorite i W' := by
    apply E.favoriteIn_le_of_forall i (W := W) (X := univ) hnonneg
    intro c hc
    by_cases hc' : c ∈ W'
    · have hsingle : E.utility i c ≤ E.value i (W' \ W) :=
        single_le_sum (fun d _ => E.utility_nonneg i d) (mem_sdiff.mpr ⟨hc', (mem_sdiff.mp hc).2⟩)
      exact hsingle.trans (le_add_of_nonneg_right (E.favoriteIn_nonneg _ _ _))
    · have hsingle : E.utility i c ≤ E.favorite i W' :=
        E.utility_le_favoriteIn i (mem_sdiff.mpr ⟨mem_univ _, hc'⟩)
      exact hsingle.trans (le_add_of_nonneg_left (E.value_nonneg _ _))
  have hthreshold : E.value i W + E.favorite i W ≤ E.value i W' + E.favorite i W' := by
    linarith
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmono hi.le) ((hblocks i hi).1.trans_le hdev),
    (mul_le_mul_of_nonneg_right hthreshold hi.le).trans ((hblocks i hi).2.trans hdev)⟩

theorem additamentCorePlus_extension (hWW' : W ⊆ W') (hW' : E.feasible W')
    (hW : E.additamentCorePlus q 1 W) : E.additamentCorePlus q 1 W' := by
  refine ⟨hW', fun D hD hblocks => hW.2 D hD ?_⟩
  intro i hi
  simpa only [one_mul] using
    blocking_exact_extension hWW' D (fun j hj => by simpa only [one_mul] using hblocks j hj) i hi

theorem orderedWinner_additamentCorePlus_hare {φ : ℝ} (hφ : E.IsPhantom φ)
    {P : PaymentSystem E (E.rate .hare) W (E.phantomReserve φ W)}
    (h : E.OrderedWinner (E.rate .hare) φ W P) : E.additamentCorePlus .hare 1 W :=
  exact_payment_certificate hφ (orderedWinner_feasible hφ h) P (orderedWinner_stable hφ h)

/-- If an affordable committee recurs at rates approaching the Droop rate, each strict
Droop objection is weakly affordable at some recurring round. -/
theorem droop_limit_of_stable_systems {φ : ℝ} (hφ : E.IsPhantom φ)
    (hW : E.feasible W) {rate : ℕ → ℝ}
    (hlim : Tendsto rate atTop (nhds (E.rate .droop)))
    (hfrequent : ∃ᶠ j in atTop,
      ∃ P : PaymentSystem E (rate j) W (E.phantomReserve φ W), P.Stable (fun _ => 1)) :
    ∀ X, W ⊆ X → E.feasible X → E.additamentCorePlus .droop 1 X := by
  intro X hWX hX
  apply additamentCorePlus_extension hWX hX
  refine ⟨hW, fun D hD => ?_⟩
  have hlim' : Tendsto (fun j => rate j * E.deviationCost D) atTop
      (nhds (E.rate .droop * E.deviationCost D)) :=
    hlim.mul tendsto_const_nhds
  have hev : ∀ᶠ j in atTop, rate j * E.deviationCost D < ∑ i, D.y i :=
    (tendsto_order.1 hlim').2 _ hD
  obtain ⟨j, hqj, P, hP⟩ := (hev.and_frequently hfrequent).exists
  exact exact_payment_no_block hφ P hP D hqj.le

theorem univ_additamentCorePlus (h : E.feasible univ) :
    E.additamentCorePlus q 1 univ := by
  refine ⟨h, fun D _ hb => ?_⟩
  obtain ⟨i, hi⟩ := D.participant
  have hle := deviationValue_le_of_no_outside_gain (E := E) (W := univ) D i
    (fun c hc => (hc (mem_univ c)).elim)
  exact (not_lt_of_ge hle) (hb i hi).1

/-- Positive budgets below the first infeasible cost can approach it from below. -/
theorem exists_budget_approach {lo hi : ℝ} (hlo : lo < hi) :
    ∃ B : ℕ → ℝ, StrictMono B ∧ (∀ j, B j ∈ Set.Ico lo hi) ∧ Tendsto B atTop (nhds hi) := by
  let B := fun j : ℕ => hi - (hi - lo) * (1 / ((j : ℝ) + 1))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j k hjk
    have hjk' : (j : ℝ) + 1 < (k : ℝ) + 1 := add_lt_add_of_lt_of_le
      (by exact_mod_cast hjk) le_rfl
    have hr := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1)
      (by positivity : 0 < (j : ℝ) + 1) hjk'
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hr (sub_pos.mpr hlo)) hi
  · intro j
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have h₁ : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one hj).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h₂ : 0 < (hi - lo) * (1 / ((j : ℝ) + 1)) :=
      mul_pos (sub_pos.mpr hlo) (one_div_pos.mpr hj)
    exact ⟨by dsimp [B]; linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hlo.le)],
      sub_lt_self _ h₂⟩
  · have hz : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [B] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hz :
      Tendsto (fun j : ℕ => (hi - lo) * (1 / ((j : ℝ) + 1))) atTop (nhds ((hi - lo) * 0)))

/-- The finite-recurrence argument requires only stable payments and the normalized cost bound. -/
theorem exists_additamentCorePlus_droop_of_systems (E : Election n m) {φ : ℝ}
    (hφ : E.IsPhantom φ)
    (hfamily : ∀ r : ℝ, 0 < r →
      ∃ (W : Finset (Fin m)) (P : PaymentSystem E r W (E.phantomReserve φ W)),
        r * E.costOf W ≤ n ∧ P.Stable (fun _ => 1)) :
    ∃ W, E.feasible W ∧
      ∀ X, W ⊆ X → E.feasible X → E.additamentCorePlus .droop 1 X := by
  classical
  by_cases hall : E.feasible univ
  · refine ⟨univ, hall, fun X hX _ => ?_⟩
    have hx : X = univ := Subset.antisymm (subset_univ X) hX
    rw [hx]
    exact univ_additamentCorePlus hall
  obtain ⟨B, _, hB, htendsto⟩ := exists_budget_approach (E.budget_lt_leastInfeasibleCost hall)
  let rates := fun j => (n : ℝ) / B j
  have hbpos (j) : 0 < B j := E.budget_pos.trans_le (hB j).1
  have hn : (0 : ℝ) < n := by exact_mod_cast E.voters_pos
  have hs (j : ℕ) : ∃ (X : Finset (Fin m))
      (P : PaymentSystem E (rates j) X (E.phantomReserve φ X)),
      rates j * E.costOf X ≤ n ∧ P.Stable (fun _ => 1) :=
    hfamily _ (div_pos hn (hbpos j))
  choose X P hcap hstable using hs
  obtain ⟨W, hW⟩ := frequently_exists.mp
    (Frequently.of_forall (f := atTop) (fun j : ℕ => show ∃ W, X j = W from ⟨X j, rfl⟩))
  have hfeas : E.feasible W := by
    obtain ⟨j, hj⟩ := hW.exists
    have hs := hcap j
    rw [hj] at hs
    have hdiv : ((n : ℝ) * E.costOf W) / B j ≤ n := by
      simpa only [rates, div_mul_eq_mul_div] using hs
    have hprod := (div_le_iff₀ (hbpos j)).mp hdiv
    have hcost : E.costOf W ≤ B j := le_of_not_gt (fun hlt =>
      (not_lt_of_ge hprod) (mul_lt_mul_of_pos_left hlt hn))
    exact E.feasible_of_costOf_lt_leastInfeasibleCost (hcost.trans_lt (hB j).2)
  have hlim : Tendsto rates atTop (nhds (E.rate .droop)) :=
    tendsto_const_nhds.div htendsto
      (E.budget_pos.trans (E.budget_lt_leastInfeasibleCost hall)).ne'
  refine ⟨W, hfeas, droop_limit_of_stable_systems hφ hfeas hlim (hW.mono ?_)⟩
  intro j hj
  rw [← hj]
  exact ⟨P j, hstable j⟩

theorem exists_additamentCorePlus_droop (E : Election n m) :
    ∃ W, E.feasible W ∧
      ∀ X, W ⊆ X → E.feasible X → E.additamentCorePlus .droop 1 X := by
  obtain ⟨φ, hφ⟩ := E.exists_phantom
  apply exists_additamentCorePlus_droop_of_systems E hφ
  intro rate hrate
  obtain ⟨W, P, hP⟩ := exists_orderedWinner E hrate.le hφ
  exact ⟨W, P, orderedWinner_cost_bound hφ hP, orderedWinner_stable hφ hP⟩

end AdditamentPB
