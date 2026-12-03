import CutEvalTradeoff.Lower.HardRun

/-! Total-query lower bounds for approximate proportionality. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff

open FairDivision.Cake FairDivision.Cake.PieceMass FairDivision.Cake.DivisionGeometry
open Lower MeasureTheory
open RandomizedProportionalCake.ValueTree
open RandomizedProportionalCake.DeterministicHardRun

private theorem approximate_shifted_lower (kind : Kind) (ε s ρ : ℝ)
    (hScale : |s| < 1) (hρ : 0 < ρ)
    (hSign : match kind with | .cake => 0 ≤ s | .burntCake => s ≤ 0)
    (m κ : ℕ) (hm : 0 < m) (hκ : 0 < κ)
    (packing : ∀ n : ℕ, 32 * κ ≤ n → 4 ≤ n / m →
      ∀ profile : NormalizedProfile n, DensityBand (1 - |s|) (1 + |s|) profile →
      ∀ D : Division n, D.Complete → ApproxProportional ε D kind profile →
        ∃ candidates : Finset (Fin n), n ≤ κ * candidates.card ∧
          ∀ i ∈ candidates, pieceWidth D i ≤ 2 / ((n / m : ℕ) : ℝ) ∧
            CandidateLength n kind ε (tilt s (ρ / 4)) (pieceWidth D i)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : DetProtocol n,
        DetSolves p (fun _ => True) kind ε (fun _ _ => True) →
        ∃ profile policy h D, policy.Legal (cakeProfile profile) ∧
          DetReturns p profile policy h D ∧ c * nLogN n ≤ (h.length : ℝ) := by
  obtain ⟨C₀, hC₀, hsmall₀⟩ := smallDensityConstant ρ hρ
  let C : ℕ := ⌈C₀⌉₊
  have hCeil : C₀ ≤ (C : ℝ) := Nat.le_ceil C₀
  have hCR : (0 : ℝ) < C := by linarith only [hC₀, hCeil]
  have hC : 0 < C := by exact_mod_cast hCR
  obtain ⟨c, hc, M, hM, hGrowth⟩ := hard_cutoff_growth m C κ hm hC hκ
  let leastDepth := max (4 * C) ⌈8 * (C : ℝ) / (1 - |s|)⌉₊
  let N := max M (max (32 * κ) (m * 4 * 3 ^ leastDepth))
  refine ⟨c, hc, N, hM.trans (le_max_left _ _), fun n hn p hSolves => ?_⟩
  have hM' : M ≤ n := (le_max_left _ _).trans hn
  have hnBig : 32 * κ ≤ n := ((le_max_left _ _).trans (le_max_right M _)).trans hn
  have hn₀ : 0 < n := (by positivity : 0 < 32 * κ).trans_le hnBig
  have hDepthReq : m * 4 * 3 ^ leastDepth ≤ n :=
    ((le_max_right (32 * κ) _).trans (le_max_right M _)).trans hn
  let grid := n / m
  have hGrid : 4 ≤ grid := (Nat.le_div_iff_mul_le hm).mpr (by
    have hp : 1 ≤ (3 : ℕ) ^ leastDepth := Nat.succ_le_of_lt (by positivity)
    have hM₁ := Nat.mul_le_mul_left (m * 4) hp
    rw [mul_one] at hM₁
    exact (by simpa only [mul_comm m 4] using hM₁.trans hDepthReq))
  have hDepth := grid_depth_ge m n leastDepth hm hDepthReq
  have hd₄ : 4 * C ≤ hardTreeDepth grid := (le_max_left _ _).trans hDepth
  have hdR : 4 * (C : ℝ) ≤ hardTreeDepth grid := by exact_mod_cast hd₄
  have hDepthPos : 0 < (hardTreeDepth grid : ℝ) := by linarith only [hdR, hCR]
  have hRatio : 8 * (C : ℝ) / (1 - |s|) ≤ (hardTreeDepth grid : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hDepth))
  let P : Parameters := ⟨hardTreeDepth grid, C, hC₀.trans hCeil, hdR⟩
  have hAdmissible : ScaleAdmissible P s := by
    refine ⟨hScale, ?_⟩
    change 8 * ((C : ℝ) / (hardTreeDepth grid : ℝ)) ≤ 1 - |s|
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDepthPos).mpr
    simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hScale)).mp hRatio
  have hSmall : Real.exp (1 / 16 - 15 * P.C / 32) < ρ / 4 :=
    (Real.exp_le_exp.mpr (show 1 / 16 - 15 * P.C / 32 ≤ 1 / 16 - 15 * C₀ / 32 by
      change 1 / 16 - 15 * (C : ℝ) / 32 ≤ _
      linarith only [hCeil])).trans_lt hsmall₀
  obtain ⟨profile, policy, h, D, _, hLegal, hRet, hCount⟩ :=
    shifted_hard_run p P s hAdmissible kind ε hSign (fun _ => True)
      (fun _ _ => True.intro) hSolves
      (fun h D hReturn hFollows hSuccess hCompat => by
        obtain ⟨D', hD', hCount', hCorrect⟩ := exists_compressed_division_unrestricted hn₀
          p kind ε h D hReturn hFollows hSuccess (hCompat.imp fun _ h => h.2) hSolves
        exact ⟨D', hD', hCount', fun profile _ hTrace => hCorrect profile hTrace⟩)
      grid C κ hGrid hC hκ rfl rfl hnBig ρ hSmall (packing n hnBig hGrid)
  exact ⟨profile, policy, h, D, hLegal, hRet,
    (hGrowth n hM').trans (by exact_mod_cast hCount)⟩

private theorem approx_burnt_packing {n grid κ : ℕ} (hn : 0 < n) (hGrid : 0 < grid)
    (ε α a T : ℝ) (hα : α < 1) (hT : T < 1) (ha : 0 ≤ a)
    (hDefect : 1 + ε < a * T)
    (hCap : (1 + ε) / (1 - α) - T ≤ (κ : ℝ) * (1 - T))
    (hGridWidth : (grid : ℝ) * ((1 + ε) / (1 - α)) ≤ n)
    (profile : NormalizedProfile n) (hBand : DensityBand (1 - α) (1 + α) profile)
    (D : Division n) (hD : D.Complete) (hFair : ApproxProportional ε D .burntCake profile) :
    ∃ candidates : Finset (Fin n), n ≤ κ * candidates.card ∧
      ∀ i ∈ candidates, pieceWidth D i ≤ 2 / (grid : ℝ) ∧
        CandidateLength n .burntCake ε a (pieceWidth D i) := by
  classical
  let U := (1 + ε) / (1 - α)
  let W : Fin n → ℝ := fun i => n * pieceWidth D i
  let x : Fin n → ℝ := fun i => 1 - W i
  let S := Finset.univ.filter (fun i => x i ≤ 1 - T)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hGridR : (0 : ℝ) < grid := by exact_mod_cast hGrid
  have hW : ∑ i, W i = n := by simp [W, ← Finset.mul_sum, sum_pieceWidth D hD]
  have hSum : ∑ i, x i = 0 := by simp [x, Finset.sum_sub_distrib, hW]
  have hUpper (i : Fin n) : W i ≤ U := by
    have hmass := (hBand i (D.piece i) (measurableSet_piece D i)).1
    have hf : (cakeProfile profile i).measure.real (D.piece i) ≤ (1 + ε) / (n : ℝ) := hFair i
    have hL := hmass.trans hf
    change (1 - α) * pieceWidth D i ≤ (1 + ε) / (n : ℝ) at hL
    have h := (le_div_iff₀ hnR).mp hL
    change W i ≤ (1 + ε) / (1 - α)
    apply (le_div_iff₀ (sub_pos.mpr hα)).mpr
    dsimp [W]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  have hLower (i : Fin n) : -(U - 1) ≤ x i := by dsimp [x]; linarith only [hUpper i]
  have hp := packing_candidates x (U - 1) (1 - T) hLower hSum
  refine ⟨S, ?_, fun i hi => ?_⟩
  · have hc : (n : ℝ) ≤ (κ : ℝ) * S.card := by
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr hT)).mp
      have hm : (1 - T) * (n : ℝ) ≤ (U - T) * (S.card : ℝ) := by
        change (1 - T) * (n : ℝ) ≤ (U - 1 + (1 - T)) * (S.card : ℝ) at hp
        linarith only [hp]
      have hafter := mul_le_mul_of_nonneg_right
        (show U - T ≤ (κ : ℝ) * (1 - T) from hCap) (Nat.cast_nonneg S.card)
      linarith only [hm, hafter]
    exact_mod_cast hc
  · have hi' := (Finset.mem_filter.mp hi).2
    have hWlower : T ≤ W i := by dsimp [x] at hi'; linarith only [hi']
    refine ⟨?_, ?_⟩
    · apply (le_div_iff₀ hGridR).mpr
      apply (mul_le_mul_iff_left₀ hnR).mp
      have h := mul_le_mul_of_nonneg_left (hUpper i) hGridR.le
      change (grid : ℝ) * W i ≤ (grid : ℝ) * U at h
      have h' := h.trans (show (grid : ℝ) * U ≤ n from hGridWidth)
      dsimp [W] at h'
      linarith only [h', hnR]
    · change (1 + ε) / (n : ℝ) < a * pieceWidth D i
      apply (div_lt_iff₀ hnR).mpr
      have h := hDefect.trans_le (mul_le_mul_of_nonneg_left hWlower ha)
      dsimp [W] at h
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h

theorem approximate_total_query_lower (kind : Kind) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : DetProtocol n,
        DetSolves p (fun _ => True) kind ε (fun _ _ => True) →
        ∃ profile policy h D, policy.Legal (cakeProfile profile) ∧
          DetReturns p profile policy h D ∧ c * nLogN n ≤ (h.length : ℝ) := by
  cases kind with
  | cake =>
    let r := 1 - ε
    have hR : 0 < r := sub_pos.mpr hε'
    let s := 1 - r / 8
    have hs₀ : 0 ≤ s := by dsimp [s, r]; linarith only [hε]
    have hS : |s| < 1 := by rw [abs_of_nonneg hs₀]; dsimp [s]; linarith only [hR]
    apply approximate_shifted_lower .cake ε s (r / 2) hS (by positivity) hs₀ 1 2
      (by decide) (by decide)
    intro n hn _ profile _ D hD _
    have hn₀ : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    refine ⟨narrowGoodsOwners D, narrowGoodsOwners_card_ge hn₀ D hD, fun i hi => ?_⟩
    have hL := (Finset.mem_filter.mp hi).2
    have hCoef : tilt s (r / 2 / 4) ≤ r / 4 := by
      unfold tilt s
      nlinarith only [sq_nonneg r]
    refine ⟨by simpa only [Nat.div_one] using hL, ?_⟩
    change tilt s (r / 2 / 4) * pieceWidth D i < r / (n : ℝ)
    calc
      _ ≤ r / 4 * pieceWidth D i := mul_le_mul_of_nonneg_right hCoef measureReal_nonneg
      _ ≤ r / 4 * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (r / 2) / n := by ring
      _ < _ := div_lt_div_of_pos_right (by linarith only [hR]) hnR
  | burntCake =>
    let α := (1 + ε) / 2
    have hα₀ : 0 < α := by dsimp [α]; linarith only [hε]
    have hα₁ : α < 1 := by dsimp [α]; linarith only [hε']
    have hαε : ε < α := by dsimp [α]; linarith only [hε']
    let ρ := 2 * (α - ε) / α
    have hρ : 0 < ρ := div_pos (mul_pos (by norm_num) (sub_pos.mpr hαε)) hα₀
    let a := tilt (-α) (ρ / 4)
    have haEq : a = 1 + (α + ε) / 2 := by
      dsimp [a, ρ, tilt]
      field_simp [hα₀.ne']
      ring
    have ha : 0 < a := by rw [haEq]; linarith only [hα₀, hε]
    have hGap : 1 + ε < a := by rw [haEq]; linarith only [hαε]
    let T := ((1 + ε) / a + 1) / 2
    have hT : T < 1 := by
      have ht : (1 + ε) / a < 1 := (div_lt_one ha).mpr hGap
      dsimp [T]
      linarith only [ht]
    have hDefect : 1 + ε < a * T := by
      have haT : a * T = ((1 + ε) + a) / 2 := by
        dsimp [T]
        field_simp [ha.ne']
      rw [haT]
      linarith only [hGap]
    let U := (1 + ε) / (1 - α)
    let m : ℕ := max 1 ⌈U⌉₊
    let κ : ℕ := max 1 ⌈(U - T) / (1 - T)⌉₊
    have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hκ : 0 < κ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hU : U ≤ (m : ℝ) := (Nat.le_ceil U).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hC : U - T ≤ (κ : ℝ) * (1 - T) :=
      (div_le_iff₀ (sub_pos.mpr hT)).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
    have hScale : |-α| < 1 := by rwa [abs_neg, abs_of_pos hα₀]
    apply approximate_shifted_lower .burntCake ε (-α) ρ hScale hρ (neg_nonpos.mpr hα₀.le)
      m κ hm hκ
    intro n hn hGrid profile hBand D hD hFair
    have hn₀ : 0 < n := (by positivity : 0 < 32 * κ).trans_le hn
    have hWidth : ((n / m : ℕ) : ℝ) * U ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)).trans
        (by exact_mod_cast Nat.div_mul_le_self n m)
    have hBand' : DensityBand (1 - α) (1 + α) profile := by
      simpa only [abs_neg, abs_of_pos hα₀] using hBand
    exact approx_burnt_packing hn₀ (by omega) ε α a T hα₁ hT ha.le hDefect hC
      hWidth profile hBand' D hD hFair

end CutEvalTradeoff
