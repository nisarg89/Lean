import CutEvalTradeoff.Lower.HardRun

/-! Uniform in the similarity parameter, with arbitrary output endpoints. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff

open FairDivision.Cake FairDivision.Cake.PieceMass FairDivision.Cake.DivisionGeometry
open Lower MeasureTheory
open RandomizedProportionalCake.ValueTree
open RandomizedProportionalCake.ValueTreeReplay (Ledger)
open RandomizedProportionalCake.DeterministicHardRun (hardTreeDepth)

private def signedScale (kind : Kind) (α : ℝ) : ℝ :=
  match kind with
  | .cake => α
  | .burntCake => -α

private theorem signedScale_abs (kind : Kind) {α : ℝ} (hα : 0 ≤ α) :
    |signedScale kind α| = α := by
  cases kind <;> simp [signedScale, abs_of_nonneg hα]

private theorem signedScale_sign (kind : Kind) {α : ℝ} (hα : 0 ≤ α) :
    match kind with
    | .cake => 0 ≤ signedScale kind α
    | .burntCake => signedScale kind α ≤ 0 := by
  cases kind
  · exact hα
  · exact neg_nonpos.mpr hα

private theorem similar_of_band {n : ℕ} {ε α : ℝ} (hε : 0 < ε)
    (hα : α * (2 + ε) ≤ ε) (profile : NormalizedProfile n)
    (hBand : DensityBand (1 - α) (1 + α) profile) :
    KSimilar (1 + ε) Finset.univ profile := by
  intro i _ j _ S hS
  have hp : 0 ≤ 1 + ε := by linarith only [hε]
  have hcoef : 1 + α ≤ (1 + ε) * (1 - α) := by linarith only [hα]
  apply (hBand i S hS).2.trans
  calc
    _ ≤ ((1 + ε) * (1 - α)) * (volume : Measure Point).real S :=
      mul_le_mul_of_nonneg_right hcoef measureReal_nonneg
    _ = _ * ((1 - α) * (volume : Measure Point).real S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hBand j S hS).1 hp

private theorem near_packing {n : ℕ} (hn : 0 < n) (kind : Kind) {α : ℝ}
    (hα : 0 < α) (hSmall : α ≤ 1 / 2)
    (profile : NormalizedProfile n)
    (hBand : DensityBand (1 - α) (1 + α) profile)
    (D : Division n) (hD : D.Complete) (hFair : ApproxProportional 0 D kind profile) :
    ∃ candidates : Finset (Fin n), n ≤ 9 * candidates.card ∧
      ∀ i ∈ candidates, pieceWidth D i ≤ 2 / (n : ℝ) ∧
        CandidateLength n kind 0 (tilt (signedScale kind α) ((2 : ℝ) / 4)) (pieceWidth D i) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let W : Fin n → ℝ := fun i => n * pieceWidth D i
  have hW : ∑ i, W i = n := by simp [W, ← Finset.mul_sum, sum_pieceWidth D hD]
  cases kind with
  | cake =>
    let x : Fin n → ℝ := fun i => W i - 1
    let S := Finset.univ.filter (fun i => x i ≤ α / 4)
    have hSum : ∑ i, x i = 0 := by simp [x, Finset.sum_sub_distrib, hW]
    have hLower (i : Fin n) : -α ≤ x i := by
      have hmass := (hBand i (D.piece i) (measurableSet_piece D i)).2
      have hf : 1 / (n : ℝ) ≤ (cakeProfile profile i).measure.real (D.piece i) := by
        simpa [ApproxProportional] using hFair i
      have hL := hf.trans hmass
      have hL' : 1 ≤ (1 + α) * W i := by
        change 1 / (n : ℝ) ≤ (1 + α) * pieceWidth D i at hL
        have h := mul_le_mul_of_nonneg_right hL hnR.le
        have hOne : 1 / (n : ℝ) * n = 1 := by field_simp
        rwa [hOne, show (1 + α) * pieceWidth D i * n = (1 + α) * W i by dsimp [W]; ring] at h
      have hShort : 1 - α ≤ W i := by
        apply (mul_le_mul_iff_right₀ (by linarith only [hα] : 0 < 1 + α)).mp
        nlinarith only [hL', sq_nonneg α]
      dsimp [x]
      linarith only [hShort]
    have hp := packing_candidates x α (α / 4) hLower hSum
    refine ⟨S, ?_, fun i hi => ?_⟩
    · have h : (n : ℝ) ≤ 5 * (S.card : ℝ) := by
        apply (mul_le_mul_iff_right₀ hα).mp
        change α / 4 * (n : ℝ) ≤ (α + α / 4) * (S.card : ℝ) at hp
        linarith only [hp]
      exact (by exact_mod_cast h : n ≤ 5 * S.card).trans (by omega)
    · have h := (Finset.mem_filter.mp hi).2
      have hWupper : W i ≤ 1 + α / 4 := by dsimp [x] at h; linarith only [h]
      have hlen : pieceWidth D i ≤ 2 / (n : ℝ) := (le_div_iff₀ hnR).mpr (by
        rw [mul_comm]
        change W i ≤ 2
        linarith only [hWupper, hSmall])
      refine ⟨hlen, ?_⟩
      change tilt α ((2 : ℝ) / 4) * pieceWidth D i < (1 - 0) / n
      apply (lt_div_iff₀ hnR).mpr
      rw [show tilt α ((2 : ℝ) / 4) = 1 - α / 2 by unfold tilt; ring]
      have hscale := mul_le_mul_of_nonneg_left hWupper (by linarith only [hSmall] :
        0 ≤ 1 - α / 2)
      have hDifference : (1 - α / 2) * (1 + α / 4) < 1 := by
        nlinarith only [hα, sq_nonneg α]
      have h := hscale.trans_lt hDifference
      dsimp [W] at h
      calc
        _ = (1 - α / 2) * (n * pieceWidth D i) := by ring
        _ < _ := by linarith only [h]
  | burntCake =>
    let x : Fin n → ℝ := fun i => 1 - W i
    let S := Finset.univ.filter (fun i => x i ≤ α / 4)
    have hSum : ∑ i, x i = 0 := by simp [x, Finset.sum_sub_distrib, hW]
    have hUpper (i : Fin n) : W i ≤ 1 + 2 * α := by
      have hmass := (hBand i (D.piece i) (measurableSet_piece D i)).1
      have hf : (cakeProfile profile i).measure.real (D.piece i) ≤ 1 / (n : ℝ) := by
        simpa [ApproxProportional] using hFair i
      have hL := hmass.trans hf
      have hL' : (1 - α) * W i ≤ 1 := by
        change (1 - α) * pieceWidth D i ≤ 1 / (n : ℝ) at hL
        have h := mul_le_mul_of_nonneg_right hL hnR.le
        have hOne : 1 / (n : ℝ) * n = 1 := by field_simp
        rwa [hOne, show (1 - α) * pieceWidth D i * n = (1 - α) * W i by dsimp [W]; ring] at h
      apply (mul_le_mul_iff_right₀ (by linarith only [hSmall] : 0 < 1 - α)).mp
      nlinarith only [hL', mul_le_mul_of_nonneg_left hSmall hα.le]
    have hLower (i : Fin n) : -(2 * α) ≤ x i := by
      dsimp [x]
      linarith only [hUpper i]
    have hp := packing_candidates x (2 * α) (α / 4) hLower hSum
    refine ⟨S, ?_, fun i hi => ?_⟩
    · have h : (n : ℝ) ≤ 9 * (S.card : ℝ) := by
        apply (mul_le_mul_iff_right₀ hα).mp
        change α / 4 * (n : ℝ) ≤ (2 * α + α / 4) * (S.card : ℝ) at hp
        linarith only [hp]
      exact_mod_cast h
    · have h := (Finset.mem_filter.mp hi).2
      have hWlower : 1 - α / 4 ≤ W i := by dsimp [x] at h; linarith only [h]
      have hlen : pieceWidth D i ≤ 2 / (n : ℝ) := (le_div_iff₀ hnR).mpr (by
        rw [mul_comm]
        change W i ≤ 2
        linarith only [hUpper i, hSmall])
      refine ⟨hlen, ?_⟩
      change (1 + 0) / (n : ℝ) < tilt (-α) ((2 : ℝ) / 4) * pieceWidth D i
      apply (div_lt_iff₀ hnR).mpr
      rw [show tilt (-α) ((2 : ℝ) / 4) = 1 + α / 2 by unfold tilt; ring]
      have hscale := mul_le_mul_of_nonneg_left hWlower (by linarith only [hα] :
        0 ≤ 1 + α / 2)
      have hDifference : 1 < (1 + α / 2) * (1 - α / 4) := by
        nlinarith only [hα, mul_le_mul_of_nonneg_left hSmall hα.le]
      have h := hDifference.trans_le hscale
      dsimp [W] at h
      calc
        _ < (1 + α / 2) * (n * pieceWidth D i) := by linarith only [h]
        _ = _ := by ring

theorem near_uniform_lower : NearUniformLower := by
  obtain ⟨C₀, hC₀, hsmall₀⟩ := smallDensityConstant 2 (by norm_num)
  let C : ℕ := ⌈C₀⌉₊
  have hCeil : C₀ ≤ (C : ℝ) := Nat.le_ceil C₀
  have hC : 0 < C := by
    have h : (0 : ℝ) < C := by linarith only [hC₀, hCeil]
    exact_mod_cast h
  obtain ⟨c, hc, M, hM, hGrowth⟩ := hard_cutoff_growth 1 C 9 (by decide) hC (by decide)
  let N := max M (max (32 * 9) (4 * 3 ^ (16 * C)))
  refine ⟨c, hc, N, hM.trans (le_max_left _ _), fun ε hε kind n hn p hSolves => ?_⟩
  have hM' : M ≤ n := (le_max_left _ _).trans hn
  have hnBig : 32 * 9 ≤ n := ((le_max_left _ _).trans (le_max_right M _)).trans hn
  have hn₀ : 0 < n := by omega
  have hGrid : 4 ≤ n := by omega
  have hGridDepth : 16 * C ≤ hardTreeDepth n := by
    have hN₁ : 4 * 3 ^ (16 * C) ≤ n :=
      ((le_max_right (32 * 9) _).trans (le_max_right M _)).trans hn
    simpa [Nat.div_one] using grid_depth_ge 1 n (16 * C) (by decide) (by simpa using hN₁)
  have hdR : 16 * (C : ℝ) ≤ hardTreeDepth n := by exact_mod_cast hGridDepth
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hDepth : 0 < (hardTreeDepth n : ℝ) := by linarith only [hdR, hCR]
  let P : Parameters := ⟨hardTreeDepth n, C, hC₀.trans hCeil, by linarith only [hdR, hCR]⟩
  let α := min (1 / 2) (ε / (2 + ε))
  have hDenom : 0 < 2 + ε := by linarith only [hε]
  have hα : 0 < α := lt_min (by norm_num) (div_pos hε hDenom)
  have hαSmall : α ≤ 1 / 2 := min_le_left _ _
  have hαSim : α * (2 + ε) ≤ ε :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hDenom.le).trans_eq
      (div_mul_cancel₀ ε hDenom.ne')
  let s := signedScale kind α
  have hAbs : |s| = α := signedScale_abs kind hα.le
  have hScale : ScaleAdmissible P s := by
    constructor
    · rw [hAbs]
      linarith only [hαSmall]
    · rw [hAbs]
      change 8 * ((C : ℝ) / (hardTreeDepth n : ℝ)) ≤ 1 - α
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hDepth).mpr
      have hProd := mul_le_mul_of_nonneg_right hαSmall hDepth.le
      linarith only [hProd, hdR]
  have hSign := signedScale_sign kind hα.le
  have hSmall : Real.exp (1 / 16 - 15 * P.C / 32) < (2 : ℝ) / 4 :=
    (Real.exp_le_exp.mpr (show 1 / 16 - 15 * P.C / 32 ≤ 1 / 16 - 15 * C₀ / 32 by
      change 1 / 16 - 15 * (C : ℝ) / 32 ≤ _
      linarith only [hCeil])).trans_lt hsmall₀
  have hSimilar (L : Ledger P n) (E : ShiftedCompletion L s) :
      KSimilar (1 + ε) Finset.univ E.profile :=
    similar_of_band hε hαSim E.profile (by simpa only [hAbs] using E.density_band)
  obtain ⟨profile, policy, h, D, hSim, hLegal, hRet, hCount⟩ :=
    shifted_hard_run p P s hScale kind 0 hSign
      (KSimilar (1 + ε) Finset.univ) hSimilar hSolves
      (fun h D hReturn hFollows hSuccess hCompat => exists_compressed_division hn₀
        (1 + ε) (by linarith only [hε]) p kind 0 h D hReturn hFollows hSuccess hCompat hSolves)
      n C 9 hGrid hC (by decide) rfl rfl hnBig 2 hSmall
      (fun profile hBand D hD hFair => near_packing hn₀ kind hα hαSmall profile
        (by simpa only [hAbs] using hBand) D hD hFair)
  have hLower := hGrowth n hM'
  rw [Nat.div_one] at hLower
  exact ⟨profile, policy, h, D, hSim, hLegal, hRet, hLower.trans (by exact_mod_cast hCount)⟩

end CutEvalTradeoff
