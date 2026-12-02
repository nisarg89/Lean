import BalancedFairDivision.Addendum.FourAgentObstructionModel

/-! The compact fundamental cube and estimates for its uniform grids. -/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.BF.Addendum.FourAgentObstruction

open FourAgentTorusAssembly FourAgentObstructionModel

noncomputable def cubeToTorus (x : unitInterval × unitInterval × unitInterval) : ThreeTorus :=
  (((x.1.val / 2 : ℝ) : AddCircle (1 : ℝ)),
    ((x.2.1.val / 2 : ℝ) : AddCircle (1 : ℝ)), (x.2.2.val : AddCircle (2 : ℝ)))

noncomputable def GridValues (f : ThreeTorus → Fin 3 → ℝ) (N i j k : ℕ) : Fin 3 → ℝ :=
  f ((((i : ℝ) / N / 2 : ℝ) : AddCircle (1 : ℝ)),
     (((j : ℝ) / N / 2 : ℝ) : AddCircle (1 : ℝ)),
     (((k : ℝ) / N : ℝ) : AddCircle (2 : ℝ)))

theorem continuous_cubeToTorus : Continuous cubeToTorus := by
  have hChild : Continuous (fun x : unitInterval => ((x.val / 2 : ℝ) : AddCircle (1 : ℝ))) :=
    continuous_quot_mk.comp (continuous_subtype_val.div_const 2)
  have hParent : Continuous (fun x : unitInterval => (x.val : AddCircle (2 : ℝ))) :=
    continuous_quot_mk.comp continuous_subtype_val
  exact (hChild.comp continuous_fst).prodMk
    ((hChild.comp (continuous_fst.comp continuous_snd)).prodMk
      (hParent.comp (continuous_snd.comp continuous_snd)))

private noncomputable def meshPoint {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) : unitInterval :=
  ⟨(k : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hN)).2 (Nat.cast_le.mpr hk)⟩

private theorem meshPoint_dist {N i : ℕ} (hN : 0 < N) (a b : Fin 2)
    (ha : i + a ≤ N) (hb : i + b ≤ N) :
    dist (meshPoint hN ha) (meshPoint hN hb) ≤ 1 / (N : ℝ) := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  change dist (((i + (a : ℕ) : ℕ) : ℝ) / N) (((i + (b : ℕ) : ℕ) : ℝ) / N) ≤ 1 / (N : ℝ)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hNR]
  apply div_le_div_of_nonneg_right _ hNR.le
  push_cast
  have ha₀ : 0 ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb₀ : 0 ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
  have ha₁ : ((a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  have hb₁ : ((b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ b.isLt
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem grid_width_exists (f : C(ThreeTorus, Fin 3 → ℝ)) (h0 : ∀ x, f x ≠ 0) :
    ∃ (N : ℕ) (δ : ℝ), 0 < N ∧ 0 < δ ∧
      (∀ i ≤ N, ∀ j ≤ N, ∀ k ≤ N, δ ≤ ‖GridValues f N i j k‖) ∧
      (∀ i < N, ∀ j < N, ∀ k < N, ∀ (a b c d e g : Fin 2),
        dist (GridValues f N (i + a) (j + b) (k + c))
          (GridValues f N (i + d) (j + e) (k + g)) < δ) := by
  let G := f ∘ cubeToTorus
  have hG : Continuous G := f.continuous.comp continuous_cubeToTorus
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hG.norm.continuousOn
  let δ := ‖G p‖
  have hδ : 0 < δ := norm_pos_iff.mpr (h0 (cubeToTorus p))
  have hmin (q : unitInterval × unitInterval × unitInterval) : δ ≤ ‖G q‖ := hp (Set.mem_univ q)
  obtain ⟨ε, hε, hnear⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hG) δ hδ
  obtain ⟨N, hlarge⟩ := exists_nat_gt (1 / ε)
  have hInv : 0 < 1 / ε := div_pos one_pos hε
  have hNR : 0 < (N : ℝ) := hInv.trans hlarge
  have hN : 0 < N := Nat.cast_pos.mp hNR
  have hMesh : 1 / (N : ℝ) < ε := by
    apply (div_lt_iff₀ hNR).2
    simpa only [mul_comm] using (div_lt_iff₀ hε).1 hlarge
  refine ⟨N, δ, hN, hδ, ?_, ?_⟩
  · intro i hi j hj k hk
    exact hmin (meshPoint hN hi, meshPoint hN hj, meshPoint hN hk)
  · intro i hi j hj k hk a b c d e g
    have ha : i + a ≤ N := by have := a.isLt; omega
    have hb : j + b ≤ N := by have := b.isLt; omega
    have hc : k + c ≤ N := by have := c.isLt; omega
    have hd : i + d ≤ N := by have := d.isLt; omega
    have he : j + e ≤ N := by have := e.isLt; omega
    have hg : k + g ≤ N := by have := g.isLt; omega
    let q := (meshPoint hN ha, meshPoint hN hb, meshPoint hN hc)
    let r := (meshPoint hN hd, meshPoint hN he, meshPoint hN hg)
    have hqr : dist q r ≤ 1 / (N : ℝ) := by
      simp only [q, r, Prod.dist_eq, max_le_iff]
      exact ⟨meshPoint_dist hN a d ha hd, meshPoint_dist hN b e hb he,
        meshPoint_dist hN c g hc hg⟩
    have hclose : dist (G q) (G r) < δ := @hnear q r (hqr.trans_lt hMesh)
    simpa only [G, q, r, Function.comp_apply, cubeToTorus, meshPoint, GridValues] using hclose

end FairDivision.BF.Addendum.FourAgentObstruction
