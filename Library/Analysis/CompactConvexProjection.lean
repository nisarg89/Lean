/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: QICLean contributors
-/
import FixedPointTheorems.brouwer
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Projection contract from QICLean and the variational inequality used in the
fractional calibration. -/

open scoped BigOperators RealInnerProductSpace Topology

namespace CompactConvex

private theorem exists_metricProjection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (x : E) :
    ∃ p ∈ K, IsMinOn (fun z : E => ‖x - z‖ ^ 2) K p := by
  exact hK_comp.exists_isMinOn hK_ne (by fun_prop)

/-- A nearest point in a nonempty compact set, chosen by minimizing squared distance. -/
noncomputable def metricProjection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (x : E) : E :=
  Classical.choose (exists_metricProjection K hK_comp hK_ne x)

theorem metricProjection_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (x : E) :
    metricProjection K hK_comp hK_ne x ∈ K :=
  (Classical.choose_spec (exists_metricProjection K hK_comp hK_ne x)).1

theorem metricProjection_isMinOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (x : E) :
    IsMinOn (fun z : E => ‖x - z‖ ^ 2) K (metricProjection K hK_comp hK_ne x) :=
  (Classical.choose_spec (exists_metricProjection K hK_comp hK_ne x)).2

/-- The variational inequality obeyed by a squared-distance minimizer on a convex set. -/
theorem nearest_inner_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {x p y : E}
    (hp : p ∈ K) (hmin : IsMinOn (fun z : E => ‖x - z‖ ^ 2) K p) (hy : y ∈ K) :
    inner ℝ (x - p) (y - p) ≤ 0 := by
  have htangent : y - p ∈ posTangentConeAt K p :=
    sub_mem_posTangentConeAt_of_segment_subset (hK_conv.segment_subset hp hy)
  have hderiv := ((hasFDerivAt_id p).const_sub x).norm_sq
  have hnonneg :=
    hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hderiv.hasFDerivWithinAt htangent
  have hxp : inner ℝ x (y - p) ≤ inner ℝ p (y - p) := by
    simpa [smul_apply, ContinuousLinearMap.comp_apply] using hnonneg
  rw [inner_sub_left]
  exact sub_nonpos.mpr hxp

/-- Metric projection onto a compact convex set is nonexpansive. -/
theorem metricProjection_norm_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (x y : E) :
    ‖metricProjection K hK_comp hK_ne x - metricProjection K hK_comp hK_ne y‖ ≤
      ‖x - y‖ := by
  let p := metricProjection K hK_comp hK_ne x
  let q := metricProjection K hK_comp hK_ne y
  have hp : p ∈ K := metricProjection_mem K hK_comp hK_ne x
  have hq : q ∈ K := metricProjection_mem K hK_comp hK_ne y
  have hx := nearest_inner_nonpos hK_conv hp
    (metricProjection_isMinOn K hK_comp hK_ne x) hq
  have hy := nearest_inner_nonpos hK_conv hq
    (metricProjection_isMinOn K hK_comp hK_ne y) hp
  have hx' : 0 ≤ inner ℝ (x - p) (p - q) := by
    rw [show q - p = -(p - q) by abel, inner_neg_right] at hx
    linarith
  have hy' : inner ℝ (y - q) (p - q) ≤ 0 := hy
  have hinner : ‖p - q‖ * ‖p - q‖ ≤ inner ℝ (x - y) (p - q) := by
    rw [← real_inner_self_eq_norm_mul_norm]
    rw [show x - y = (x - p) + (p - q) - (y - q) by abel]
    nth_rewrite 2 [inner_sub_left]
    rw [inner_add_left]
    linarith
  have hmul : ‖p - q‖ * ‖p - q‖ ≤ ‖x - y‖ * ‖p - q‖ :=
    hinner.trans (real_inner_le_norm (x - y) (p - q))
  change ‖p - q‖ ≤ ‖x - y‖
  by_cases hpq : p = q
  · simp [hpq]
  · have hpq_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    nlinarith

theorem metricProjection_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) :
    LipschitzWith 1 (metricProjection K hK_comp hK_ne) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    metricProjection_norm_sub_le K hK_comp hK_ne hK_conv x y

theorem continuous_metricProjection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) :
    Continuous (metricProjection K hK_comp hK_ne) :=
  (metricProjection_lipschitzWith K hK_comp hK_ne hK_conv).continuous

/-- A continuous vector field has a solution of its variational inequality on a
nonempty compact convex domain in a finite-dimensional real inner-product space. -/
theorem exists_inner_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    {Γ : E → E} (hΓ : ContinuousOn Γ K) :
    ∃ y ∈ K, ∀ z ∈ K, inner ℝ (Γ y) (z - y) ≤ 0 := by
  let f : C(K, K) :=
    { toFun := fun x => ⟨metricProjection K hK_comp hK_ne ((x : E) + Γ x),
        metricProjection_mem K hK_comp hK_ne _⟩
      continuous_toFun := ((continuous_metricProjection K hK_comp hK_ne hK_conv).comp
        (continuous_subtype_val.add (continuousOn_iff_continuous_domRestrict.mp hΓ))).subtype_mk _ }
  obtain ⟨y, hy⟩ := brouwer_fixed_point K hK_conv hK_comp hK_ne f
  have hproj : metricProjection K hK_comp hK_ne ((y : E) + Γ y) = y :=
    congrArg Subtype.val hy
  refine ⟨y, y.property, fun z hz => ?_⟩
  have hopt := nearest_inner_nonpos hK_conv
    (metricProjection_mem K hK_comp hK_ne ((y : E) + Γ y))
    (metricProjection_isMinOn K hK_comp hK_ne ((y : E) + Γ y)) hz
  rwa [hproj, add_sub_cancel_left] at hopt

/-- Coordinate form of the variational inequality on a finite real cube or
other compact convex domain. -/
theorem exists_sum_mul_sub_nonpos {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    {Γ : (ι → ℝ) → (ι → ℝ)} (hΓ : ContinuousOn Γ K) :
    ∃ y ∈ K, ∀ z ∈ K, (∑ i, Γ y i * (z i - y i)) ≤ 0 := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let K' := e ⁻¹' K
  have hcomp : IsCompact K' := by
    change IsCompact (e ⁻¹' K)
    rw [show e ⁻¹' K = e.symm '' K by
      ext x
      constructor
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa only [Set.mem_preimage, e.apply_symm_apply] using hy]
    exact hK_comp.image e.symm.continuous
  obtain ⟨u, hu⟩ := hK_ne
  have hne : K'.Nonempty :=
    ⟨e.symm u, by simpa only [K', Set.mem_preimage, e.apply_symm_apply] using hu⟩
  have hconv : Convex ℝ K' := hK_conv.linear_preimage e.toLinearMap
  have hcont : ContinuousOn (fun x => e.symm (Γ (e x))) K' :=
    e.symm.continuous.comp_continuousOn
      (hΓ.comp e.continuous.continuousOn (fun _ hx => hx))
  obtain ⟨y, hy, h⟩ := exists_inner_nonpos hcomp hne hconv hcont
  refine ⟨e y, hy, fun z hz => ?_⟩
  have h' := h (e.symm z) (by simpa only [K', Set.mem_preimage, e.apply_symm_apply] using hz)
  simpa [e, PiLp.inner_apply, mul_comm] using h'

end CompactConvex
