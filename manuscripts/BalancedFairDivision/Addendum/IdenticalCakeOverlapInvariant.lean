import BalancedFairDivision.Addendum.IdenticalCakeScoreBridge

/-! The item-cell overlaps of a cake piece do not depend on its endpoint representative. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalCakeOverlapInvariant

open Set MeasureTheory
open CakeIdenticalExistence CakePhysicalPieces IdenticalCakeScoreBridge
open FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints

private theorem cellOverlap_eq_clippedLength {index left right : ℝ} (h : left ≤ right) :
    cellOverlap index left right = max (min right (index + 1) - max left index) 0 := by
  simp only [cellOverlap, clipCell, min_def, max_def]
  split_ifs <;> linarith

private theorem cellOverlap_scaled_eq_volume {scale index left right : ℝ} (hs : 0 < scale)
    (h : left ≤ right) :
    cellOverlap index (scale * left) (scale * right) =
      scale * volume.real (Icc left right ∩ Icc (index / scale) ((index + 1) / scale)) := by
  rw [cellOverlap_eq_clippedLength (mul_le_mul_of_nonneg_left h hs.le),
    Icc_inter_Icc, Real.volume_real_Icc]
  change max (min (scale * right) (index + 1) - max (scale * left) index) 0 =
    scale * max (min right ((index + 1) / scale) - max left (index / scale)) 0
  have hcancel (x : ℝ) : scale * (x / scale) = x := by
    rw [mul_comm, div_mul_cancel₀ _ hs.ne']
  rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_min_of_nonneg _ _ hs.le,
    mul_max_of_nonneg _ _ hs.le, hcancel, hcancel]

/-- Real coordinates are the intersection volumes with the corresponding unit-cake cells,
rescaled by `m` to give each item cell length one. -/
theorem parentOverlap_some_eq_volume {m n : ℕ} (p : Parent n 1) (g : Fin m) :
    parentOverlap m p (some g) = (m : ℝ) * volume.real
      (endpointSet p.val.val ∩ Icc ((g.val : ℝ) / m) (((g.val : ℝ) + 1) / m)) := by
  let e := p.val.val
  let cell := Icc ((g.val : ℝ) / m) (((g.val : ℝ) + 1) / m)
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt g.isLt)
  obtain ⟨_, h₁, hsep, h₂, _⟩ := p.val.property
  have hd : AEDisjoint volume (Icc e.1 e.2.1 ∩ cell) (Icc e.2.2.1 e.2.2.2 ∩ cell) := by
    apply measure_mono_null (t := {e.2.1}) _ (measure_singleton e.2.1)
    intro x hx
    exact mem_singleton_iff.mpr (le_antisymm hx.1.1.2 (hsep.trans hx.2.1.1))
  have hfinite (l r : ℝ) : volume (Icc l r ∩ cell) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_left)
  have hmeas : MeasurableSet cell := measurableSet_Icc
  have hadd := measureReal_union₀ (measurableSet_Icc.inter hmeas).nullMeasurableSet hd
    (hfinite e.1 e.2.1) (hfinite e.2.2.1 e.2.2.2)
  change cellOverlap g.val ((m : ℝ) * e.1) ((m : ℝ) * e.2.1) +
    cellOverlap g.val ((m : ℝ) * e.2.2.1) ((m : ℝ) * e.2.2.2) =
      (m : ℝ) * volume.real ((Icc e.1 e.2.1 ∪ Icc e.2.2.1 e.2.2.2) ∩ cell)
  rw [cellOverlap_scaled_eq_volume hm h₁, cellOverlap_scaled_eq_volume hm h₂, ← mul_add,
    union_inter_distrib_right, hadd]

/-- The whole overlap vector, including the constant dummy coordinate, descends through
`project` to physical cake pieces. -/
theorem parentOverlap_eq_of_project_eq {m n : ℕ} {first second : Parent n 1}
    (h : project first = project second) : parentOverlap m first = parentOverlap m second := by
  funext i
  cases i with
  | none => rfl
  | some g =>
    have hp : piece first.val = piece second.val := congrArg Subtype.val h
    have hae : endpointSet first.val.val =ᵐ[volume] endpointSet second.val.val :=
      (mk_eq_mk_iff (cakeSet first.val) (cakeSet second.val)).mp hp
    rw [parentOverlap_some_eq_volume, parentOverlap_some_eq_volume]
    exact congrArg ((m : ℝ) * ·) (measureReal_congr (ae_eq_set_inter hae .rfl))

end BalancedFairDivision.Addendum.IdenticalCakeOverlapInvariant
