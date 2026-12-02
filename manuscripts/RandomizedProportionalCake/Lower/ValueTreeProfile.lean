import RandomizedProportionalCake.Lower.ValueTreeDensity
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.MeasureTheory.Group.Measure

/-!
The piecewise affine cumulative distribution and its inverse give the two
instance families. This is the duality of Farhadi–Hajiaghayi, Sections 3–4,
stated for the finite nonatomic measures of the manuscript.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.ValueTree

open FairDivision.Cake

open MeasureTheory Set
open scoped BigOperators ENNReal

def FitsCDF (P : Parameters) (T : Selector) (F : Point ≃o Point) : Prop :=
  Continuous F ∧ Continuous F.symm ∧
  (∀ p : Path, p.length ≤ P.depth → ∀ x : Point, x ∈ physicalCell p ↔ F x ∈ massCell P T p) ∧
  ∀ p : Path, p.length = P.depth → ∀ x ∈ physicalCell p,
    (F x).val = massLeft P T p + density P T p * (x.val - left p)

private def Chart (f : ℝ → ℝ) (l r a b : ℝ) : Prop :=
  StrictMonoOn f (Icc l r) ∧ MapsTo f (Icc l r) (Icc a b) ∧ SurjOn f (Icc l r) (Icc a b)

private theorem chart_endpoints {f : ℝ → ℝ} {l r a b : ℝ}
    (hlr : l ≤ r) (hab : a ≤ b) (hf : Chart f l r a b) : f l = a ∧ f r = b := by
  obtain ⟨x, hx, hxa⟩ := hf.2.2 (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
  obtain ⟨y, hy, hyb⟩ := hf.2.2 (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have hl : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have hr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  exact ⟨le_antisymm ((hf.1.monotoneOn hl hx hx.1).trans_eq hxa) (hf.2.1 hl).1,
    le_antisymm (hf.2.1 hr).2 (hyb ▸ hf.1.monotoneOn hy hr hy.2)⟩

private def glue (m : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ m then f x else g x

private theorem glue_chart {f g : ℝ → ℝ} {l m r a b c : ℝ}
    (hlm : l ≤ m) (hmr : m ≤ r) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : Chart f l m a b) (hg : Chart g m r b c) :
    Chart (glue m f g) l r a c ∧ EqOn (glue m f g) f (Icc l m) ∧
      EqOn (glue m f g) g (Icc m r) := by
  have hf' := (chart_endpoints hlm hab hf).2
  have hg' := (chart_endpoints hmr hbc hg).1
  have hleft : EqOn (glue m f g) f (Icc l m) := fun x hx => ite_eq_left hx.2
  have hright : EqOn (glue m f g) g (Icc m r) := by
    intro x hx
    rcases lt_or_eq_of_le hx.1 with h | rfl
    · exact ite_eq_right (not_le.mpr h)
    · simp only [glue, ite_eq_left le_rfl, hf', hg']
  refine ⟨⟨?_, ?_, ?_⟩, hleft, hright⟩
  · intro x hx y hy hxy
    by_cases hy' : y ≤ m
    · have hx' : x ∈ Icc l m := ⟨hx.1, hxy.le.trans hy'⟩
      have hy'' : y ∈ Icc l m := ⟨hy.1, hy'⟩
      rw [hleft hx', hleft hy'']
      exact hf.1 hx' hy'' hxy
    · have hy'' : y ∈ Icc m r := ⟨(not_le.mp hy').le, hy.2⟩
      by_cases hx' : x ≤ m
      · have hx'' : x ∈ Icc l m := ⟨hx.1, hx'⟩
        rw [hleft hx'', hright hy'']
        exact (hf.2.1 hx'').2.trans_lt
          (hg' ▸ hg.1 (show m ∈ Icc m r from ⟨le_rfl, hmr⟩) hy'' (not_le.mp hy'))
      · have hx'' : x ∈ Icc m r := ⟨(not_le.mp hx').le, hx.2⟩
        rw [hright hx'', hright hy'']
        exact hg.1 hx'' hy'' hxy
  · intro x hx
    by_cases hx' : x ≤ m
    · have h : x ∈ Icc l m := ⟨hx.1, hx'⟩
      rw [hleft h]
      exact Icc_subset_Icc le_rfl hbc (hf.2.1 h)
    · have h : x ∈ Icc m r := ⟨(not_le.mp hx').le, hx.2⟩
      rw [hright h]
      exact Icc_subset_Icc hab le_rfl (hg.2.1 h)
  · intro y hy
    by_cases hy' : y ≤ b
    · obtain ⟨x, hx, hxy⟩ := hf.2.2 (show y ∈ Icc a b from ⟨hy.1, hy'⟩)
      exact ⟨x, Icc_subset_Icc le_rfl hmr hx, (hleft hx).trans hxy⟩
    · obtain ⟨x, hx, hxy⟩ := hg.2.2 (show y ∈ Icc b c from ⟨(not_le.mp hy').le, hy.2⟩)
      exact ⟨x, Icc_subset_Icc hlm le_rfl hx, (hright hx).trans hxy⟩

private theorem affine_chart (P : Parameters) (T : Selector) (p : Path) :
    Chart (fun x => massLeft P T p + density P T p * (x - left p))
      (left p) (right p) (massLeft P T p) (massRight P T p) := by
  have hpos := (treeBounds P T p).1
  refine ⟨?_, ?_, ?_⟩
  · intro x _ y _ hxy
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hpos) _
  · intro x hx
    change massLeft P T p ≤ massLeft P T p + density P T p * (x - left p) ∧
      massLeft P T p + density P T p * (x - left p) ≤
        massLeft P T p + density P T p * width p
    have hu : x - left p ≤ width p := (sub_le_iff_le_add').2 hx.2
    exact ⟨le_add_of_nonneg_right (mul_nonneg hpos.le (sub_nonneg.mpr hx.1)),
      add_le_add_right (mul_le_mul_of_nonneg_left hu hpos.le) _⟩
  · intro y hy
    have hl : 0 ≤ y - massLeft P T p := sub_nonneg.mpr hy.1
    have hr : y - massLeft P T p ≤ density P T p * width p := (sub_le_iff_le_add').2 hy.2
    let z := (y - massLeft P T p) / density P T p
    have hzw : z ≤ width p := (div_le_iff₀ hpos).2 (by rwa [mul_comm])
    refine ⟨left p + z, ⟨le_add_of_nonneg_right (div_nonneg hl hpos.le),
      add_le_add_right hzw _⟩, ?_⟩
    dsimp [z]
    rw [add_sub_cancel_left, ← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
    ring

private def nodeChart (P : Parameters) (T : Selector) (p : Path) (f : ℝ → ℝ) : Prop :=
  Chart f (left p) (right p) (massLeft P T p) (massRight P T p)

private theorem descendant_subset (p rest : Path) :
    Icc (left (p ++ rest)) (right (p ++ rest)) ⊆ Icc (left p) (right p) := by
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton rest c ih =>
    rw [← List.append_assoc]
    obtain ⟨hl, hr⟩ := physical_child_bounds (p ++ rest) c
    exact (Icc_subset_Icc hl hr).trans ih

/-- Adjacent children share their common rank boundary. -/
theorem massChildJunctions (P : Parameters) (T : Selector) (p : Path) :
    massLeft P T (p ++ [0]) = massLeft P T p ∧
      massLeft P T (p ++ [1]) = massRight P T (p ++ [0]) ∧
      massLeft P T (p ++ [2]) = massRight P T (p ++ [1]) ∧
      massRight P T (p ++ [2]) = massRight P T p := by
  let q (c : Child) := p ++ [c]
  let frac := P.fraction (density P T p) (T p)
  have hmL0 : massLeft P T (q 0) = massLeft P T p := by
    rw [(childCharts P T p 0).2.1]
    norm_num [Fin.sum_univ_three]
  have hmL1 : massLeft P T (q 1) = massRight P T (q 0) := by
    rw [(childCharts P T p 1).2.1, (childCharts P T p 0).2.2]
    norm_num [Fin.sum_univ_three]
  have hmL2 : massLeft P T (q 2) = massRight P T (q 1) := by
    rw [(childCharts P T p 2).2.1, (childCharts P T p 1).2.2]
    norm_num [Fin.sum_univ_three]
  have hmR2 : massRight P T (q 2) = massRight P T p := by
    rw [(childCharts P T p 2).2.2, massRight]
    have hsum : (∑ b : Child, if b ≤ 2 then frac b else 0) = 1 := by
      have hall (b : Child) : b ≤ 2 := by change b.val ≤ 2; omega
      simpa only [ite_eq_left (hall _)] using (fractions P (density P T p) (T p)).2
    rw [hsum, mul_one]
  exact ⟨hmL0, hmL1, hmL2, hmR2⟩

private theorem piecewise_chart (P : Parameters) (T : Selector) (p : Path)
    (child : Child → ℝ → ℝ) (hchild : ∀ c : Child, nodeChart P T (p ++ [c]) (child c)) :
    ∃ f : ℝ → ℝ, nodeChart P T p f ∧
      ∀ c : Child, EqOn f (child c) (Icc (left (p ++ [c])) (right (p ++ [c]))) := by
  let q (c : Child) := p ++ [c]
  have hL0 : left (q 0) = left p := by
    norm_num [q, (physical_child p 0).1]
  have hL1 : left (q 1) = right (q 0) := by
    norm_num [q, (physical_child p 1).1, (physical_child p 0).2]
  have hL2 : left (q 2) = right (q 1) := by
    norm_num [q, (physical_child p 2).1, (physical_child p 1).2]
  have hR2 : right (q 2) = right p := by
    rw [(physical_child p 2).2, right]
    norm_num
    ring
  obtain ⟨hmL0, hmL1, hmL2, hmR2⟩ := massChildJunctions P T p
  have hP (c : Child) : left (q c) ≤ right (q c) := (gridGeometry.1 _).2.1.le
  have hM (c : Child) : massLeft P T (q c) ≤ massRight P T (q c) :=
    (treeBounds P T _).2.2.2.1.le
  have hf0 : Chart (child 0) (left p) (right (q 0)) (massLeft P T p) (massRight P T (q 0)) := by
    rw [← hL0, ← hmL0]
    exact hchild 0
  have hf1 : Chart (child 1) (right (q 0)) (right (q 1))
      (massRight P T (q 0)) (massRight P T (q 1)) := by
    rw [← hL1, ← hmL1]
    exact hchild 1
  have hf2 : Chart (child 2) (right (q 1)) (right p) (massRight P T (q 1)) (massRight P T p) := by
    rw [← hL2, ← hR2, ← hmL2, ← hmR2]
    exact hchild 2
  have h₀ : left p ≤ right (q 0) := hL0 ▸ hP 0
  have h₁ : right (q 0) ≤ right (q 1) := hL1 ▸ hP 1
  have h₂ : right (q 1) ≤ right p := hR2 ▸ (hL2 ▸ hP 2)
  have hm₀ : massLeft P T p ≤ massRight P T (q 0) := hmL0 ▸ hM 0
  have hm₁ : massRight P T (q 0) ≤ massRight P T (q 1) := hmL1 ▸ hM 1
  have hm₂ : massRight P T (q 1) ≤ massRight P T p := hmR2 ▸ (hmL2 ▸ hM 2)
  obtain ⟨hf01, he0, he1⟩ := glue_chart h₀ h₁ hm₀ hm₁ hf0 hf1
  obtain ⟨hf, he01, he2⟩ := glue_chart (h₀.trans h₁) h₂ (hm₀.trans hm₁) hm₂ hf01 hf2
  refine ⟨_, hf, fun c => ?_⟩
  fin_cases c
  · change EqOn _ (child 0) (Icc (left (q 0)) (right (q 0)))
    rw [hL0]
    exact (he01.mono (Icc_subset_Icc le_rfl h₁)).trans he0
  · change EqOn _ (child 1) (Icc (left (q 1)) (right (q 1)))
    rw [hL1]
    exact (he01.mono (Icc_subset_Icc h₀ le_rfl)).trans he1
  · change EqOn _ (child 2) (Icc (left (q 2)) (right (q 2)))
    rwa [hL2, hR2]

private theorem chart_rec (P : Parameters) (T : Selector) (p : Path) (k : ℕ) :
    ∃ f : ℝ → ℝ, (∀ s : Path, s.length ≤ k → nodeChart P T (p ++ s) f) ∧
      ∀ s : Path, s.length = k → EqOn f
        (fun x => massLeft P T (p ++ s) + density P T (p ++ s) * (x - left (p ++ s)))
        (Icc (left (p ++ s)) (right (p ++ s))) := by
  induction k generalizing p with
  | zero =>
    refine ⟨fun x => massLeft P T p + density P T p * (x - left p), ?_, ?_⟩
    · intro s hs
      have he : s = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hs)
      simpa only [he, List.append_nil, nodeChart] using affine_chart P T p
    · intro s hs
      have he : s = [] := List.length_eq_zero_iff.mp hs
      simp [he, EqOn]
  | succ k ih =>
    choose child hc using fun c : Child => ih (p ++ [c])
    have hchild (c : Child) : nodeChart P T (p ++ [c]) (child c) := by
      simpa only [List.append_nil] using (hc c).1 [] (Nat.zero_le k)
    obtain ⟨f, hroot, he⟩ := piecewise_chart P T p child hchild
    refine ⟨f, ?_, ?_⟩
    · intro s hs
      cases s with
      | nil => simpa only [List.append_nil] using hroot
      | cons c s =>
        have hs' : s.length ≤ k := Nat.le_of_succ_le_succ hs
        have h := (hc c).1 s hs'
        have hsub := (he c).mono (descendant_subset (p ++ [c]) s)
        have hc' : nodeChart P T ((p ++ [c]) ++ s) f := by
          exact ⟨h.1.congr hsub.symm, h.2.1.congr hsub.symm, h.2.2.congr hsub.symm⟩
        simpa only [List.append_assoc, List.singleton_append] using hc'
    · intro s hs
      cases s with
      | nil => simp at hs
      | cons c s =>
        have hs' : s.length = k := Nat.succ.inj hs
        have hsub := (he c).mono (descendant_subset (p ++ [c]) s)
        simpa only [List.append_assoc, List.singleton_append] using hsub.trans ((hc c).2 s hs')

/-- The CDF takes each physical node to its mass interval and is affine on leaves. -/
theorem cdfExists (P : Parameters) (T : Selector) :
    ∃ F : Point ≃o Point, FitsCDF P T F := by
  obtain ⟨f, hc, ha⟩ := chart_rec P T [] P.depth
  have hf : Chart f 0 1 0 1 := by
    simpa [nodeChart, density, massLeft, massRight, nodeData] using hc [] (Nat.zero_le _)
  let g (x : Point) : Point := ⟨f x.val, hf.2.1 x.property⟩
  have hstrict : StrictMono g := fun x y hxy => hf.1 x.property y.property hxy
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hf.2.2 y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : Point ↪o Point := {
    toFun := g
    inj' := hstrict.injective
    map_rel_iff' := hstrict.le_iff_le }
  let F : Point ≃o Point := OrderIso.ofSurjective e hsurj
  refine ⟨F, F.continuous, F.symm.continuous, ?_, ?_⟩
  · intro p hp x
    have h : nodeChart P T p f := by simpa only [List.nil_append] using hc p hp
    change x.val ∈ Icc (left p) (right p) ↔ f x.val ∈ Icc (massLeft P T p) (massRight P T p)
    refine ⟨fun hx => h.2.1 hx, fun hy => ?_⟩
    obtain ⟨z, hz, he⟩ := h.2.2 hy
    have hgrid := gridGeometry.1 p
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hgrid.1.trans hz.1, hz.2.trans hgrid.2.2⟩
    have he' := hf.1.injOn hz' x.property he
    rwa [← he']
  · intro p hp x hx
    have h := ha p hp
    simp only [List.nil_append] at h
    exact h hx

def UsesCDF (F : Point ≃o Point) (goods burnt : CakeMeasure) : Prop :=
  goods.measure = (volume : Measure Point).map F.symm ∧
  burnt.measure = (volume : Measure Point).map F

private def pushVolume (F : Point ≃o Point) (hF : Continuous F) : CakeMeasure where
  measure := (volume : Measure Point).map F
  finite := Measure.isFiniteMeasure_map _ _
  atomless := ⟨fun x => by
    have he : F ⁻¹' {x} = {F.symm x} := by
      ext y
      change F y = x ↔ y = F.symm x
      constructor
      · intro h
        simpa using congrArg F.symm h
      · rintro rfl
        exact F.apply_symm_apply x
    rw [Measure.map_apply hF.measurable (measurableSet_singleton x), he, measure_singleton]⟩

private theorem pushVolume_total (F : Point ≃o Point) (hF : Continuous F) :
    (pushVolume F hF).total = 1 := by
  change (((volume : Measure Point).map F) univ).toReal = 1
  simp [Measure.map_apply hF.measurable]

private theorem pushVolume_eval (F : Point ≃o Point) (hF : Continuous F) {a b : Point}
    (hab : a ≤ b) : (pushVolume F hF).eval a b = (F.symm b).val - (F.symm a).val := by
  change (((volume : Measure Point).map F) (Icc a b)).toReal = _
  rw [Measure.map_apply hF.measurable measurableSet_Icc, F.preimage_Icc, unitInterval.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (F.symm.monotone hab))]

private theorem usesCDF_images {F : Point ≃o Point} {goods burnt : CakeMeasure}
    (hF : Continuous F) (hFi : Continuous F.symm) (hμ : UsesCDF F goods burnt)
    (S : Set Point) (hS : MeasurableSet S) :
    goods.measure.real S = (volume : Measure Point).real (F '' S) ∧
      burnt.measure.real S = (volume : Measure Point).real (F.symm '' S) := by
  constructor
  · rw [Measure.real, hμ.1, Measure.map_apply hFi.measurable hS]
    exact congrArg (fun A : Set Point => ((volume : Measure Point) A).toReal)
      (F.toEquiv.image_eq_preimage_symm S).symm
  · rw [Measure.real, hμ.2, Measure.map_apply hF.measurable hS]
    exact congrArg (fun A : Set Point => ((volume : Measure Point) A).toReal)
      (F.symm.toEquiv.image_eq_preimage_symm S).symm

private theorem usesCDF_dual {F : Point ≃o Point} {goods burnt : CakeMeasure}
    (hF : Continuous F) (hFi : Continuous F.symm) (hμ : UsesCDF F goods burnt)
    (S : Set Point) (hS : MeasurableSet S) :
    MeasurableSet (F.symm '' S) ∧
      goods.measure.real (F.symm '' S) = (volume : Measure Point).real S ∧
      burnt.measure.real S = (volume : Measure Point).real (F.symm '' S) := by
  have hs : MeasurableSet (F.symm '' S) := by
    rw [show F.symm '' S = F ⁻¹' S from F.symm.toEquiv.image_eq_preimage_symm S]
    exact hS.preimage hF.measurable
  have he : F '' (F.symm '' S) = S := by
    rw [Set.image_image]
    simp
  refine ⟨hs, ?_, (usesCDF_images hF hFi hμ S hS).2⟩
  rw [(usesCDF_images hF hFi hμ _ hs).1, he]

/-- The ordinary cake uses the CDF, and burnt cake uses its inverse. -/
theorem measurePair {P : Parameters} {T : Selector} {F : Point ≃o Point} (hF : FitsCDF P T F) :
    ∃ goods burnt : CakeMeasure, UsesCDF F goods burnt ∧
      goods.total = 1 ∧ burnt.total = 1 ∧
      (∀ a b : Point, a ≤ b →
        goods.eval a b = (F b).val - (F a).val ∧
        burnt.eval a b = (F.symm b).val - (F.symm a).val) ∧
      ∀ S : Set Point, MeasurableSet S →
        MeasurableSet (F.symm '' S) ∧
        goods.measure.real (F.symm '' S) = (volume : Measure Point).real S ∧
        burnt.measure.real S = (volume : Measure Point).real (F.symm '' S) := by
  refine ⟨pushVolume F.symm hF.2.1, pushVolume F hF.1, ⟨rfl, rfl⟩,
    pushVolume_total _ _, pushVolume_total _ _, ?_, usesCDF_dual hF.1 hF.2.1 ⟨rfl, rfl⟩⟩
  exact fun _ _ h => ⟨pushVolume_eval _ _ h, pushVolume_eval _ _ h⟩

private theorem localDensity {P : Parameters} {T : Selector} {F : Point ≃o Point}
    (hF : FitsCDF P T F) {goods burnt : CakeMeasure} (hμ : UsesCDF F goods burnt)
    (p : Path) (hp : p.length = P.depth) (S : Set Point) (hS : MeasurableSet S)
    (hsub : S ⊆ physicalCell p) :
    goods.measure.real S = density P T p * (volume : Measure Point).real S := by
  let d := density P T p
  let b := massLeft P T p - d * left p
  have hd : 0 < d := (treeBounds P T p).1
  have hf (x : Point) (hx : x ∈ S) : (F x).val = d * x.val + b := by
    have he := hF.2.2.2 p hp x (hsub hx)
    unfold d b
    linarith only [he]
  have hpreimage : ((fun x : ℝ => x + b) ∘ fun x : ℝ => d * x) ⁻¹'
        (Subtype.val '' (F '' S)) = Subtype.val '' S := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
      change (F x).val = d * y + b at hxy
      have he : d * x.val = d * y := add_right_cancel ((hf x hx).symm.trans hxy)
      exact ⟨x, hx, mul_left_cancel₀ hd.ne' he⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨F x, ⟨x, hx, rfl⟩, hf x hx⟩
  have hv : (volume : Measure Point) S =
      ENNReal.ofReal d⁻¹ * (volume : Measure Point) (F '' S) := by
    simp only [unitInterval.volume_apply]
    rw [← hpreimage, Set.preimage_comp, Real.volume_preimage_mul_left hd.ne',
      measure_preimage_add_right, abs_of_pos (inv_pos.mpr hd)]
  have hv' := congrArg ENNReal.toReal hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le)] at hv'
  rw [(usesCDF_images hF.1 hF.2.1 hμ S hS).1]
  change ((volume : Measure Point) (F '' S)).toReal = d * ((volume : Measure Point) S).toReal
  rw [hv']
  field_simp [hd.ne']

private theorem measurableSet_physicalCell (p : Path) : MeasurableSet (physicalCell p) :=
  measurableSet_Icc.preimage continuous_subtype_val.measurable

private theorem ordered_children (p : Path) {i j : Child} (hij : i < j) :
    right (p ++ [i]) ≤ left (p ++ [j]) := by
  have h : ((i.val : ℝ) + 1) ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
  rw [(physical_child p i).2, (physical_child p j).1]
  exact add_le_add_right (mul_le_mul_of_nonneg_right h (by positivity [width_pos p])) _

private theorem goods_upper_on_tree {P : Parameters} {T : Selector} (goods : CakeMeasure)
    (hl : ∀ p : Path, p.length = P.depth → ∀ S : Set Point, MeasurableSet S →
      S ⊆ physicalCell p → goods.measure.real S = density P T p * (volume : Measure Point).real S)
    (p : Path) (k : ℕ) (hp : p.length + k = P.depth) (S : Set Point) (hS : MeasurableSet S)
    (hsub : S ⊆ physicalCell p) : goods.measure.real S ≤ 2 * (volume : Measure Point).real S := by
  induction k generalizing p S with
  | zero =>
    rw [hl p (by simpa using hp) S hS hsub]
    exact mul_le_mul_of_nonneg_right (treeBounds P T p).2.1 measureReal_nonneg
  | succ k ih =>
    let U (c : Child) := S ∩ physicalCell (p ++ [c])
    have hcover : S = ⋃ c : Child, U c := by
      ext x
      constructor
      · intro hx
        obtain ⟨c, hc⟩ := physical_children_cover p (hsub hx)
        exact mem_iUnion.mpr ⟨c, hx, hc⟩
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact hi.1
    have hordered {i j : Child} (hij : i < j) : AEDisjoint (volume : Measure Point) (U i) (U j) := by
      have h := ordered_children p hij
      have hsingle : (U i ∩ U j).Subsingleton := by
        intro x hx y hy
        apply Subtype.ext
        have hx' : x.val = right (p ++ [i]) := le_antisymm hx.1.2.2 (h.trans hx.2.2.1)
        have hy' : y.val = right (p ++ [i]) := le_antisymm hy.1.2.2 (h.trans hy.2.2.1)
        exact hx'.trans hy'.symm
      exact hsingle.measure_zero _
    have hDis : Set.Pairwise (↑(Finset.univ : Finset Child))
        (fun i j => AEDisjoint (volume : Measure Point) (U i) (U j)) := by
      intro i _ j _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hordered h
      · exact (hordered h).symm
    have hmeas (c : Child) : MeasurableSet (U c) := hS.inter (measurableSet_physicalCell _)
    have hVol : (volume : Measure Point).real S = ∑ c : Child, (volume : Measure Point).real (U c) := by
      conv_lhs => rw [hcover]
      simpa only [Finset.mem_univ, iUnion_true] using
        (measureReal_biUnion_finset₀ hDis (fun c _ => (hmeas c).nullMeasurableSet))
    calc
      goods.measure.real S ≤ ∑ c : Child, goods.measure.real (U c) := by
        conv_lhs => rw [hcover]
        exact measureReal_iUnion_fintype_le U
      _ ≤ ∑ c : Child, 2 * (volume : Measure Point).real (U c) := by
        refine Finset.sum_le_sum fun c _ => ?_
        exact ih (p ++ [c]) (by simp only [List.length_append, List.length_singleton]; omega)
          (U c) (hmeas c) inter_subset_right
      _ = 2 * (volume : Measure Point).real S := by rw [← Finset.mul_sum, hVol]

/-- The ordinary density is at most two, and the reflected inverse has density at least one half. -/
theorem measureDensity {P : Parameters} {T : Selector} {F : Point ≃o Point}
    (hF : FitsCDF P T F) {goods burnt : CakeMeasure} (hμ : UsesCDF F goods burnt) :
    (∀ S : Set Point, MeasurableSet S →
      goods.measure.real S ≤ 2 * (volume : Measure Point).real S ∧
      (volume : Measure Point).real S ≤ 2 * burnt.measure.real S) ∧
    ∀ p : Path, p.length = P.depth → ∀ S : Set Point, MeasurableSet S → S ⊆ physicalCell p →
      goods.measure.real S = density P T p * (volume : Measure Point).real S := by
  have hlocal := localDensity hF hμ
  refine ⟨?_, hlocal⟩
  have hupper (S : Set Point) (hS : MeasurableSet S) :
      goods.measure.real S ≤ 2 * (volume : Measure Point).real S :=
    goods_upper_on_tree goods hlocal [] P.depth (by simp) S hS fun x _ => by
      change left [] ≤ x.val ∧ x.val ≤ right []
      rw [left_nil, right_nil]
      exact x.property
  intro S hS
  refine ⟨hupper S hS, ?_⟩
  obtain ⟨hMeas, hGoods, hBurnt⟩ := usesCDF_dual hF.1 hF.2.1 hμ S hS
  rw [← hGoods, hBurnt]
  exact hupper _ hMeas

end RandomizedProportionalCake.ValueTree
