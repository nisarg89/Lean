import BalancedFairDivision.Addendum.CakeLowerHClipping
import BalancedFairDivision.Addendum.CakeLowerLocalH
import BalancedFairDivision.Addendum.CakeLowerPrefixSupport

/-! The numeric fields of the B branch, from the retained clips of the actual output. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerBBranchComparisons

open Set MeasureTheory CakeQueryModel CakeQueryLowerHeadline CakeRigidBlocks
open scoped ENNReal
open CakeLowerPrefixRetention CakeLowerHClipping
open BalancedFairDivision.Addendum.CakePrefixGeometry (Meets prefixExtras)

/-- `reverse` is true in the copy whose H-to-E orientation is right-to-left. -/
def physical (a b : ℝ) (reverse : Bool) (x : ℝ) : ℝ :=
  if reverse then b - (b - a) * x else a + (b - a) * x

noncomputable def leftCoord (a b : ℝ) (reverse : Bool) (l r : ℝ) : ℝ :=
  (if reverse then b - r else l - a) / (b - a)

noncomputable def rightCoord (a b : ℝ) (reverse : Bool) (l r : ℝ) : ℝ :=
  (if reverse then b - l else r - a) / (b - a)

private theorem width_coord {a b l r : ℝ} (reverse : Bool) :
    rightCoord a b reverse l r - leftCoord a b reverse l r = (r - l) / (b - a) := by
  cases reverse <;> simp only [leftCoord, rightCoord, Bool.false_eq_true, ite_false, ite_true,
    ← sub_div] <;> congr 1 <;> ring

private theorem physical_injective {a b : ℝ} (hab : a < b) (reverse : Bool) :
    Function.Injective (physical a b reverse) := by
  intro x y h
  have hw := sub_ne_zero.mpr hab.ne'
  cases reverse <;> simp only [physical, Bool.false_eq_true, ite_false, ite_true] at h
  · exact mul_left_cancel₀ hw (add_left_cancel h)
  · exact mul_left_cancel₀ hw (sub_right_inj.mp h)

/-- Pull a physical clip back into the oriented B coordinate, even at a boundary. -/
theorem physical_image_coord {a b l r : ℝ} (hab : a < b) (reverse : Bool) :
    physical a b reverse '' Icc (leftCoord a b reverse l r) (rightCoord a b reverse l r) =
      Icc l r := by
  have hw := sub_pos.mpr hab
  ext y
  cases reverse
  · simp only [physical, leftCoord, rightCoord, Bool.false_eq_true, ite_false, mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      have hl := (div_le_iff₀ hw).mp hx
      have hr := (le_div_iff₀ hw).mp hx'
      constructor <;> linarith
    · rintro ⟨hy, hy'⟩
      refine ⟨(y - a) / (b - a), ⟨?_, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right (sub_le_sub_right hy _) hw.le
      · exact div_le_div_of_nonneg_right (sub_le_sub_right hy' _) hw.le
      · field_simp [hw.ne']; ring
  · simp only [physical, leftCoord, rightCoord, ite_true, mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      have hl := (div_le_iff₀ hw).mp hx
      have hr := (le_div_iff₀ hw).mp hx'
      constructor <;> linarith
    · rintro ⟨hy, hy'⟩
      refine ⟨(b - y) / (b - a), ⟨?_, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right (sub_le_sub_left hy' _) hw.le
      · exact div_le_div_of_nonneg_right (sub_le_sub_left hy _) hw.le
      · field_simp [hw.ne']; ring

private theorem clip_budget {d : Division 16} (slots : OrderedSlots d) (complete : IsComplete d)
    {a b : ℝ} (hab : a < b) (s t u : Slot) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hs : Positive slots a b s) (ht : Positive slots a b t) (hu : Positive slots a b u) :
    (clipRight slots b s - clipLeft slots a s) + (clipRight slots b t - clipLeft slots a t) +
      (clipRight slots b u - clipLeft slots a u) ≤ b - a := by
  let I (v : Slot) := Ioo (clipLeft slots a v) (clipRight slots b v)
  have hsub (v : Slot) : I v ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hsubSlot (v : Slot) : I v ⊆ Ioo (slots.left v) (slots.right v) :=
    Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hd {v w : Slot} (hne : v ≠ w) : Disjoint (I v) (I w) :=
    (slots.disjoint complete hne).mono (hsubSlot v) (hsubSlot w)
  have hfinite (v : Slot) : volume (I v) ≠ ∞ := measure_ne_top_of_subset (hsub v) (measure_Ioo_lt_top (a := a) (b := b)).ne
  have hlen (v : Slot) (hp : Positive slots a b v) :
      volume.real (I v) = clipRight slots b v - clipLeft slots a v := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.le)]
  have hbound := measureReal_mono (μ := volume) (union_subset (union_subset (hsub s) (hsub t))
    (hsub u)) (measure_Ioo_lt_top (a := a) (b := b)).ne
  rw [measureReal_union (disjoint_union_left.mpr ⟨hd hsu, hd htu⟩) measurableSet_Ioo
      (measure_union_lt_top (hfinite s).lt_top (hfinite t).lt_top).ne (hfinite u),
    measureReal_union (hd hst) measurableSet_Ioo (hfinite s) (hfinite t),
    hlen s hs, hlen t ht, hlen u hu, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hbound
  exact hbound

/-- The three normalized bands from the rigid instance. -/
def band (k : Fin 3) : Set ℝ := ![Icc 0.04 0.06, Icc 0.44 0.46, Icc 0.94 0.96] k

private theorem band_disjoint : Pairwise (fun i j => Disjoint (band i) (band j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | (
    rw [Set.disjoint_left]
    intro x hx hy
    change _ ≤ x ∧ x ≤ _ at hx hy
    linarith [hx.1, hx.2, hy.1, hy.2])

private theorem band_measurable (a b : ℝ) (reverse : Bool) (k : Fin 3) :
    MeasurableSet (physical a b reverse '' band k) := by
  have hc : Continuous (physical a b reverse) := by
    cases reverse <;> unfold physical <;> dsimp <;> fun_prop
  have hcompact : IsCompact (band k) := by fin_cases k <;> exact isCompact_Icc
  exact (hcompact.image hc).isClosed.measurableSet

private theorem real_restrict_full {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
    (hmeas : MeasurableSet S) (full : μ S = 1) (D : Set ℝ) :
    μ.real D = μ.real (D ∩ S) := by
  have hz : μ Sᶜ = 0 := by rw [measure_compl hmeas (measure_ne_top _ _), full, measure_univ, tsub_self]
  exact congrArg ENNReal.toReal (measure_inter_conull hz).symm

private theorem physical_band_disjoint {a b : ℝ} (hab : a < b) (reverse : Bool) :
    Pairwise (fun i j => Disjoint (physical a b reverse '' band i) (physical a b reverse '' band j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
  exact Set.disjoint_left.mp (band_disjoint hij) hy ((physical_injective hab reverse he) ▸ hz)

/-- The physical support of the three weighted bands, listed in local order. -/
def bands (a b : ℝ) (reverse : Bool) : Set ℝ :=
  physical a b reverse '' band 0 ∪ physical a b reverse '' band 1 ∪ physical a b reverse '' band 2

private theorem bands_subset {a b : ℝ} (hab : a < b) (reverse : Bool) :
    bands a b reverse ⊆ Icc a b := by
  have hb (k : Fin 3) : band k ⊆ Icc (0 : ℝ) 1 := by
    fin_cases k <;> exact Icc_subset_Icc (by norm_num) (by norm_num)
  have hleft : leftCoord a b reverse a b = 0 := by cases reverse <;> simp [leftCoord]
  have hright : rightCoord a b reverse a b = 1 := by
    cases reverse <;> simp [rightCoord, sub_ne_zero.mpr hab.ne']
  have he := physical_image_coord (l := a) (r := b) hab reverse
  rw [hleft, hright] at he
  rw [← he]
  exact union_subset (union_subset (image_mono (hb 0)) (image_mono (hb 1))) (image_mono (hb 2))

private theorem band_sum {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hab : a < b) (reverse : Bool) {D : Set ℝ} (hD : MeasurableSet D) :
    μ.real (D ∩ bands a b reverse) =
      μ.real (D ∩ (physical a b reverse '' band 0)) +
      μ.real (D ∩ (physical a b reverse '' band 1)) +
      μ.real (D ∩ (physical a b reverse '' band 2)) := by
  let S (k : Fin 3) := D ∩ (physical a b reverse '' band k)
  have dis {i j : Fin 3} (hij : i ≠ j) : Disjoint (S i) (S j) :=
    (physical_band_disjoint hab reverse hij).mono inter_subset_right inter_subset_right
  have dis01 : Disjoint (S 0) (S 1) := dis (by decide)
  have dis2 : Disjoint (S 0 ∪ S 1) (S 2) := disjoint_union_left.mpr ⟨dis (by decide), dis (by decide)⟩
  have hm (k : Fin 3) : MeasurableSet (S k) := hD.inter (band_measurable a b reverse k)
  rw [bands, inter_union_distrib_left, inter_union_distrib_left]
  change μ.real (S 0 ∪ S 1 ∪ S 2) = _
  rw [measureReal_union dis2 (hm 2), measureReal_union dis01 (hm 1)]

private theorem uniform_share_eq {profile : Profile (Fin 16)} {d : Division 16}
    (slots : OrderedSlots d) (retained : Fin 16 → Bool) {extent a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ extent)
    (clean : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) a b)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ)) {i j : Fin 16}
    (full : (profile i).measure (Icc a b) = 1)
    (uniform : ∀ l r, a ≤ l → r ≤ b → l ≤ r →
      (profile i).measure.real (Icc l r) = (r - l) / (b - a))
    (pos : Positive slots a b (j, retained j)) :
    (profile i).measure.real (d j) =
      (clipRight slots b (j, retained j) - clipLeft slots a (j, retained j)) / (b - a) := by
  rw [real_restrict_full measurableSet_Icc full (d j),
    value_inter_eq_retained_clip slots retained ha hb clean hac i j]
  exact uniform _ _ (le_max_left _ _) (min_le_left _ _) pos.le

private theorem restrict_band_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {D H S : Set ℝ} (hfull : μ (H ∪ S) = 1) (hmeas : MeasurableSet (H ∪ S))
    (hzero : μ.real (D ∩ H) = 0) : μ.real D = μ.real (D ∩ S) := by
  apply le_antisymm _ (measureReal_mono inter_subset_left)
  rw [real_restrict_full hmeas hfull D, inter_union_distrib_left]
  exact (measureReal_union_le _ _).trans_eq (by rw [hzero, zero_add])

private theorem clip_band_miss {a b l r : ℝ} (hab : a < b) (reverse : Bool) (k : Fin 3)
    (miss : ¬ (Icc (leftCoord a b reverse l r) (rightCoord a b reverse l r) ∩ band k).Nonempty) :
    Icc l r ∩ (physical a b reverse '' band k) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rw [← physical_image_coord hab reverse]
  rintro ⟨x, ⟨y, hy, rfl⟩, ⟨z, hz, he⟩⟩
  exact miss ⟨y, hy, (physical_injective hab reverse he) ▸ hz⟩

/-- Derive the B-branch numeric fields; the H partition and ownership data are reused
    unchanged. `uniform` and `band_mass` are the only exact valuation formulas. -/
theorem takesB_of_retained_clips {profile : Profile (Fin 16)} {d : Division 16}
    (slots : OrderedSlots d) (complete : IsComplete d) {physicalH : ℝ → ℝ}
    (part : CakeLowerLocalH.LocalPartition d slots.left slots.right physicalH)
    (row : Fin 4 ↪ Fin 16) (cumulative : Fin 4 → ℝ → ℝ)
    (dest : Equiv.Perm (Fin 4)) (dest_two : dest 1 = 3)
    (owns : ∀ i, i ≠ 1 → part.owner (dest i) = row i)
    (own_value : ∀ i, i ≠ 1 → CakeLowerLocalH.unnormalized profile d row i (row i) =
      CakeLowerLocalH.pieceValue cumulative part.cut i (dest i))
    (end_eq : part.cut 4 = 1) (envy : IsEnvyFree profile d)
    {hL hR a b extent : ℝ} (hab : a < b) (reverse : Bool)
    (hH₀ : 0 ≤ hL) (hH₁ : hR ≤ extent) (hB₀ : 0 ≤ a) (hB₁ : b ≤ extent)
    (separate : Disjoint (Icc hL hR) (Icc a b))
    (cleanH : ∀ s ∈ prefixExtras slots.left slots.right extent part.retained,
      ¬ Meets (slots.left s) (slots.right s) hL hR)
    (cleanB : ∀ s ∈ prefixExtras slots.left slots.right extent part.retained,
      ¬ Meets (slots.left s) (slots.right s) a b)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ))
    (mixed_noH : ¬ Positive slots hL hR (row 1, part.retained (row 1)))
    (uniformAgent : Fin 2 ↪ Fin 16) (different : ∀ j, row 1 ≠ uniformAgent j)
    (uniform_full : ∀ j, (profile (uniformAgent j)).measure (Icc a b) = 1)
    (uniform : ∀ j l r, a ≤ l → r ≤ b → l ≤ r →
      (profile (uniformAgent j)).measure.real (Icc l r) = (r - l) / (b - a))
    (mixed_full : (profile (row 1)).measure (Icc hL hR ∪ bands a b reverse) = 1)
    (band_mass : ∀ k : Fin 3, (1 + 3 * bandMass) *
      (profile (row 1)).measure.real (physical a b reverse '' band k) = bandMass) :
    Nonempty (CakeLowerLocalH.TakesB row part.owner part.cut
      (CakeLowerLocalH.pieceValue cumulative part.cut) (CakeLowerLocalH.unnormalized profile d row)) := by
  let s (i : Fin 16) : Slot := (i, part.retained i)
  let l (i : Fin 16) := clipLeft slots a (s i)
  let r (i : Fin 16) := clipRight slots b (s i)
  let length (i : Fin 16) := (r i - l i) / (b - a)
  let left := leftCoord a b reverse (l (row 1)) (r (row 1))
  let right := rightCoord a b reverse (l (row 1)) (r (row 1))
  have width : right - left = length (row 1) := width_coord reverse
  have uniform_pos (j : Fin 2) : Positive slots a b (s (uniformAgent j)) := by
    by_contra hn
    have hvol : volume (Icc (l (uniformAgent j)) (r (uniformAgent j))) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      exact sub_nonpos.mpr (le_of_not_gt hn)
    have h := own_value_ge complete envy hac (uniformAgent j)
    rw [real_restrict_full measurableSet_Icc (uniform_full j),
      value_inter_eq_retained_clip slots part.retained hB₀ hB₁ cleanB hac] at h
    change 1 / 16 ≤ ((profile (uniformAgent j)).measure
      (Icc (l (uniformAgent j)) (r (uniformAgent j)))).toReal at h
    rw [hac _ hvol, ENNReal.toReal_zero] at h
    norm_num at h
  let μ := (profile (row 1)).measure
  let H := Icc hL hR
  let S := bands a b reverse
  let C := Icc (l (row 1)) (r (row 1))
  have hC : C ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsupport : MeasurableSet (H ∪ S) := measurableSet_Icc.union
    (((band_measurable a b reverse 0).union (band_measurable a b reverse 1)).union
      (band_measurable a b reverse 2))
  have hzeroH : μ.real (d (row 1) ∩ H) = 0 := by
    rw [value_inter_eq_retained_clip slots part.retained hH₀ hH₁ cleanH hac]
    have hvol : volume (Icc (clipLeft slots hL (s (row 1))) (clipRight slots hR (s (row 1)))) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      exact sub_nonpos.mpr (le_of_not_gt mixed_noH)
    rw [Measure.real, hac _ hvol, ENNReal.toReal_zero]
  have own_eq : μ.real (d (row 1)) = μ.real C := by
    change _ = μ.real (Icc (clipLeft slots a (s (row 1))) (clipRight slots b (s (row 1))))
    rw [← value_inter_eq_retained_clip slots part.retained hB₀ hB₁ cleanB hac]
    apply le_antisymm _ (measureReal_mono inter_subset_left)
    rw [restrict_band_support mixed_full hsupport hzeroH]
    exact measureReal_mono (inter_subset_inter_right _ (bands_subset hab reverse))
  have mixed_pos : Positive slots a b (s (row 1)) := by
    by_contra hn
    have hvol : volume C = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      exact sub_nonpos.mpr (le_of_not_gt hn)
    have h := own_value_ge complete envy hac (row 1)
    rw [own_eq, Measure.real, hac _ hvol, ENNReal.toReal_zero] at h
    norm_num at h
  have comp (j : Fin 2) : right - left ≤ length (uniformAgent j) := by
    rw [width]
    have eq (i : Fin 16) (pos : Positive slots a b (s i)) :
        (profile (uniformAgent j)).measure.real (d i) = length i :=
      uniform_share_eq slots part.retained hB₀ hB₁ cleanB hac (uniform_full j) (uniform j) pos
    simpa only [eq _ mixed_pos, eq _ (uniform_pos j)] using envy (uniformAgent j) (row 1)
  have budget : right - left + length (uniformAgent 0) + length (uniformAgent 1) ≤ 1 := by
    have h := clip_budget slots complete hab (s (row 1)) (s (uniformAgent 0)) (s (uniformAgent 1))
      (fun e => different 0 (congrArg Prod.fst e)) (fun e => different 1 (congrArg Prod.fst e))
      (fun e => (by decide : (0 : Fin 2) ≠ 1) (uniformAgent.injective (congrArg Prod.fst e)))
      mixed_pos (uniform_pos 0) (uniform_pos 1)
    rw [width]
    dsimp only [length]
    rw [← add_div, ← add_div]
    exact (div_le_one (sub_pos.mpr hab)).2 h
  have hzeroC : μ.real (C ∩ H) = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp (separate.symm.mono_left hC), measureReal_empty]
  let contribution (k : Fin 3) := (1 + 3 * bandMass) * μ.real (C ∩ (physical a b reverse '' band k))
  have own_sum : CakeLowerLocalH.unnormalized profile d row 1 (row 1) =
      contribution 0 + contribution 1 + contribution 2 := by
    change (1 + 3 * bandMass) * μ.real (d (row 1)) = _
    rw [own_eq, restrict_band_support mixed_full hsupport hzeroC, band_sum hab reverse measurableSet_Icc]
    simp only [contribution, mul_add]
    rfl
  have cap (k : Fin 3) : contribution k ≤ bandMass := by
    rw [← band_mass k]
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by norm_num [bandMass])
  have miss (k : Fin 3) (hk : ¬ (Icc left right ∩ band k).Nonempty) : contribution k ≤ 0 := by
    have h := clip_band_miss hab reverse k hk
    simp [contribution, C, h]
  exact ⟨{
    dest := dest
    suffix_owner := part.owner 3
    suffix := rfl
    dest_two := dest_two
    owns := owns
    own_value := own_value
    end_eq := end_eq
    bLeft := left
    bRight := right
    firstLength := length (uniformAgent 0)
    secondLength := length (uniformAgent 1)
    first_ge := comp 0
    second_ge := comp 1
    budget := budget
    firstValue := contribution 0
    middleValue := contribution 1
    lastValue := contribution 2
    own_two := own_sum
    first_cap := cap 0
    middle_cap := cap 1
    last_cap := cap 2
    first_miss := miss 0
    middle_miss := miss 1
    last_miss := miss 2 }⟩

/-- The mixed row's unnormalized value for its share (and hence any H piece by envy)
    is bounded by one band in this branch. -/
theorem own_value_le_bandMass {row owner : Fin 4 ↪ Fin 16} {cut : Fin 5 → ℝ}
    {actual : Fin 4 → Fin 4 → ℝ} {raw : Fin 4 → Fin 16 → ℝ}
    (branch : CakeLowerLocalH.TakesB row owner cut actual raw) : raw 1 (row 1) ≤ bandMass := by
  rw [branch.own_two]
  exact agent2_value_in_B_le_bandMass branch.first_ge branch.second_ge branch.budget
    branch.first_cap branch.middle_cap branch.last_cap
    branch.first_miss branch.middle_miss branch.last_miss

open CakeLowerPrefixSupport CakeLowerReplyBridge CakeRigidMeasureLedger
open FairDivision.Cake.CumulativeLimits (Normalized SlopeBounds)
open private HBlock.orientedSlice HBlock.slice
  from BalancedFairDivision.Addendum.CakeRigidMeasureLedger

private def reversed (copy : Fin 2) : Bool := if copy = 0 then false else true

private theorem image_slice (block : HBlock) (copy : Fin 2) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (horder : lo < hi) (hhi : hi ≤ 1) :
    physical block.left block.right (reversed copy) '' Icc lo hi =
      region (HBlock.orientedSlice block copy hlo horder hhi) := by
  let slice := HBlock.orientedSlice block copy hlo horder hhi
  have hw := sub_ne_zero.mpr block.ordered.ne'
  have hl : leftCoord block.left block.right (reversed copy) slice.left slice.right = lo := by
    by_cases he : copy = 0 <;> simp [slice, HBlock.orientedSlice, HBlock.slice, reversed, he, leftCoord] <;>
      field_simp [hw] <;> ring
  have hr : rightCoord block.left block.right (reversed copy) slice.left slice.right = hi := by
    by_cases he : copy = 0 <;> simp [slice, HBlock.orientedSlice, HBlock.slice, reversed, he, rightCoord] <;>
      field_simp [hw] <;> ring
  change _ = Icc slice.left slice.right
  simpa only [hl, hr] using physical_image_coord (l := slice.left) (r := slice.right)
    block.ordered (reversed copy)

/-- The ledger's physical bands are the affine images in the selected copy. -/
theorem image_band_eq {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (copy : Fin 2) (k : Fin 3) :
    let B := blockAt positive full copy 2
    physical B.left B.right (reversed copy) '' band k = region (bandAt positive full copy k) := by
  let B := blockAt positive full copy 2
  fin_cases k
  · change physical B.left B.right (reversed copy) '' Icc 0.04 0.06 = _
    rw [show (0.04 : ℝ) = 4 / 100 by norm_num, show (0.06 : ℝ) = 6 / 100 by norm_num]
    exact image_slice B copy (by norm_num) (by norm_num) (by norm_num)
  · change physical B.left B.right (reversed copy) '' Icc 0.44 0.46 = _
    rw [show (0.44 : ℝ) = 44 / 100 by norm_num, show (0.46 : ℝ) = 46 / 100 by norm_num]
    exact image_slice B copy (by norm_num) (by norm_num) (by norm_num)
  · change physical B.left B.right (reversed copy) '' Icc 0.94 0.96 = _
    rw [show (0.94 : ℝ) = 94 / 100 by norm_num, show (0.96 : ℝ) = 96 / 100 by norm_num]
    exact image_slice B copy (by norm_num) (by norm_num) (by norm_num)

private def uniformIndex : Fin 2 ↪ Fin 4 where
  toFun j := ⟨j.val + 2, by omega⟩
  inj' := by intro i j h; apply Fin.ext; have he := congrArg Fin.val h; change i.val + 2 = j.val + 2 at he; omega

/-- The B comparisons for the selected copy of the actual rigid ledger. -/
theorem takesB_prefix {extent lower upper : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
    (f : LocalCdfs) (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
    (fn : ∀ row, Normalized (f row)) (hlower : 0 ≤ lower)
    (hslope : ∀ row, SlopeBounds lower upper (f row)) (copy : Fin 2) {d : Division 16}
    (slots : OrderedSlots d) (complete : IsComplete d) {physicalH : ℝ → ℝ}
    (part : CakeLowerLocalH.LocalPartition d slots.left slots.right physicalH)
    (cumulative : Fin 4 → ℝ → ℝ) (dest : Equiv.Perm (Fin 4)) (dest_two : dest 1 = 3)
    (owns : ∀ i, i ≠ 1 → part.owner (dest i) = rowEmbedding copy i)
    (end_eq : part.cut 4 = 1) :
    let profile := profile16 (FixedCopies.profile (FixedCopies.prefix positive full) f fc fm fn)
    let row := rowEmbedding copy
    let H := blockAt positive full copy 0
    let B := blockAt positive full copy 2
    (∀ i, i ≠ 1 → CakeLowerLocalH.unnormalized profile d row i (row i) =
      CakeLowerLocalH.pieceValue cumulative part.cut i (dest i)) →
    IsEnvyFree profile d →
    (∀ s ∈ prefixExtras slots.left slots.right extent part.retained,
      ¬ Meets (slots.left s) (slots.right s) H.left H.right) →
    (∀ s ∈ prefixExtras slots.left slots.right extent part.retained,
      ¬ Meets (slots.left s) (slots.right s) B.left B.right) →
    (¬ Positive slots H.left H.right (row 1, part.retained (row 1))) →
    Nonempty (CakeLowerLocalH.TakesB row part.owner part.cut
      (CakeLowerLocalH.pieceValue cumulative part.cut)
      (CakeLowerLocalH.unnormalized profile d row)) := by
  dsimp only
  intro own_value envy cleanH cleanB mixed_noH
  let row := rowEmbedding copy
  have row_two : row 1 = agentEquiv (copy, .inl 1) := rfl
  have hac := profile16_ac positive full f fc fm fn hlower hslope
  let B := blockAt positive full copy 2
  let H := blockAt positive full copy 0
  let agents : Fin 2 ↪ Fin 16 :=
    uniformIndex.trans ⟨fun j => agentEquiv (copy, .inr j), fun _ _ h => by
      simpa only [Prod.mk.injEq, true_and, Sum.inr.injEq] using agentEquiv.injective h⟩
  have apply_agents (j : Fin 2) : agents j = agentEquiv (copy, .inr (uniformIndex j)) := rfl
  have aux (j : Fin 2) : auxiliaryBlock (uniformIndex j) = 2 := by fin_cases j <;> rfl
  have inPrefix (k : Fin 4) : (blockAt positive full copy k).right ≤ extent :=
    (copySupport_subset_prefix positive copy
      (blockAt_subset_copy positive full copy k ⟨(blockAt positive full copy k).ordered.le, le_rfl⟩)).2
  have hsep : Disjoint (region H) (region B) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change H.left ≤ x ∧ x ≤ H.right at hx
    change B.left ≤ x ∧ x ≤ B.right at hy
    have hp : 0 < extent / 8 := by positivity
    fin_cases copy <;>
      norm_num [H, B, blockAt_left, blockAt_right] at hx hy <;> linarith
  apply takesB_of_retained_clips slots complete part row cumulative dest dest_two owns own_value
    end_eq envy B.ordered (reversed copy) H.inside_left (inPrefix 0) B.inside_left (inPrefix 2)
    hsep cleanH cleanB hac mixed_noH agents
  · intro j hj
    rw [row_two, apply_agents] at hj
    have he := congrArg (fun p : RigidAgent => p.2) (agentEquiv.injective hj)
    change Sum.inl (α := Fin 4) (β := Fin 4) 1 = Sum.inr (uniformIndex j) at he
    cases he
  · intro j
    rw [apply_agents]
    simpa only [aux, region] using
      profile16_auxiliary_full positive full f fc fm fn copy (uniformIndex j)
  · intro j l r hl hr hlr
    rw [apply_agents]
    dsimp only [B] at hl hr ⊢
    simpa only [aux, max_eq_left hl, min_eq_left hr, max_eq_right (sub_nonneg.mpr hlr)] using
      auxiliary_interval_value positive full f fc fm fn copy (uniformIndex j) l r
  · rw [row_two]
    have h := profile16_support positive full f fc fm fn (copy, .inl 1)
    have hs : bands B.left B.right (reversed copy) = ⋃ k : Fin 3, region (bandAt positive full copy k) := by
      rw [bands, image_band_eq positive full, image_band_eq positive full, image_band_eq positive full]
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro ((hx | hx) | hx)
        · exact ⟨0, hx⟩
        · exact ⟨1, hx⟩
        · exact ⟨2, hx⟩
      · rintro ⟨k, hx⟩
        fin_cases k
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
    rw [show Icc H.left H.right = region H from rfl, hs]
    simpa [agentSupport, H] using h
  · intro k
    rw [image_band_eq positive full copy k, row_two,
      mixed_band_value_eq positive full f fc fm fn copy k]
    norm_num [bandMass]

end FairDivision.BF.Addendum.CakeLowerBBranchComparisons
