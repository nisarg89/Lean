import FairDivision.Cake.NecklaceItemOverlaps
import FairDivision.Finite.AdmissibleRoundingFlow
import FairDivision.Finite.AdmissibleScoreIntervals
import FairDivision.Finite.ItemGrid

/-! Threshold admissibility and geometric deletion witnesses for two cake intervals. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.HeterogeneousTwoSupport

open scoped BigOperators
open Set FairDivision.Finite.AdmissibleRounding FairDivision.Finite.ItemGrid
open FairDivision.Cake.NecklaceItemOverlaps
open FairDivision.Topology.ConstrainedNecklace.Configuration FairDivision.Topology

noncomputable def mandatory {m : ℕ} (overlap : Fin m → ℝ) (ε : ℝ) : Finset (Fin m) :=
  open Classical in Finset.univ.filter fun item => 1 - ε < overlap item

noncomputable def allowed {m : ℕ} (overlap : Fin m → ℝ) (ε : ℝ) : Finset (Fin m) :=
  open Classical in Finset.univ.filter fun item => ε ≤ overlap item

def ThresholdAdmissible {m : ℕ} (overlap : Fin m → ℝ) (ε : ℝ) (s q : ℕ)
    (items : Finset (Fin m)) : Prop :=
  (items.card = s ∨ items.card = q) ∧ mandatory overlap ε ⊆ items ∧ items ⊆ allowed overlap ε

theorem threshold_card_bounds {m s q : ℕ} {overlap : Fin m → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ((m : ℝ) + 1) * ε < 1)
    (hunit : ∀ item, overlap item ∈ Icc (0 : ℝ) 1)
    (hs : (s : ℝ) ≤ ∑ item, overlap item) (hq : ∑ item, overlap item ≤ (q : ℝ)) :
    (mandatory overlap ε).card ≤ q ∧ s ≤ (allowed overlap ε).card := by
  classical
  constructor
  · by_contra! hlarge
    let count := (mandatory overlap ε).card
    have hcount : count ≤ m := by simpa [count] using Finset.card_le_univ (mandatory overlap ε)
    have hloss : (count : ℝ) * ε < 1 :=
      (mul_le_mul_of_nonneg_right (show (count : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast
        (show count ≤ m + 1 by omega)) hε).trans_lt hsmall
    have hlower : (count : ℝ) * (1 - ε) ≤ ∑ item ∈ mandatory overlap ε, overlap item := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun item hitem => (Finset.mem_filter.mp hitem).2.le
    have hupper := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (mandatory overlap ε)) (fun item _ _ => (hunit item).1)
    have hgap : (q : ℝ) + 1 ≤ count := by exact_mod_cast (show q + 1 ≤ count by omega)
    linarith
  · let good := allowed overlap ε
    let bad := (Finset.univ : Finset (Fin m)) \ good
    have hpartition : good ∪ bad = Finset.univ := by
      ext item
      simp [bad]
    have hdisjoint : Disjoint good bad := by
      rw [Finset.disjoint_left]
      exact fun _ hgood hbad => (Finset.mem_sdiff.mp hbad).2 hgood
    have hgood : ∑ item ∈ good, overlap item ≤ (good.card : ℝ) := by
      simpa using (Finset.sum_le_sum fun item (_ : item ∈ good) => (hunit item).2)
    have hbad : ∑ item ∈ bad, overlap item ≤ (bad.card : ℝ) * ε := by
      calc
        _ ≤ ∑ _item ∈ bad, ε := Finset.sum_le_sum fun item hitem => by
          have hnot := (Finset.mem_sdiff.mp hitem).2
          exact le_of_lt (lt_of_not_ge fun hge => hnot (by simp [good, allowed, hge]))
        _ = _ := by simp
    have hcount : bad.card ≤ m := by simpa using Finset.card_le_univ bad
    have hloss : (bad.card : ℝ) * ε < 1 :=
      (mul_le_mul_of_nonneg_right (show (bad.card : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast
        (show bad.card ≤ m + 1 by omega)) hε).trans_lt hsmall
    rw [← hpartition, Finset.sum_union hdisjoint] at hs
    by_contra! hsmallCard
    have hgap : (good.card : ℝ) + 1 ≤ s := by
      exact_mod_cast (show good.card + 1 ≤ s by exact hsmallCard)
    linarith

theorem exists_thresholdAdmissible {m s q : ℕ} {overlap : Fin m → ℝ} {ε : ℝ}
    (hε : ε ≤ 1 - ε) (hceil : q ≤ s + 1)
    (hmandatory : (mandatory overlap ε).card ≤ q) (hallowed : s ≤ (allowed overlap ε).card) :
    ∃ items, ThresholdAdmissible overlap ε s q items := by
  have hsub : mandatory overlap ε ⊆ allowed overlap ε := by
    intro item hitem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hε.trans (Finset.mem_filter.mp hitem).2.le⟩
  by_cases hsize : (mandatory overlap ε).card ≤ s
  · obtain ⟨items, hcontains, hcontained, hcard⟩ :=
      Finset.exists_subsuperset_card_eq hsub hsize hallowed
    exact ⟨items, Or.inl hcard, hcontains, hcontained⟩
  · exact ⟨mandatory overlap ε, Or.inr (by omega), Finset.Subset.rfl, hsub⟩

structure OrderedPiece where
  left₁ : ℝ
  right₁ : ℝ
  left₂ : ℝ
  right₂ : ℝ
  first_order : left₁ ≤ right₁
  ordered : right₁ ≤ left₂
  second_order : left₂ ≤ right₂

def OrderedPiece.region (piece : OrderedPiece) : Set ℝ :=
  Ico piece.left₁ piece.right₁ ∪ Ico piece.left₂ piece.right₂

noncomputable def intervalOverlap (index left right : ℝ) : ℝ :=
  clip index right - clip index left

noncomputable def OrderedPiece.row (piece : OrderedPiece) {m : ℕ} (item : Fin m) : ℝ :=
  intervalOverlap item.val piece.left₁ piece.right₁ +
    intervalOverlap item.val piece.left₂ piece.right₂

private theorem clip_low {index point : ℝ} (hle : point ≤ index) : clip index point = 0 := by
  simp [clip, max_eq_left (sub_nonpos.mpr hle)]

private theorem clip_high {index point : ℝ} (hle : index + 1 ≤ point) : clip index point = 1 := by
  have hdiff : 1 ≤ point - index := by linarith
  exact min_eq_left (hdiff.trans (le_max_right _ _))

private theorem clip_monotone (index : ℝ) : Monotone (clip index) :=
  fun _ _ hle => min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hle _))

private theorem intervalOverlap_zero {index left right : ℝ} (horder : left ≤ right)
    (houtside : right ≤ index ∨ index + 1 ≤ left) : intervalOverlap index left right = 0 := by
  rcases houtside with hbefore | hafter
  · simp [intervalOverlap, clip_low hbefore, clip_low (horder.trans hbefore)]
  · simp [intervalOverlap, clip_high hafter, clip_high (hafter.trans horder)]

private theorem intervalOverlap_one {index left right : ℝ} (hleft : left ≤ index)
    (hright : index + 1 ≤ right) : intervalOverlap index left right = 1 := by
  simp [intervalOverlap, clip_low hleft, clip_high hright]

private theorem intervalOverlap_touches {m : ℕ} (item : Fin m) {left right : ℝ}
    (horder : left ≤ right) (hpos : 0 < intervalOverlap item.val left right) :
    (itemCell item ∩ Ico left right).Nonempty := by
  have hlo : (item.val : ℝ) < right := lt_of_not_ge fun h =>
    (intervalOverlap_zero horder (Or.inl h)).not_gt hpos
  have hhi : left < (item.val : ℝ) + 1 := lt_of_not_ge fun h =>
    (intervalOverlap_zero horder (Or.inr h)).not_gt hpos
  have hlen : left < right := lt_of_le_of_ne horder (fun heq => by
    simp [intervalOverlap, heq] at hpos)
  exact ⟨max (item.val : ℝ) left, ⟨le_max_left _ _,
    max_lt (lt_add_one _) hhi⟩, ⟨le_max_right _ _, max_lt hlo hlen⟩⟩

theorem row_mem_unit (piece : OrderedPiece) {m : ℕ} (item : Fin m) :
    piece.row item ∈ Icc (0 : ℝ) 1 := by
  have hfirst := clip_monotone (item.val : ℝ) piece.first_order
  have hgap := clip_monotone (item.val : ℝ) piece.ordered
  have hsecond := clip_monotone (item.val : ℝ) piece.second_order
  have hlow : 0 ≤ clip item.val piece.left₁ := le_min zero_le_one (le_max_left _ _)
  have hhigh : clip item.val piece.right₂ ≤ 1 := min_le_left _ _
  constructor <;> unfold OrderedPiece.row intervalOverlap <;> linarith

theorem row_positive_touches (piece : OrderedPiece) {m : ℕ} (item : Fin m)
    (hpos : 0 < piece.row item) : (itemCell item ∩ piece.region).Nonempty := by
  by_cases hfirst : 0 < intervalOverlap item.val piece.left₁ piece.right₁
  · obtain ⟨point, hcell, hmem⟩ := intervalOverlap_touches item piece.first_order hfirst
    exact ⟨point, hcell, Or.inl hmem⟩
  · have hsecond : 0 < intervalOverlap item.val piece.left₂ piece.right₂ := by
      unfold OrderedPiece.row at hpos
      linarith
    obtain ⟨point, hcell, hmem⟩ := intervalOverlap_touches item piece.second_order hsecond
    exact ⟨point, hcell, Or.inr hmem⟩

theorem row_one_of_cell_subset (piece : OrderedPiece) {m : ℕ} (item : Fin m)
    (hsub : itemCell item ⊆ piece.region) : piece.row item = 1 := by
  let index : ℝ := item.val
  have hstart : index ∈ itemCell item := ⟨le_rfl, lt_add_one _⟩
  have hlast (hlo : index ≤ piece.right₂) : index + 1 ≤ piece.right₂ := by
    by_contra! hlt
    have hmem := hsub (show piece.right₂ ∈ itemCell item from ⟨hlo, hlt⟩)
    rcases hmem with hfirst | hsecond
    · exact (not_lt_of_ge (piece.ordered.trans piece.second_order)) hfirst.2
    · exact (lt_irrefl _) hsecond.2
  rcases hsub hstart with hfirst | hsecond
  · change piece.left₁ ≤ index ∧ index < piece.right₁ at hfirst
    by_cases hfit : index + 1 ≤ piece.right₁
    · unfold OrderedPiece.row
      rw [intervalOverlap_one hfirst.1 hfit,
        intervalOverlap_zero piece.second_order (Or.inr (hfit.trans piece.ordered)), add_zero]
    · have hjoin : piece.left₂ = piece.right₁ := by
        have hhit := hsub (show piece.right₁ ∈ itemCell item from
          ⟨hfirst.2.le, lt_of_not_ge hfit⟩)
        rcases hhit with hbad | hnext
        · exact ((lt_irrefl _) hbad.2).elim
        · exact le_antisymm hnext.1 piece.ordered
      have hright := hlast (hfirst.2.le.trans (piece.ordered.trans piece.second_order))
      change intervalOverlap index piece.left₁ piece.right₁ +
        intervalOverlap index piece.left₂ piece.right₂ = 1
      rw [hjoin, intervalOverlap, intervalOverlap, clip_low hfirst.1, clip_high hright]
      ring
  · change piece.left₂ ≤ index ∧ index < piece.right₂ at hsecond
    unfold OrderedPiece.row
    rw [intervalOverlap_zero piece.first_order (Or.inl (piece.ordered.trans hsecond.1)),
      intervalOverlap_one hsecond.1 (hlast hsecond.2.le), zero_add]

noncomputable def core {m : ℕ} (row : Fin m → ℝ) : Finset (Fin m) :=
  open Classical in Finset.univ.filter fun item => row item = 1

noncomputable def support {m : ℕ} (row : Fin m → ℝ) : Finset (Fin m) :=
  open Classical in Finset.univ.filter fun item => 0 < row item

noncomputable def partialItems {m : ℕ} (row : Fin m → ℝ) : Finset (Fin m) :=
  open Classical in Finset.univ.filter fun item => 0 < row item ∧ row item < 1

private theorem intervalOverlap_zero_or_whole {index left right : ℝ} (horder : left ≤ right)
    (hleft : ¬ (index < left ∧ left < index + 1))
    (hright : ¬ (index < right ∧ right < index + 1)) :
    intervalOverlap index left right = 0 ∨ (left ≤ index ∧ index + 1 ≤ right) := by
  by_cases hbefore : right ≤ index
  · exact Or.inl (intervalOverlap_zero horder (Or.inl hbefore))
  by_cases hafter : index + 1 ≤ left
  · exact Or.inl (intervalOverlap_zero horder (Or.inr hafter))
  refine Or.inr ⟨?_, ?_⟩
  · exact le_of_not_gt fun hlt => hleft ⟨hlt, lt_of_not_ge hafter⟩
  · exact le_of_not_gt fun hlt => hright ⟨lt_of_not_ge hbefore, hlt⟩

theorem partialItems_card (piece : OrderedPiece) (m : ℕ) :
    (partialItems (piece.row (m := m))).card ≤ 4 := by
  classical
  let edge : Fin 4 → ℝ := ![piece.left₁, piece.right₁, piece.left₂, piece.right₂]
  let cells (point : ℝ) := (Finset.univ : Finset (Fin m)).filter
    fun item => (item.val : ℝ) < point ∧ point < (item.val : ℝ) + 1
  have hsingle (point : ℝ) : (cells point).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro first second hfirst hsecond
    have ha := (Finset.mem_filter.mp hfirst).2
    have hb := (Finset.mem_filter.mp hsecond).2
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hgap : (first.val : ℝ) + 1 ≤ second.val := by exact_mod_cast hlt
      linarith
    · have hgap : (second.val : ℝ) + 1 ≤ first.val := by exact_mod_cast hlt
      linarith
  have hcover : partialItems (piece.row (m := m)) ⊆
      (Finset.univ : Finset (Fin 4)).biUnion (fun endpoint => cells (edge endpoint)) := by
    intro item hitem
    have hpart := (Finset.mem_filter.mp hitem).2
    by_contra hnot
    have hmiss (endpoint : Fin 4) : ¬ ((item.val : ℝ) < edge endpoint ∧
        edge endpoint < (item.val : ℝ) + 1) := fun hhit =>
      hnot (Finset.mem_biUnion.mpr ⟨endpoint, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩⟩)
    rcases intervalOverlap_zero_or_whole piece.first_order (hmiss 0) (hmiss 1) with hzero | hwhole
    · rcases intervalOverlap_zero_or_whole piece.second_order (hmiss 2) (hmiss 3) with hzero' | hwhole'
      · simp [OrderedPiece.row, hzero, hzero'] at hpart
      · simp [OrderedPiece.row, hzero, intervalOverlap_one hwhole'.1 hwhole'.2] at hpart
    · have hzero' := intervalOverlap_zero piece.second_order
        (Or.inr (hwhole.2.trans piece.ordered))
      simp [OrderedPiece.row, intervalOverlap_one hwhole.1 hwhole.2, hzero'] at hpart
  have hbound := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 4))
    (fun endpoint => cells (edge endpoint)) 1 (fun endpoint _ => hsingle (edge endpoint))
  exact (Finset.card_le_card hcover).trans (by simpa using hbound)

theorem selection_between_core_support {piece : OrderedPiece} {m : ℕ}
    {items : Finset (Fin m)} (hcore : core piece.row ⊆ items) (hsupport : items ⊆ support piece.row) :
    HasAtMostIntervals 2 items := by
  apply selection_hasAtMostTwoIntervals
  · intro item hcell
    exact hcore (Finset.mem_filter.mpr ⟨Finset.mem_univ _, row_one_of_cell_subset piece item hcell⟩)
  · intro item hitem
    exact row_positive_touches piece item (Finset.mem_filter.mp (hsupport hitem)).2

theorem core_subset_support {m : ℕ} (row : Fin m → ℝ) : core row ⊆ support row := by
  intro item hitem
  have hone : row item = 1 := (Finset.mem_filter.mp hitem).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hone]; exact zero_lt_one⟩

theorem thresholdAdmissible_between_core_support {m s q : ℕ} {row : Fin m → ℝ} {ε : ℝ}
    {items : Finset (Fin m)} (hε : 0 < ε) (hadm : ThresholdAdmissible row ε s q items) :
    core row ⊆ items ∧ items ⊆ support row := by
  constructor
  · intro item hitem
    have hone : row item = 1 := (Finset.mem_filter.mp hitem).2
    exact hadm.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  · intro item hitem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hε.trans_le (Finset.mem_filter.mp (hadm.2.2 hitem)).2⟩

theorem thresholdAdmissible_two_intervals {piece : OrderedPiece} {m s q : ℕ} {ε : ℝ}
    {items : Finset (Fin m)} (hε : 0 < ε) (hadm : ThresholdAdmissible piece.row ε s q items) :
    HasAtMostIntervals 2 items := by
  obtain ⟨hcore, hsupport⟩ := thresholdAdmissible_between_core_support hε hadm
  exact selection_between_core_support hcore hsupport

theorem thresholdAdmissible_inter_two_intervals {piece : OrderedPiece} {m s q : ℕ} {ε : ℝ}
    {first second : Finset (Fin m)} (hε : 0 < ε)
    (hfirst : ThresholdAdmissible piece.row ε s q first)
    (hsecond : ThresholdAdmissible piece.row ε s q second) : HasAtMostIntervals 2 (first ∩ second) := by
  obtain ⟨hfirstCore, hfirstSup⟩ := thresholdAdmissible_between_core_support hε hfirst
  obtain ⟨hsecondCore, _⟩ := thresholdAdmissible_between_core_support hε hsecond
  exact selection_between_core_support
    (fun _ hcore => Finset.mem_inter.mpr ⟨hfirstCore hcore, hsecondCore hcore⟩)
    (Finset.inter_subset_left.trans hfirstSup)

private theorem erase_max_preserves_two {m : ℕ} {items : Finset (Fin m)}
    (hne : items.Nonempty) (hgeom : HasAtMostIntervals 2 items) :
    HasAtMostIntervals 2 (items.erase (items.max' hne)) := by
  classical
  let last := items.max' hne
  obtain ⟨intervals, hcount, hrepr⟩ := hgeom
  let trim (bounds : ℕ × ℕ) : ℕ × ℕ := (bounds.1, min bounds.2 last.val)
  refine ⟨intervals.image trim, Finset.card_image_le.trans hcount, ?_⟩
  ext item
  constructor
  · intro hitem
    obtain ⟨hneLast, hin⟩ := Finset.mem_erase.mp hitem
    have hlt : item < last := lt_of_le_of_ne (items.le_max' item hin) hneLast
    rw [hrepr] at hin
    obtain ⟨bounds, hbounds, hhit⟩ := Finset.mem_biUnion.mp hin
    refine Finset.mem_biUnion.mpr ⟨trim bounds, Finset.mem_image_of_mem trim hbounds, ?_⟩
    simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hhit ⊢
    exact ⟨hhit.1, lt_min hhit.2 hlt⟩
  · intro hitem
    obtain ⟨clipped, hclipped, hhit⟩ := Finset.mem_biUnion.mp hitem
    obtain ⟨bounds, hbounds, rfl⟩ := Finset.mem_image.mp hclipped
    have hinside : bounds.1 ≤ item.val ∧ item.val < min bounds.2 last.val :=
      (Finset.mem_filter.mp hhit).2
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · exact ne_of_lt (lt_min_iff.mp hinside.2).2
    · rw [hrepr]
      exact Finset.mem_biUnion.mpr ⟨bounds, hbounds,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinside.1, (lt_min_iff.mp hinside.2).1⟩⟩

theorem own_endpoint_deletion {m q : ℕ} {items : Finset (Fin m)}
    (hne : items.Nonempty) (hsize : items.card ≤ q) (hgeom : HasAtMostIntervals 2 items) :
    ∃ last ∈ items, (∀ item ∈ items, item ≤ last) ∧ (items \ items.erase last).card = 1 ∧
      IsDeletionWitness (q - 1) (HasAtMostIntervals 2) items (items.erase last) := by
  classical
  let last := items.max' hne
  have hlast : last ∈ items := items.max'_mem hne
  have hdiff : items \ items.erase last = {last} := by
    ext item
    by_cases heq : item = last
    · subst item
      simp [hlast]
    · simp [heq]
  refine ⟨last, hlast, fun item hin => items.le_max' item hin, by simp [hdiff],
    Finset.erase_subset _ _, by simp [hdiff], ?_, erase_max_preserves_two hne hgeom⟩
  rw [Finset.card_erase_of_mem hlast]
  exact Nat.sub_le_sub_right hsize _

theorem exists_piece_score {piece : OrderedPiece} {m s q : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hhalf : ε ≤ 1 - ε) (hsmall : ((m : ℝ) + 1) * ε < 1)
    (hsPos : 0 < s) (hsq : s ≤ q) (hceil : q ≤ s + 1)
    (hs : (s : ℝ) ≤ ∑ item : Fin m, piece.row item)
    (hq : ∑ item : Fin m, piece.row item ≤ (q : ℝ))
    {Value : Type*} [LinearOrder Value] (score : Finset (Fin m) → Value) :
    ∃ threshold, ∀ items, ThresholdAdmissible piece.row ε s q items → ∃ lower upper,
      IsDeletionWitness (q - 1) (HasAtMostIntervals 2) items lower ∧
      IsDeletionWitness (q - 1) (HasAtMostIntervals 2) items upper ∧
      score lower ≤ threshold ∧ threshold ≤ score upper := by
  classical
  let family : Finset (Finset (Fin m)) := Finset.univ.filter (ThresholdAdmissible piece.row ε s q)
  have hmem (items : Finset (Fin m)) : items ∈ family ↔ ThresholdAdmissible piece.row ε s q items :=
    by simp [family]
  obtain ⟨hmandatory, hallowed⟩ := threshold_card_bounds hε.le hsmall (row_mem_unit piece) hs hq
  obtain ⟨items, hadm⟩ := exists_thresholdAdmissible hhalf hceil hmandatory hallowed
  have hfamily : family.Nonempty := ⟨items, (hmem _).2 hadm⟩
  have hcard {items : Finset (Fin m)} (hadm : ThresholdAdmissible piece.row ε s q items) :
      s ≤ items.card ∧ items.card ≤ q := by
    rcases hadm.1 with h | h <;> omega
  have hadmissible : ∀ items ∈ family,
      IsAdmissible s (core piece.row) (partialItems piece.row) items := by
    intro items hin
    have hadm := (hmem items).1 hin
    obtain ⟨hcore, hsupport⟩ := thresholdAdmissible_between_core_support hε hadm
    refine ⟨?_, hcore, ?_⟩
    · rcases hadm.1 with h | h <;> omega
    · intro item hitem
      by_cases hone : piece.row item = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hone⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (hsupport hitem)).2, lt_of_le_of_ne (row_mem_unit piece item).2 hone⟩)
  have hsize : ∀ items ∈ family, items.card ≤ (q - 1) + 1 := by
    intro items hin
    have h := (hcard ((hmem items).1 hin)).2
    omega
  have hinter : ∀ first ∈ family, ∀ second ∈ family, first ≠ second →
      HasAtMostIntervals 2 (first ∩ second) := by
    intro first hfirst second hsecond _
    exact thresholdAdmissible_inter_two_intervals hε ((hmem first).1 hfirst) ((hmem second).1 hsecond)
  have hself : ∀ items ∈ family, ∃ residual,
      IsDeletionWitness (q - 1) (HasAtMostIntervals 2) items residual := by
    intro items hin
    have hadm := (hmem items).1 hin
    obtain ⟨hlower, hupper⟩ := hcard hadm
    obtain ⟨last, _, _, _, hw⟩ := own_endpoint_deletion (Finset.card_pos.mp (hsPos.trans_le hlower))
      hupper (thresholdAdmissible_two_intervals hε hadm)
    exact ⟨items.erase last, hw⟩
  obtain ⟨threshold, hthreshold⟩ := FairDivision.Finite.AdmissibleScoreIntervals.exists_common_threshold
    hfamily score (partialItems_card piece m) hadmissible hsize hinter hself
  exact ⟨threshold, fun items hadm => hthreshold items ((hmem _).2 hadm)⟩

private theorem slot_finish_le_start {n : ℕ} (m : ℕ) (weight : Weights n) (label : Fin n)
    {first second : Slot n} (hlt : first.val < second.val) :
    slotPrefix m weight first.val + (m : ℝ) * weight.val (label, first) ≤
      slotPrefix m weight second.val := by
  classical
  have hsingle : (∑ slot : Slot n, if slot = first then weight.val (label, first) else 0) =
      weight.val (label, first) := by simp
  unfold slotPrefix
  rw [← mul_add, ← hsingle, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  apply Finset.sum_le_sum
  intro slot _
  by_cases heq : slot = first
  · subst slot
    simpa [hlt] using Finset.single_le_sum
      (f := fun other : Fin n => weight.val (other, first))
      (fun other _ => weight.property.1 (other, first)) (Finset.mem_univ label)
  · by_cases hbefore : slot.val < first.val
    · simp [heq, hbefore, hbefore.trans hlt]
    · simp only [heq, hbefore, ite_false, zero_add]
      split_ifs
      · exact Finset.sum_nonneg fun other _ => weight.property.1 (other, slot)
      · exact le_rfl

theorem exists_orderedPiece_for_overlap {n m : ℕ} {weight : Weights n}
    (hsource : weight ∈ source n) (label : Fin n) :
    ∃ piece : OrderedPiece, piece.row (m := m) = overlap weight label := by
  classical
  let vertices := (finiteSimplexSupport weight).filter fun vertex => vertex.1 = label
  let slots : Finset (Slot n) := vertices.image Prod.snd
  have hcount : slots.card ≤ 2 :=
    Finset.card_image_le.trans ((show Allowed (finiteSimplexSupport weight) from hsource).2.1 label)
  have hslots (slot : Slot n) : slot ∈ slots ↔ 0 < weight.val (label, slot) := by
    constructor
    · intro hslot
      obtain ⟨⟨other, placed⟩, hvertex, hplaced⟩ := Finset.mem_image.mp hslot
      obtain ⟨hvertex, hlabel⟩ := Finset.mem_filter.mp hvertex
      change other = label at hlabel
      change placed = slot at hplaced
      subst other
      subst placed
      exact (mem_finiteSimplexSupport_iff weight (label, slot)).1 hvertex
    · intro hpos
      exact Finset.mem_image.mpr ⟨(label, slot), Finset.mem_filter.mpr
        ⟨(mem_finiteSimplexSupport_iff weight (label, slot)).2 hpos, rfl⟩, rfl⟩
  let start (slot : Slot n) := slotPrefix m weight slot.val
  let finish (slot : Slot n) := start slot + (m : ℝ) * weight.val (label, slot)
  have horder (slot : Slot n) : start slot ≤ finish slot :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) (weight.property.1 (label, slot)))
  have hrow (item : Fin m) : overlap weight label item =
      ∑ slot ∈ slots, intervalOverlap item.val (start slot) (finish slot) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ slots)
    intro slot _ hout
    have hzero : weight.val (label, slot) = 0 :=
      le_antisymm (le_of_not_gt fun hpos => hout ((hslots slot).2 hpos)) (weight.property.1 _)
    simp [intervalOverlap, finish, hzero]
  have pair (first second : Slot n) (hlt : first < second) (heq : slots = {first, second}) :
      ∃ piece : OrderedPiece, piece.row (m := m) = overlap weight label := by
    refine ⟨⟨start first, finish first, start second, finish second,
      horder first, slot_finish_le_start m weight label hlt, horder second⟩, ?_⟩
    funext item
    rw [hrow item, heq]
    simp [OrderedPiece.row, Finset.sum_pair (ne_of_lt hlt)]
  by_cases hempty : slots.card = 0
  · refine ⟨⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl⟩, ?_⟩
    funext item
    rw [hrow item, Finset.card_eq_zero.mp hempty]
    simp [OrderedPiece.row, intervalOverlap]
  by_cases hone : slots.card = 1
  · obtain ⟨slot, heq⟩ := Finset.card_eq_one.mp hone
    refine ⟨⟨start slot, finish slot, finish slot, finish slot, horder slot, le_rfl, le_rfl⟩, ?_⟩
    funext item
    rw [hrow item, heq]
    simp [OrderedPiece.row, intervalOverlap]
  · obtain ⟨first, second, hne, heq⟩ := Finset.card_eq_two.mp (show slots.card = 2 by omega)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact pair first second hlt heq
    · exact pair second first hlt (heq.trans (Finset.pair_comm first second))

private theorem roundingEpsilon_bounds (n m : ℕ) :
    0 < roundingEpsilon n m ∧ roundingEpsilon n m ≤ 1 - roundingEpsilon n m ∧
      ((m : ℝ) + 1) * roundingEpsilon n m < 1 := by
  let denom : ℝ := 2 * ((n : ℝ) + 1) * ((m : ℝ) + 1)
  have hd : 0 < denom := by dsimp [denom]; positivity
  have hcross : 0 ≤ (n : ℝ) * (m : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hhalf : roundingEpsilon n m ≤ 1 / 2 := by
    change 1 / denom ≤ 1 / 2
    apply (div_le_iff₀ hd).2
    dsimp [denom]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  refine ⟨one_div_pos.mpr hd, by linarith, ?_⟩
  change ((m : ℝ) + 1) * (1 / denom) < 1
  rw [mul_one_div]
  apply (div_lt_iff₀ hd).2
  dsimp [denom]
  nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

private theorem quota_bounds {n m : ℕ} (hn : 0 < n) :
    m / n ≤ upperSize n m ∧ upperSize n m ≤ m / n + 1 ∧
    ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / n ∧ (m : ℝ) / n ≤ (upperSize n m : ℝ) := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdiv : (n : ℝ) * ((m / n : ℕ) : ℝ) + ((m % n : ℕ) : ℝ) = m := by
    exact_mod_cast Nat.div_add_mod m n
  have hrem : ((m % n : ℕ) : ℝ) < n := by exact_mod_cast Nat.mod_lt m hn
  refine ⟨?_, ?_, (le_div_iff₀ hnReal).2 ?_, (div_le_iff₀ hnReal).2 ?_⟩
  · unfold upperSize
    omega
  · unfold upperSize
    split_ifs <;> omega
  · linarith [Nat.cast_nonneg (α := ℝ) (m % n)]
  · unfold upperSize
    split_ifs with hzero
    · simp only [Nat.add_zero]
      rw [hzero, Nat.cast_zero, add_zero] at hdiv
      linarith
    · push_cast
      linarith

theorem balanced_overlap_support {n m : ℕ} {weight : Weights n} (hslice : weight ∈ slice n)
    (label : Fin n) :
    let row := overlap (m := m) weight label
    let ε := roundingEpsilon n m
    let s := m / n
    let q := upperSize n m
    (mandatory row ε).card ≤ q ∧ s ≤ (allowed row ε).card ∧
      (partialItems row).card ≤ 4 ∧
      (∃ items, ThresholdAdmissible row ε s q items) ∧
      ∃ piece : OrderedPiece, piece.row (m := m) = row := by
  have hn : 0 < n := Nat.zero_lt_of_lt label.isLt
  obtain ⟨piece, hrow⟩ := exists_orderedPiece_for_overlap (m := m) hslice.1 label
  have hsum : ∑ item : Fin m, piece.row item = (m : ℝ) / n := by
    rw [hrow, sum_overlap_row, hslice.2 label, div_eq_mul_inv]
  obtain ⟨_, hceil, hs, hq⟩ := quota_bounds (m := m) hn
  obtain ⟨hε, hhalf, hsmall⟩ := roundingEpsilon_bounds n m
  obtain ⟨hmandatory, hallowed⟩ := threshold_card_bounds hε.le hsmall (row_mem_unit piece)
    (hs.trans_eq hsum.symm) (hsum.trans_le hq)
  dsimp only
  rw [← hrow]
  exact ⟨hmandatory, hallowed, partialItems_card piece m,
    exists_thresholdAdmissible hhalf hceil hmandatory hallowed, piece, rfl⟩

theorem exists_balanced_overlap_score {n m : ℕ} {weight : Weights n} (hslice : weight ∈ slice n)
    (label : Fin n) (hm : n ≤ m) {Value : Type*} [LinearOrder Value]
    (score : Finset (Fin m) → Value) :
    ∃ threshold, ∀ items, ThresholdAdmissible (overlap weight label) (roundingEpsilon n m)
      (m / n) (upperSize n m) items → ∃ lower upper,
      IsDeletionWitness (upperSize n m - 1) (HasAtMostIntervals 2) items lower ∧
      IsDeletionWitness (upperSize n m - 1) (HasAtMostIntervals 2) items upper ∧
      score lower ≤ threshold ∧ threshold ≤ score upper := by
  have hn : 0 < n := Nat.zero_lt_of_lt label.isLt
  have hsPos : 0 < m / n := (Nat.le_div_iff_mul_le hn).2 (by simpa using hm)
  obtain ⟨piece, hrow⟩ := exists_orderedPiece_for_overlap (m := m) hslice.1 label
  have hsum : ∑ item : Fin m, piece.row item = (m : ℝ) / n := by
    rw [hrow, sum_overlap_row, hslice.2 label, div_eq_mul_inv]
  obtain ⟨hsq, hceil, hs, hq⟩ := quota_bounds (m := m) hn
  obtain ⟨hε, hhalf, hsmall⟩ := roundingEpsilon_bounds n m
  rw [← hrow]
  exact exists_piece_score hε hhalf hsmall hsPos hsq hceil
    (hs.trans_eq hsum.symm) (hsum.trans_le hq) score


end FairDivision.BF.Addendum.HeterogeneousTwoSupport
