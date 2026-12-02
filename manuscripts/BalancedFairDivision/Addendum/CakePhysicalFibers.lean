import BalancedFairDivision.Addendum.CakePhysicalPieces
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! Paths between ordered endpoint encodings of one physical cake piece. -/

open Set MeasureTheory

namespace BalancedFairDivision.Addendum.CakePhysicalFibers

open CakePhysicalPieces (Piece piece fixedLength mk_eq_mk_iff)

abbrev Ends := CakePhysicalPieces.Endpoints
abbrev Ordered := CakePhysicalPieces.Ordered
abbrev length := CakePhysicalPieces.endpointLength
abbrev intervalUnion := CakePhysicalPieces.endpointSet

def sortWithDouble (left right point : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (min left point, min right point, max left point, max right point)

theorem continuous_sortWithDouble (left right : ℝ) :
    Continuous (sortWithDouble left right) :=
  (continuous_const.min continuous_id).prodMk
    ((continuous_const.min continuous_id).prodMk
      ((continuous_const.max continuous_id).prodMk (continuous_const.max continuous_id)))

theorem isPathConnected_sortWithDouble (left right : ℝ) :
    IsPathConnected (sortWithDouble left right '' Icc (0 : ℝ) 1) :=
  ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩).image
    (continuous_sortWithDouble left right)

private theorem ae_singleton_interval (point : ℝ) :
    Icc point point =ᵐ[volume] (∅ : Set ℝ) := by
  rw [Icc_self, ae_eq_empty, measure_singleton]

private theorem ae_union_singleton_left (point : ℝ) (piece : Set ℝ) :
    Icc point point ∪ piece =ᵐ[volume] piece := by
  filter_upwards [ae_singleton_interval point] with x hx
  change (x ∈ Icc point point) = (x ∈ (∅ : Set ℝ)) at hx
  have hfalse : x ∉ Icc point point := fun h => (hx.mp h).elim
  exact propext ⟨fun h => h.elim (fun hmem => (hfalse hmem).elim) id, Or.inr⟩

private theorem ae_union_singleton_right (point : ℝ) (piece : Set ℝ) :
    piece ∪ Icc point point =ᵐ[volume] piece := by
  rw [union_comm]
  exact ae_union_singleton_left point piece

theorem sortWithDouble_spec {left right : ℝ} (hleft : 0 ≤ left)
    (horder : left ≤ right) (hright : right ≤ 1) {point : ℝ} (hpoint : point ∈ Icc 0 1) :
    Ordered (sortWithDouble left right point) ∧
    length (sortWithDouble left right point) = right - left ∧
    intervalUnion (sortWithDouble left right point) =ᵐ[volume] Icc left right := by
  rcases hpoint with ⟨hpoint₀, hpoint₁⟩
  rcases le_total point left with hlow | hlow
  · simp only [sortWithDouble, min_eq_right hlow, min_eq_right (hlow.trans horder),
      max_eq_left hlow, max_eq_left (hlow.trans horder), length, intervalUnion,
      CakePhysicalPieces.endpointLength, CakePhysicalPieces.endpointSet]
    exact ⟨⟨hpoint₀, le_rfl, hlow, horder, hright⟩, by ring,
      ae_union_singleton_left point _⟩
  rcases le_total point right with hhigh | hhigh
  · simp only [sortWithDouble, min_eq_left hlow, min_eq_right hhigh,
      max_eq_right hlow, max_eq_left hhigh, length, intervalUnion,
      CakePhysicalPieces.endpointLength, CakePhysicalPieces.endpointSet]
    exact ⟨⟨hleft, hlow, le_rfl, hhigh, hright⟩, by ring,
      by rw [Icc_union_Icc_eq_Icc hlow hhigh]⟩
  · simp only [sortWithDouble, min_eq_left hlow, min_eq_left hhigh,
      max_eq_right hlow, max_eq_right hhigh, length, intervalUnion,
      CakePhysicalPieces.endpointLength, CakePhysicalPieces.endpointSet]
    exact ⟨⟨hleft, horder, hhigh, le_rfl, hpoint₁⟩, by ring,
      ae_union_singleton_right point _⟩

def Separated (ends : Ends) : Prop :=
  ends.1 < ends.2.1 ∧ ends.2.1 < ends.2.2.1 ∧ ends.2.2.1 < ends.2.2.2

private theorem separated_or_sorted (ends : Ends) (hord : Ordered ends)
    (hlen : 0 < length ends) : Separated ends ∨
      ∃ left right point : ℝ, 0 ≤ left ∧ left < right ∧ right ≤ 1 ∧ point ∈ Icc 0 1 ∧
        ends = sortWithDouble left right point := by
  obtain ⟨start, first, second, finish⟩ := ends
  change 0 ≤ start ∧ start ≤ first ∧ first ≤ second ∧ second ≤ finish ∧ finish ≤ 1 at hord
  obtain ⟨hstart, hfirst, hgap, hsecond, hfinish⟩ := hord
  change 0 < (first - start) + (finish - second) at hlen
  rcases hfirst.eq_or_lt with rfl | hfirst
  · right
    refine ⟨second, finish, start, hstart.trans hgap, by linarith, hfinish,
      ⟨hstart, hgap.trans (hsecond.trans hfinish)⟩, ?_⟩
    simp [sortWithDouble, min_eq_right hgap, min_eq_right (hgap.trans hsecond),
      max_eq_left hgap, max_eq_left (hgap.trans hsecond)]
  rcases hsecond.eq_or_lt with rfl | hsecond
  · right
    refine ⟨start, first, second, hstart, hfirst, hgap.trans hfinish,
      ⟨hstart.trans (hfirst.le.trans hgap), hfinish⟩, ?_⟩
    have hle := hfirst.le.trans hgap
    simp [sortWithDouble, min_eq_left hle, min_eq_left hgap, max_eq_right hle,
      max_eq_right hgap]
  rcases hgap.eq_or_lt with rfl | hgap
  · right
    refine ⟨start, finish, first, hstart, hfirst.trans hsecond, hfinish,
      ⟨hstart.trans hfirst.le, hsecond.le.trans hfinish⟩, ?_⟩
    simp [sortWithDouble, min_eq_left hfirst.le, min_eq_right hsecond.le,
      max_eq_right hfirst.le, max_eq_left hsecond.le]
  · exact Or.inl ⟨hfirst, hgap, hsecond⟩

private theorem interval_subset_of_ae {left right : ℝ} (horder : left < right)
    {target : Set ℝ} (hclosed : IsClosed target)
    (hae : ∀ᵐ x ∂volume, x ∈ Icc left right → x ∈ target) : Icc left right ⊆ target := by
  rw [← closure_Ioo horder.ne]
  apply closure_minimal _ hclosed
  have hnull : Ioo left right \ target =ᵐ[volume] (∅ : Set ℝ) := by
    filter_upwards [hae] with x hx
    apply propext
    exact ⟨fun h => h.2 (hx (Ioo_subset_Icc_self h.1)), fun h => h.elim⟩
  have hempty := ((isOpen_Ioo.sdiff hclosed).ae_eq_empty_iff_eq (μ := volume)).mp hnull
  exact sdiff_eq_empty.mp hempty

private theorem interval_subset_one_of_gap {left right start first second finish : ℝ}
    (horder : left ≤ right) (hgap : first < second)
    (hsub : Icc left right ⊆ Icc start first ∪ Icc second finish) :
    Icc left right ⊆ Icc start first ∨ Icc left right ⊆ Icc second finish := by
  rcases hsub ⟨le_rfl, horder⟩ with (hll : left ∈ Icc start first) | (hlr : left ∈ Icc second finish)
  · rcases hsub ⟨horder, le_rfl⟩ with (hrl : right ∈ Icc start first) | (hrr : right ∈ Icc second finish)
    · exact Or.inl ((Icc_subset_Icc_iff horder).2 ⟨hll.1, hrl.2⟩)
    · have hmid : (first + second) / 2 ∈ Icc left right :=
        ⟨by linarith [hll.2], by linarith [hrr.1]⟩
      rcases hsub hmid with (hm : (first + second) / 2 ∈ Icc start first) |
        (hm : (first + second) / 2 ∈ Icc second finish)
      · linarith [hm.2]
      · linarith [hm.1]
  · rcases hsub ⟨horder, le_rfl⟩ with (hrl : right ∈ Icc start first) | (hrr : right ∈ Icc second finish)
    · linarith [hlr.1, hrl.2]
    · exact Or.inr ((Icc_subset_Icc_iff horder).2 ⟨hlr.1, hrr.2⟩)

private theorem split_subset {first second : Ends} (hf : Separated first)
  (hs : Separated second) (heq : intervalUnion first = intervalUnion second) :
    second.1 ≤ first.1 ∧ first.2.1 ≤ second.2.1 ∧
    second.2.2.1 ≤ first.2.2.1 ∧ first.2.2.2 ≤ second.2.2.2 := by
  rcases hf with ⟨hf₁, hf₂, hf₃⟩
  rcases hs with ⟨hs₁, hs₂, hs₃⟩
  have hl : Icc first.1 first.2.1 ⊆ intervalUnion second := by
    rw [← heq]; exact subset_union_left
  have hr : Icc first.2.2.1 first.2.2.2 ⊆ intervalUnion second := by
    rw [← heq]; exact subset_union_right
  have hleft : Icc first.1 first.2.1 ⊆ Icc second.1 second.2.1 := by
    rcases interval_subset_one_of_gap hf₁.le hs₂ hl with h | h
    · exact h
    · have hbad := ((Icc_subset_Icc_iff hf₁.le).1 h).1
      have hmem : second.1 ∈ intervalUnion first := by rw [heq]; exact Or.inl ⟨le_rfl, hs₁.le⟩
      rcases hmem with hmem | hmem
      · linarith [hmem.1]
      · linarith [hmem.1]
  have hright : Icc first.2.2.1 first.2.2.2 ⊆ Icc second.2.2.1 second.2.2.2 := by
    rcases interval_subset_one_of_gap hf₃.le hs₂ hr with h | h
    · have hbad := ((Icc_subset_Icc_iff hf₃.le).1 h).2
      have hmem : second.2.2.2 ∈ intervalUnion first := by
        rw [heq]; exact Or.inr ⟨hs₃.le, le_rfl⟩
      rcases hmem with hmem | hmem
      · linarith [hmem.2]
      · linarith [hmem.2]
    · exact h
  exact ⟨((Icc_subset_Icc_iff hf₁.le).1 hleft).1, ((Icc_subset_Icc_iff hf₁.le).1 hleft).2,
    ((Icc_subset_Icc_iff hf₃.le).1 hright).1, ((Icc_subset_Icc_iff hf₃.le).1 hright).2⟩

private theorem closed_subset_of_split_ae {ends : Ends} (hsep : Separated ends)
    {target : Set ℝ} (hc : IsClosed target) (hae : intervalUnion ends =ᵐ[volume] target) :
    intervalUnion ends ⊆ target := by
  apply union_subset
  · apply interval_subset_of_ae hsep.1 hc
    filter_upwards [hae] with x hx hmem
    change (x ∈ intervalUnion ends) = (x ∈ target) at hx
    rw [← hx]
    exact Or.inl hmem
  · apply interval_subset_of_ae hsep.2.2 hc
    filter_upwards [hae] with x hx hmem
    change (x ∈ intervalUnion ends) = (x ∈ target) at hx
    rw [← hx]
    exact Or.inr hmem

private theorem interval_subset_of_ae_eq {left right : ℝ} (horder : left < right)
    {target : Set ℝ} (hc : IsClosed target) (hae : Icc left right =ᵐ[volume] target) :
    Icc left right ⊆ target := by
  apply interval_subset_of_ae horder hc
  filter_upwards [hae] with x hx
  change (x ∈ Icc left right) = (x ∈ target) at hx
  exact hx.mp

theorem separated_unique {first second : Ends} (hf : Separated first) (hs : Separated second)
    (hae : intervalUnion first =ᵐ[volume] intervalUnion second) : first = second := by
  have hc : ∀ ends : Ends, IsClosed (intervalUnion ends) := fun _ => isClosed_Icc.union isClosed_Icc
  have heq := Subset.antisymm (closed_subset_of_split_ae hf (hc _) hae)
    (closed_subset_of_split_ae hs (hc _) hae.symm)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := split_subset hf hs heq
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := split_subset hs hf heq.symm
  exact Prod.ext (le_antisymm h₁' h₁) (Prod.ext (le_antisymm h₂ h₂')
    (Prod.ext (le_antisymm h₃' h₃) (le_antisymm h₄ h₄')))

private theorem split_not_ae_interval {ends : Ends} (hs : Separated ends)
    {left right : ℝ} (horder : left < right) : ¬ intervalUnion ends =ᵐ[volume] Icc left right := by
  intro hae
  have hsub := closed_subset_of_split_ae hs isClosed_Icc hae
  have hrev := interval_subset_of_ae_eq horder (isClosed_Icc.union isClosed_Icc) hae.symm
  rcases interval_subset_one_of_gap horder.le hs.2.1 hrev with hl | hr
  · have hm := hl (hsub (Or.inr ⟨le_rfl, hs.2.2.le⟩))
    exact (not_le_of_gt hs.2.1) hm.2
  · have hm := hr (hsub (Or.inl ⟨hs.1.le, le_rfl⟩))
    exact (not_le_of_gt hs.2.1) hm.1

def endpointFiber (ends : Ends) : Set Ends :=
  {other | Ordered other ∧ length other = length ends ∧ intervalUnion other =ᵐ[volume] intervalUnion ends}

theorem endpointFiber_eq_singleton {ends : Ends} (hord : Ordered ends) (hsep : Separated ends) :
    endpointFiber ends = {ends} := by
  have hlen : 0 < length ends := by
    change 0 < (ends.2.1 - ends.1) + (ends.2.2.2 - ends.2.2.1)
    linarith [hsep.1, hsep.2.2]
  ext other
  constructor
  · rintro ⟨ho, hlen', hae⟩
    apply mem_singleton_iff.mpr
    rcases separated_or_sorted other ho (by rwa [hlen']) with hs | ⟨left, right, point, hl, hlr, hr, hp, rfl⟩
    · exact separated_unique hs hsep hae
    · exact (split_not_ae_interval hsep hlr
        (hae.symm.trans (sortWithDouble_spec hl hlr.le hr hp).2.2)).elim
  · rintro (rfl : other = ends)
    exact ⟨hord, rfl, Filter.EventuallyEq.rfl⟩

theorem endpointFiber_eq_sortWithDouble {left right point : ℝ}
    (hl : 0 ≤ left) (hlr : left < right) (hr : right ≤ 1) (hp : point ∈ Icc 0 1) :
    endpointFiber (sortWithDouble left right point) = sortWithDouble left right '' Icc 0 1 := by
  have href := sortWithDouble_spec hl hlr.le hr hp
  ext other
  constructor
  · rintro ⟨ho, hlen, hae⟩
    rcases separated_or_sorted other ho (by rw [hlen, href.2.1]; exact sub_pos.mpr hlr) with
      hs | ⟨otherLeft, otherRight, otherPoint, h₁, h₂, h₃, h₄, rfl⟩
    · exact (split_not_ae_interval hs hlr (hae.trans href.2.2)).elim
    · have hother := sortWithDouble_spec h₁ h₂.le h₃ h₄
      have hi := hother.2.2.symm.trans (hae.trans href.2.2)
      have hsub := (Icc_subset_Icc_iff h₂.le).1 (interval_subset_of_ae_eq h₂ isClosed_Icc hi)
      have hrev := (Icc_subset_Icc_iff hlr.le).1 (interval_subset_of_ae_eq hlr isClosed_Icc hi.symm)
      have hleft : otherLeft = left := le_antisymm hrev.1 hsub.1
      have hright : otherRight = right := le_antisymm hsub.2 hrev.2
      subst otherLeft otherRight
      exact ⟨otherPoint, h₄, rfl⟩
  · rintro ⟨otherPoint, hpoint, rfl⟩
    have hsorted := sortWithDouble_spec hl hlr.le hr hpoint
    exact ⟨hsorted.1, hsorted.2.1.trans href.2.1.symm, hsorted.2.2.trans href.2.2.symm⟩

theorem isPathConnected_endpointFiber {ends : Ends} (hord : Ordered ends)
    (hlen : 0 < length ends) : IsPathConnected (endpointFiber ends) := by
  rcases separated_or_sorted ends hord hlen with hsep | ⟨left, right, point, hl, hlr, hr, hp, rfl⟩
  · rw [endpointFiber_eq_singleton hord hsep]
    exact isPathConnected_singleton ends
  · rw [endpointFiber_eq_sortWithDouble hl hlr hr hp]
    exact isPathConnected_sortWithDouble left right

def physicalFiber (fraction : ℝ) (target : Piece) : Set {ends : Ends // Ordered ends} :=
  fixedLength fraction ∩ {ends | piece ends = target}

theorem isPathConnected_physicalFiber (anchor : {ends : Ends // Ordered ends})
    (hpos : 0 < length anchor.val) :
    IsPathConnected (physicalFiber (length anchor.val) (piece anchor)) := by
  let forget : {ends : Ends // Ordered ends} → Ends := Subtype.val
  have hind : Topology.IsInducing forget := Topology.IsInducing.subtypeVal
  have heq : forget '' physicalFiber (length anchor.val) (piece anchor) =
      endpointFiber anchor.val := by
    ext ends
    constructor
    · rintro ⟨⟨_, hord⟩, ⟨hlen, hpiece⟩, rfl⟩
      exact ⟨hord, hlen, (mk_eq_mk_iff _ _).mp hpiece⟩
    · rintro ⟨hord, hlen, hae⟩
      exact ⟨⟨ends, hord⟩, ⟨hlen, (mk_eq_mk_iff _ _).mpr hae⟩, rfl⟩
  have himage : IsPathConnected (forget '' physicalFiber (length anchor.val) (piece anchor)) :=
    heq.symm ▸ isPathConnected_endpointFiber anchor.property hpos
  exact hind.isPathConnected_iff.mpr himage

theorem joinedIn_physicalFiber {fraction : ℝ} (hpos : 0 < fraction)
    {first second : {ends : Ends // Ordered ends}}
    (hfirst : length first.val = fraction) (hsecond : length second.val = fraction)
    (heq : piece first = piece second) : JoinedIn (physicalFiber fraction (piece first)) first second := by
  have hpath := isPathConnected_physicalFiber first (by rwa [hfirst])
  rw [hfirst] at hpath
  exact hpath.joinedIn first ⟨hfirst, rfl⟩ second ⟨hsecond, heq.symm⟩

end BalancedFairDivision.Addendum.CakePhysicalFibers
