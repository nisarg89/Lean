import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import BalancedFairDivision.Addendum.CakeFeasibilityClosed
import BalancedFairDivision.Addendum.CakePhysicalFibers
import FairDivision.Topology.PrimeFactorRecursion
import FairDivision.Topology.SignedDistanceRecording
import FairDivision.Topology.AAK.CyclicPathZero
import FairDivision.Cake.IntervalTemplates.JoinPartition
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.ProjIcc

namespace BalancedFairDivision.Addendum.CakeIdenticalExistence

open scoped BigOperators
open Set MeasureTheory CakePhysicalPieces CakeFeasibilityClosed
open FairDivision.Topology.PrimeFactorRecursion
open FairDivision.Topology.AAK.CyclicPathZero
open FairDivision.Topology.AAK.ZeroFreeBipyramid (total)
open FairDivision.Cake.IntervalTemplates.Transport (volumeReal_endpointSet)
open FairDivision.Cake.IntervalTemplates.JoinMap FairDivision.Cake.IntervalTemplates.JoinPartition

theorem pasteIndexedPartitions {Slot Child Leaf Value : Type*}
    [Fintype Slot] [Fintype Child] [Fintype Leaf] [AddCommMonoid Value]
    (index : Leaf ≃ Slot × Child) (part : Slot → Child → Value)
    (piece : Slot → Value) (parent : Value)
    (hpart : ∀ slot, ∑ child, part slot child = piece slot)
    (hparent : ∑ slot, piece slot = parent) :
    ∑ leaf, part (index leaf).1 (index leaf).2 = parent := by
  calc
    _ = ∑ pair : Slot × Child, part pair.1 pair.2 :=
      Equiv.sum_comp index (fun pair => part pair.1 pair.2)
    _ = ∑ slot, ∑ child, part slot child := Fintype.sum_prod_type _
    _ = ∑ slot, piece slot := Finset.sum_congr rfl (fun slot _ => hpart slot)
    _ = parent := hparent


abbrev Parent (n a : ℕ) := ↥(fixedLength ((a : ℝ) / n))

noncomputable def project {n a : ℕ} (parent : Parent n a) : Q n a :=
  ⟨piece parent.val, ⟨parent.val, parent.property, rfl⟩⟩

theorem project_quotient (n a : ℕ) : Topology.IsQuotientMap (@project n a) := by
  let : CompactSpace (Parent n a) := isCompact_iff_compactSpace.mp (isCompact_fixedLength _)
  have hcontinuous : Continuous (@project n a) :=
    (continuous_piece.comp continuous_subtype_val).subtype_mk _
  apply hcontinuous.isClosedMap.isQuotientMap hcontinuous
  rintro ⟨_, parent, hparent, rfl⟩
  exact ⟨⟨parent, hparent⟩, rfl⟩

theorem project_pathConnected_fiber {n a : ℕ} (hpos : 0 < (a : ℝ) / n) (target : Q n a) :
    IsPathConnected (@project n a ⁻¹' {target}) := by
  obtain ⟨anchor, hanchor⟩ := (project_quotient n a).surjective target
  have heq : Subtype.val '' (@project n a ⁻¹' {target}) =
      CakePhysicalFibers.physicalFiber ((a : ℝ) / n) (piece anchor.val) := by
    rw [← hanchor]
    ext ends
    constructor
    · rintro ⟨parent, hparent, rfl⟩
      exact ⟨parent.property, congrArg Subtype.val (mem_singleton_iff.mp hparent)⟩
    · rintro ⟨hlen, hpiece⟩
      exact ⟨⟨ends, hlen⟩, mem_singleton_iff.mpr (Subtype.ext hpiece), rfl⟩
  apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
  rw [heq]
  have hlen : endpointLength anchor.val.val = (a : ℝ) / n := anchor.property
  have hpositive : 0 < endpointLength anchor.val.val := by rwa [hlen]
  simpa only [hlen] using
    CakePhysicalFibers.isPathConnected_physicalFiber anchor.val hpositive

def Feasible {n : ℕ} (value : Q n 1 → ℝ) (a : ℕ) (parent : Q n a) (threshold : ℝ) : Prop :=
  ∃ children : Fin a → Q n 1, IsPartition parent children ∧
    ∀ child, value (children child) = threshold

private theorem feasible_singleton {n : ℕ} (value : Q n 1 → ℝ) (parent : Q n 1) :
    Feasible value 1 parent (value parent) := by
  refine ⟨fun _ => parent, ?_, fun _ => rfl⟩
  simp [IsPartition]

theorem pastePhysicalPartitions {n a p : ℕ} {Slot : Type*} [Fintype Slot]
    (index : Fin (a * p) ≃ Slot × Fin a) (value : Q n 1 → ℝ) (threshold : ℝ)
    (parent : Q n (a * p)) (child : Slot → Q n a)
    (hchild : ∀ slot, Feasible value a (child slot) threshold)
    (hparent : ∑ slot, indicator (child slot).val = indicator parent.val) :
    Feasible value (a * p) parent threshold := by
  classical
  choose leaf hleaf hvalue using hchild
  refine ⟨fun number => leaf (index number).1 (index number).2, ?_, ?_⟩
  · exact pasteIndexedPartitions index (fun slot number => indicator (leaf slot number).val)
      (fun slot => indicator (child slot).val) (indicator parent.val) hleaf hparent
  · exact fun number => hvalue _ _


private def emptyCake : CakeSet := ⟨∅, MeasurableSet.empty, empty_subset _⟩

private noncomputable def pieceLength (physical : Piece) : ℝ :=
  dist physical (SeparationQuotient.mk emptyCake)

private theorem pieceLength_mk (cake : CakeSet) :
    pieceLength (SeparationQuotient.mk cake) = volume.real cake.val := by
  unfold pieceLength
  rw [CakePhysicalPieces.dist_mk]
  change (volume (symmDiff cake.val (⊥ : Set ℝ))).toReal = (volume cake.val).toReal
  rw [symmDiff_bot]

private theorem pieceLength_piece (ends : FairDivision.Cake.IntervalTemplates.Transport.PhysicalEndpoints) :
    pieceLength (piece ends) = endpointLength ends.val :=
  (pieceLength_mk (cakeSet ends)).trans (volumeReal_endpointSet ends)

private theorem indicator_ae (cake : CakeSet) :
    ⇑(indicator (SeparationQuotient.mk cake)) =ᵐ[volume]
      cake.val.indicator (fun _ => (1 : ℝ)) := by
  have hfinite : volume cake.val ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono cake.property.2)
  exact indicatorConstLp_coeFn (p := 1) (hs := cake.property.1) (hμs := hfinite) (c := (1 : ℝ))

private theorem sum_physical_indicators {p : ℕ} [Fact p.Prime]
    (source : CyclicSource p) (ends : FairDivision.Cake.IntervalTemplates.Transport.PhysicalEndpoints) :
    (∑ label : ZMod p, indicator (physicalPiece source ends (Multiplicative.ofAdd label))) =
      indicator (piece ends) := by
  classical
  let cakes := fun label : ZMod p => physicalCakeSet source ends (Multiplicative.ofAdd label)
  have partition := physicalCakeSet_partition source ends
  have cover : (⋃ label, (cakes label).val) = endpointSet ends.val := by
    rw [← partition.1]
    rfl
  have disjoint : ∀ᵐ point ∂(volume : Measure ℝ), ∀ first second : ZMod p,
      first ≠ second → point ∉ (cakes first).val ∩ (cakes second).val := by
    refine Filter.eventually_all.mpr fun first => Filter.eventually_all.mpr fun second => ?_
    by_cases heq : first = second
    · exact Filter.Eventually.of_forall (fun _ hne => (hne heq).elim)
    · exact (measure_eq_zero_iff_ae_notMem.mp
        (partition.2 (show Multiplicative.ofAdd first ≠ Multiplicative.ofAdd second from heq))).mono
        (fun _ hpoint _ => hpoint)
  change (∑ label : ZMod p, indicator (SeparationQuotient.mk (cakes label))) =
    indicator (SeparationQuotient.mk (cakeSet ends))
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun label => indicator (SeparationQuotient.mk (cakes label))),
    Filter.eventually_all.mpr (fun label => indicator_ae (cakes label)),
    indicator_ae (cakeSet ends), disjoint] with point hsum hpieces hparent hdisjoint
  rw [hsum, hparent]
  change (∑ label : ZMod p, indicator (SeparationQuotient.mk (cakes label)) point) = _
  change _ = (endpointSet ends.val).indicator (fun _ => (1 : ℝ)) point
  rw [← cover]
  by_cases hmem : point ∈ ⋃ label, (cakes label).val
  · obtain ⟨label, hlabel⟩ := mem_iUnion.mp hmem
    rw [indicator_of_mem hmem, Finset.sum_eq_single label]
    · rw [hpieces label, indicator_of_mem hlabel]
    · intro other _ hne
      rw [hpieces other, indicator_of_notMem (fun ho => hdisjoint other label hne ⟨ho, hlabel⟩)]
    · simp
  · rw [indicator_of_notMem hmem]
    exact Finset.sum_eq_zero fun label _ => (hpieces label).trans
      (indicator_of_notMem (fun hlabel => hmem (mem_iUnion.mpr ⟨label, hlabel⟩)) _)

section Prime

variable {n a p : ℕ} [Fact p.Prime]

private def slotArgs (z : Parent n (a * p) × CyclicSource p) :
    CyclicSource p × FairDivision.Cake.IntervalTemplates.Transport.PhysicalEndpoints := (z.2, z.1.val)

private noncomputable def pieceAtLabel (label : ZMod p)
    (point : CyclicSource p × FairDivision.Cake.IntervalTemplates.Transport.PhysicalEndpoints) : Piece :=
  physicalPiece point.1 point.2 (Multiplicative.ofAdd label)

private noncomputable def slotPiece (z : Parent n (a * p) × CyclicSource p) (label : ZMod p) :
    Piece := (pieceAtLabel label ∘ slotArgs) z

private theorem continuous_slotPiece (label : ZMod p) :
    Continuous (slotPiece (n := n) (a := a) (p := p) · label) := by
  have hargs : Continuous (slotArgs (n := n) (a := a) (p := p)) :=
    continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
  have hmap : Continuous (pieceAtLabel label) :=
    (continuous_apply (Multiplicative.ofAdd label)).comp
      (continuous_physicalPiece (G := Multiplicative (ZMod p)) (N := 3 * p - 2))
  change Continuous (pieceAtLabel label ∘ slotArgs)
  exact hmap.comp hargs

private theorem slotPiece_rotate (shift : ZMod p) (parent : Parent n (a * p))
    (source : CyclicSource p) (label : ZMod p) :
    slotPiece (parent, rotate shift source) label = slotPiece (parent, source) (-shift + label) :=
  physicalPiece_cyclic shift label source parent.val

private noncomputable def slotDistance (z : Parent n (a * p) × CyclicSource p) (label : ZMod p) :
    ℝ := Metric.infDist (slotPiece z label) (range piece)

private noncomputable def defects : C(Parent n (a * p) × CyclicSource p, Rows p 2) :=
  ⟨fun z row label => if row = 0 then pieceLength (slotPiece z label) - (a : ℝ) / n
    else slotDistance z label - (∑ other, slotDistance z other) / p, by
    apply continuous_pi
    intro row
    apply continuous_pi
    intro label
    have hdist (other : ZMod p) : Continuous (fun z : Parent n (a * p) × CyclicSource p =>
        slotDistance z other) := (Metric.continuous_infDist_pt _).comp (continuous_slotPiece other)
    by_cases hrow : row = 0
    · simp only [hrow, ite_true]
      exact (Continuous.dist (continuous_slotPiece label) continuous_const).sub continuous_const
    · simp only [hrow, ite_false]
      exact (hdist label).sub ((continuous_finsetSum _ (fun other _ => hdist other)).div_const (p : ℝ))⟩

private theorem sum_slotLength (z : Parent n (a * p) × CyclicSource p) :
    (∑ label, pieceLength (slotPiece z label)) = ((a * p : ℕ) : ℝ) / n := by
  calc
    _ = ∑ label : Multiplicative (ZMod p), volume.real (physicalCakeSet z.2 z.1.val label).val := by
      simp only [slotPiece, Function.comp_apply, pieceAtLabel, slotArgs, physicalPiece_eq_mk,
        pieceLength_mk]
      exact Equiv.sum_comp (show ZMod p ≃ Multiplicative (ZMod p) from Multiplicative.ofAdd)
        (fun label => volume.real (physicalCakeSet z.2 z.1.val label).val)
    _ = _ := (sum_physicalCakeSet_length z.2 z.1.val).trans z.1.property

private theorem defects_reduced (z : Parent n (a * p) × CyclicSource p) (row : Fin 2) :
    total (defects z row) = 0 := by
  have hprime : p.Prime := Fact.out
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  by_cases hrow : row = 0
  · simp only [total, defects, ContinuousMap.coe_mk, hrow, ite_true, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, sum_slotLength, Nat.cast_mul]
    ring
  · simp only [total, defects, ContinuousMap.coe_mk, hrow, ite_false, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    simp

private theorem defects_equivariant (shift : ZMod p) (parent : Parent n (a * p))
    (source : CyclicSource p) (row : Fin 2) (label : ZMod p) :
    defects (parent, rotate shift source) row label = defects (parent, source) row (-shift + label) := by
  have hd (other : ZMod p) : slotDistance (parent, rotate shift source) other =
      slotDistance (parent, source) (-shift + other) := by simp only [slotDistance, slotPiece_rotate]
  have hsum : (∑ other, slotDistance (parent, rotate shift source) other) =
      ∑ other, slotDistance (parent, source) other := by
    simp only [hd]
    exact Equiv.sum_comp (Equiv.addLeft (-shift)) _
  simp only [defects, ContinuousMap.coe_mk]
  rw [hsum, hd, slotPiece_rotate]

private theorem slot_mem_fixedLength (z : Parent n (a * p) × CyclicSource p)
    (hzero : defects z = 0) (label : ZMod p) : slotPiece z label ∈ piece '' fixedLength ((a : ℝ) / n) := by
  have hlen : pieceLength (slotPiece z label) = (a : ℝ) / n := by
    have heq := congrFun (congrFun hzero (0 : Fin 2)) label
    exact sub_eq_zero.mp (by simpa only [defects, ContinuousMap.coe_mk, ite_true, Pi.zero_apply] using heq)
  have hd (other : ZMod p) : slotDistance z other = (∑ pos, slotDistance z pos) / p := by
    have heq := congrFun (congrFun hzero (1 : Fin 2)) other
    have hrow : (1 : Fin 2) ≠ 0 := by decide
    exact sub_eq_zero.mp (by simpa only [defects, ContinuousMap.coe_mk, hrow, ite_false,
      Pi.zero_apply] using heq)
  obtain ⟨witness, hw⟩ := exists_cyclic_physicalPiece_mem_twoIntervalPieces z.2 z.1.val
  have hwd : slotDistance z (Multiplicative.toAdd witness) = 0 := Metric.infDist_zero_of_mem hw
  have hz : slotDistance z label = 0 := (hd label).trans ((hd (Multiplicative.toAdd witness)).symm.trans hwd)
  have hmem : slotPiece z label ∈ range piece :=
    (isCompact_twoIntervalPieces.isClosed.mem_iff_infDist_zero ⟨_, hw⟩).mpr hz
  obtain ⟨ends, hends⟩ := hmem
  refine ⟨ends, ?_, hends⟩
  exact (pieceLength_piece ends).symm.trans ((congrArg pieceLength hends).trans hlen)

private abbrev ScoreDomain (n a p : ℕ) [Fact p.Prime] (lower upper : ℝ) :=
  ↥(zeroDomain (thresholdAux (L := lower) (H := upper) (defects (n := n) (a := a) (p := p))))

private noncomputable def childAt {lower upper : ℝ} (point : ScoreDomain n a p lower upper)
    (label : ZMod p) : Q n a :=
  ⟨slotPiece (point.val.1.1, point.val.2) label,
    slot_mem_fixedLength (point.val.1.1, point.val.2) point.property label⟩

private theorem continuous_childAt {lower upper : ℝ} (label : ZMod p) :
    Continuous (fun point : ScoreDomain n a p lower upper => childAt point label) := by
  have hargs : Continuous (fun point : ScoreDomain n a p lower upper =>
      (point.val.1.1, point.val.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val
  exact ((continuous_slotPiece (n := n) (a := a) label).comp hargs).subtype_mk _

private noncomputable def scores {lower upper : ℝ} {value : Q n 1 → ℝ}
    (recorder : Recorder (Q n a) (Feasible value a) lower upper) :
    C(ScoreDomain n a p lower upper, ZMod p → ℝ) := by
  refine ⟨fun point label => recorder.score (childAt point label, point.val.1.2.val), ?_⟩
  apply continuous_pi
  intro label
  have hthreshold : Continuous (fun point : ScoreDomain n a p lower upper => point.val.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  exact recorder.continuousOn_score.comp_continuous
    ((continuous_childAt label).prodMk hthreshold) (fun point => ⟨mem_univ _, point.val.1.2.property⟩)

theorem prime_path_feasible {lower upper : ℝ} {value : Q n 1 → ℝ}
    (recorder : Recorder (Q n a) (Feasible value a) lower upper)
    (path : C(unitInterval, Parent n (a * p) × Icc lower upper))
    (hstart : (path 0).2.val = lower) (hend : (path 1).2.val = upper) :
    ∃ time, Feasible value (a * p) (project (path time).1) (path time).2.val := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsize : 3 * (p - 1) < 3 * p - 2 := by omega
  obtain ⟨time, source, hdefects, hscore⟩ := exists_joint_zero_along_path hsize
    (defects (n := n) (a := a) (p := p)) defects_reduced defects_equivariant (scores recorder)
    (by
      intro shift point label
      apply congrArg (fun child : Q n a => recorder.score (child, point.val.1.2.val))
      exact Subtype.ext (slotPiece_rotate shift point.val.1.1 point.val.2 label))
    (by
      intro point hpoint label
      change recorder.score (childAt point label, point.val.1.2.val) ≤ 0
      rw [hpoint]
      exact (recorder.lower_neg _).le)
    (by
      intro point hpoint label
      change 0 ≤ recorder.score (childAt point label, point.val.1.2.val)
      rw [hpoint]
      exact (recorder.upper_pos _).le)
    path hstart hend
  let point : ScoreDomain n a p lower upper := ⟨(path time, source), hdefects⟩
  let index : Fin (a * p) ≃ ZMod p × Fin a := finProdFinEquiv.symm.trans
    ((Equiv.prodComm (Fin a) (Fin p)).trans
      (Equiv.prodCongr (ZMod.finEquiv p).toEquiv (Equiv.refl (Fin a))))
  refine ⟨time, pastePhysicalPartitions index value (path time).2.val
    (project (path time).1) (childAt point) ?_ ?_⟩
  · intro label
    exact recorder.feasible_of_zero (childAt point label) (path time).2.val
      (path time).2.property (congrFun hscore label)
  · exact sum_physical_indicators source (path time).1.val

end Prime


private theorem locallyPathConnected_fixedLength (length : ℝ) :
    LocallyPathConnectedSpace (fixedLength length) := by
  let flat := {ends : Endpoints | Ordered ends ∧ endpointLength ends = length}
  have hconvex : Convex ℝ flat := by
    intro first hf second hs left right hl hr hsum
    rcases hf with ⟨⟨hf₀, hf₁, hf₂, hf₃, hf₄⟩, hflen⟩
    rcases hs with ⟨⟨hs₀, hs₁, hs₂, hs₃, hs₄⟩, hslen⟩
    change Ordered (left • first + right • second) ∧
      endpointLength (left • first + right • second) = length
    constructor
    · simp only [Ordered, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg hl hf₀) (mul_nonneg hr hs₀), ?_, ?_, ?_, ?_⟩
      · exact add_le_add (mul_le_mul_of_nonneg_left hf₁ hl) (mul_le_mul_of_nonneg_left hs₁ hr)
      · exact add_le_add (mul_le_mul_of_nonneg_left hf₂ hl) (mul_le_mul_of_nonneg_left hs₂ hr)
      · exact add_le_add (mul_le_mul_of_nonneg_left hf₃ hl) (mul_le_mul_of_nonneg_left hs₃ hr)
      · calc
          _ ≤ left * 1 + right * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hf₄ hl) (mul_le_mul_of_nonneg_left hs₄ hr)
          _ = 1 := by simpa only [mul_one] using hsum
    · calc
        _ = left * endpointLength first + right * endpointLength second := by
          simp only [endpointLength, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        _ = length := by rw [hflen, hslen, ← add_mul, hsum, one_mul]
  let : LocallyPathConnectedSpace flat := hconvex.locallyPathConnectedSpace
  let home : flat ≃ₜ fixedLength length :=
    { toFun := fun ends => ⟨⟨ends.val, ends.property.1⟩, ends.property.2⟩
      invFun := fun ends => ⟨ends.val.val, ends.val.property, ends.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact home.locallyPathConnectedSpace

private noncomputable def initialParent {n a : ℕ} (hzero : 0 ≤ (a : ℝ) / n) (hone : (a : ℝ) / n ≤ 1) :
    Parent n a :=
  ⟨⟨(0, (a : ℝ) / n, 1, 1), le_rfl, hzero, hone, le_rfl, le_rfl⟩, by
    change endpointLength (0, (a : ℝ) / n, 1, 1) = (a : ℝ) / n
    simp [endpointLength]⟩

theorem exists_prime_recorder {n a p : ℕ} {lower upper : ℝ} (ha : 0 < a) (hp : p.Prime)
    (hsize : a * p ≤ n) (ordered : lower ≤ upper) (value : Q n 1 → ℝ) (hvalue : Continuous value)
    (hlower : ∀ child, lower < value child) (hupper : ∀ child, value child < upper)
    (recorder : Recorder (Q n a) (Feasible value a) lower upper) :
    Nonempty (Recorder (Q n (a * p)) (Feasible value (a * p)) lower upper) := by
  let : Fact p.Prime := ⟨hp⟩
  have hprod : 0 < a * p := Nat.mul_pos ha hp.pos
  have hn : (0 : ℝ) < n := by exact_mod_cast (hprod.trans_le hsize)
  have fractionPos : 0 < ((a * p : ℕ) : ℝ) / n := div_pos (by exact_mod_cast hprod) hn
  have fractionLe : ((a * p : ℕ) : ℝ) / n ≤ 1 := by
    apply (div_le_iff₀ hn).mpr
    rw [one_mul]
    exact_mod_cast hsize
  let : Nonempty (Parent n (a * p)) := ⟨initialParent fractionPos.le fractionLe⟩
  let : LocallyPathConnectedSpace (Parent n (a * p)) := locallyPathConnected_fixedLength _
  let : LocallyPathConnectedSpace (Icc lower upper) := (convex_Icc lower upper).locallyPathConnectedSpace
  let lo : Icc lower upper := ⟨lower, le_rfl, ordered⟩
  let hi : Icc lower upper := ⟨upper, ordered, le_rfl⟩
  have hjoined : Joined lo hi :=
    ((convex_Icc lower upper).isPathConnected ⟨lower, lo.property⟩).joinedIn _ lo.property _ hi.property
      |>.joined_subtype
  let F := feasible (a := a * p) (lower := lower) (upper := upper) value
  have hneg (parent : Q n (a * p)) : (parent, lo) ∉ F := by
    rintro ⟨children, _, hchildren⟩
    exact (ne_of_gt (hlower (children ⟨0, hprod⟩))) (hchildren ⟨0, hprod⟩)
  have hpos (parent : Q n (a * p)) : (parent, hi) ∉ F := by
    rintro ⟨children, _, hchildren⟩
    exact (ne_of_lt (hupper (children ⟨0, hprod⟩))) (hchildren ⟨0, hprod⟩)
  have hbarrier (start finish : Parent n (a * p)) (path : Path (start, lo) (finish, hi)) :
      ∃ time, (project (path time).1, (path time).2) ∈ F :=
    prime_path_feasible recorder path.toContinuousMap
      (congrArg (fun point => point.2.val) path.source)
      (congrArg (fun point => point.2.val) path.target)
  obtain ⟨record, hrecord, _, hzero, hlo, hhi⟩ :=
    FairDivision.Topology.SignedDistanceRecording.exists_signed_distance_recording
      (project_quotient n (a * p)) (project_pathConnected_fiber fractionPos)
      hjoined (isClosed_feasibleCake hvalue) hneg hpos hbarrier
  let lift := fun point : Q n (a * p) × ℝ => (point.1, projIcc lower upper ordered point.2)
  have hLift : Continuous lift :=
    continuous_fst.prodMk ((continuous_projIcc (h := ordered)).comp continuous_snd)
  refine ⟨⟨record ∘ lift, (hrecord.comp hLift).continuousOn, ?_, ?_, ?_⟩⟩
  · intro parent
    change record (parent, projIcc lower upper ordered lower) < 0
    rw [projIcc_of_mem ordered (show lower ∈ Icc lower upper from lo.property)]
    exact hlo parent
  · intro parent
    change 0 < record (parent, projIcc lower upper ordered upper)
    rw [projIcc_of_mem ordered (show upper ∈ Icc lower upper from hi.property)]
    exact hhi parent
  · intro parent threshold hmem hz
    apply (hzero (parent, ⟨threshold, hmem⟩)).mp
    simpa only [Function.comp_apply, lift, projIcc_of_mem ordered hmem] using hz

noncomputable def primeExtension {n total : ℕ} {lower upper : ℝ} (htotal : 0 < total)
    (hsize : total ≤ n) (ordered : lower ≤ upper) (value : Q n 1 → ℝ) (hvalue : Continuous value)
    (hlower : ∀ child, lower < value child) (hupper : ∀ child, value child < upper) :
    PrimeExtension (Q n) (Feasible value) lower upper total := by
  intro a p ha hp hdiv recorder
  exact Classical.choice (exists_prime_recorder ha hp ((Nat.le_of_dvd htotal hdiv).trans hsize)
    ordered value hvalue hlower hupper recorder)

theorem exists_common_partition {n a : ℕ} (ha : 0 < a) (hsize : a ≤ n)
    (value : Q n 1 → ℝ) (hvalue : Continuous value) (parent : Q n a) :
    ∃ threshold, Feasible value a parent threshold := by
  let : CompactSpace (Q n 1) := isCompact_iff_compactSpace.mp (isCompact_fixedLengthPieces _)
  obtain ⟨low, hlow⟩ := (isCompact_range hvalue).bddBelow
  obtain ⟨high, hhigh⟩ := (isCompact_range hvalue).bddAbove
  let lower := min low high - 1
  let upper := max low high + 1
  have ordered : lower ≤ upper := by
    dsimp only [lower, upper]
    linarith [(min_le_left low high).trans (le_max_left low high)]
  have hlower (child : Q n 1) : lower < value child := by
    dsimp only [lower]
    have h := (min_le_left low high).trans (hlow (mem_range_self child))
    linarith
  have hupper (child : Q n 1) : value child < upper := by
    dsimp only [upper]
    have h := (hhigh (mem_range_self child)).trans (le_max_right low high)
    linarith
  let recorder := buildRecorder (baseRecorder value hvalue hlower hupper (feasible_singleton value))
    (primeExtension ha hsize ordered value hvalue hlower hupper) a ha (dvd_refl a)
  obtain ⟨threshold, _, hfeasible⟩ := recorder.exists_feasible parent ordered
  exact ⟨threshold, hfeasible⟩

private def unitEndpoints : {ends : Endpoints // Ordered ends} := ⟨(0, 1, 1, 1), by norm_num [Ordered]⟩

def unitCakeSet : CakeSet := ⟨Icc 0 1, measurableSet_Icc, Subset.rfl⟩

noncomputable def wholeCake {n : ℕ} (hn : 0 < n) : Q n n :=
  project ⟨unitEndpoints, by
    change endpointLength (0, 1, 1, 1) = (n : ℝ) / n
    rw [div_self (by exact_mod_cast hn.ne')]
    norm_num [endpointLength]⟩

theorem wholeCake_eq {n : ℕ} (hn : 0 < n) :
    (wholeCake hn).val = SeparationQuotient.mk unitCakeSet := by
  change piece unitEndpoints = SeparationQuotient.mk unitCakeSet
  apply (mk_eq_mk_iff _ _).mpr
  have hsets : endpointSet unitEndpoints.val = Icc (0 : ℝ) 1 := by
    change Icc (0 : ℝ) 1 ∪ Icc 1 1 = Icc 0 1
    exact union_eq_left.mpr (Icc_subset_Icc (by norm_num) le_rfl)
  exact Filter.Eventually.of_forall (fun point => congrArg (fun cake : Set ℝ => point ∈ cake) hsets)

theorem cake_identical {n : ℕ} (hn : 0 < n) (value : Q n 1 → ℝ) (hvalue : Continuous value) :
    ∃ threshold : ℝ, ∃ children : Fin n → Q n 1,
      IsPartition (wholeCake hn) children ∧ ∀ child, value (children child) = threshold :=
  exists_common_partition hn le_rfl value hvalue (wholeCake hn)

theorem cake_identical_of_endpoint_continuous {n : ℕ} (hn : 0 < n) (value : Q n 1 → ℝ)
    (hvalue : Continuous (fun parent : Parent n 1 => value (project parent))) :
    ∃ threshold : ℝ, ∃ children : Fin n → Q n 1,
      IsPartition (wholeCake hn) children ∧ ∀ child, value (children child) = threshold :=
  cake_identical hn value ((project_quotient n 1).continuous_iff.mpr hvalue)


end BalancedFairDivision.Addendum.CakeIdenticalExistence
