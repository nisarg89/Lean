import FairDivision.Topology.Chessboard.Shelling
import FairDivision.Topology.NerveConnectivity.OperationalFiniteCover
import FairDivision.Topology.NerveConnectivity.FiniteCellAttachment
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma

namespace FairDivision.Topology.Chessboard.ShellingTopology

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open scoped unitInterval _root_.Topology

variable {V : Type*}

private def generated (facets : Set (Finset V)) : PreAbstractSimplicialComplex V where
  faces := {face | face.Nonempty ∧ ∃ facet ∈ facets, face ⊆ facet}
  isRelLowerSet_faces := by
    rintro larger ⟨hne, facet, hfacet, hlarger⟩
    exact ⟨hne, fun _ hsub hsmall => ⟨hsmall, facet, hfacet, hsub.trans hlarger⟩⟩

private theorem generated_singleton (facet : Finset V) :
    generated {facet} = fullFaceComplex facet := by
  ext face
  change (_ ∧ (∃ other ∈ ({facet} : Set (Finset V)), face ⊆ other)) ↔
    face.Nonempty ∧ face ⊆ facet
  simp

set_option linter.deprecated false in
private theorem nullConnected_generated_of_common_vertex [Fintype V]
    (degree : ℕ) {facets : Set (Finset V)} (hne : facets.Nonempty) {apex : V}
    (hcommon : ∀ facet ∈ facets, apex ∈ facet) :
    NullConnectedSet degree (simplicialRealization (generated facets)) := by
  classical
  let space := simplicialRealization (generated facets)
  let vertex := stdSimplex.vertex (S := ℝ) apex
  have hv : vertex ∈ space := by
    obtain ⟨facet, hf⟩ := hne
    change finiteSimplexSupport vertex ∈ generated facets
    rw [finiteSimplexSupport_vertex]
    exact ⟨Finset.singleton_nonempty _, facet, hf, Finset.singleton_subset_iff.mpr (hcommon _ hf)⟩
  let point : space := ⟨vertex, hv⟩
  let segment (input : I × space) : space := by
    let value := finiteSimplexSegment input.2.val vertex input.1
    refine ⟨value, ?_⟩
    have hx : finiteSimplexSupport input.2.val ∈ generated facets := input.2.property
    obtain ⟨_, facet, hf, hface⟩ := hx
    refine ⟨finiteSimplexSupport_nonempty value, facet, hf, ?_⟩
    apply (finiteSimplexSegment_support_subset input.2.val vertex input.1).trans
    rw [finiteSimplexSupport_vertex]
    exact Finset.union_subset hface (Finset.singleton_subset_iff.mpr (hcommon _ hf))
  have hc : (ContinuousMap.id space).Homotopic (ContinuousMap.const _ point) := by
    refine ⟨{ toFun := segment, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
    · apply Continuous.subtype_mk
      exact finiteSimplexSegment_continuous.comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))
    · intro input
      exact Subtype.ext (finiteSimplexSegment_zero input.val vertex)
    · intro input
      exact Subtype.ext (finiteSimplexSegment_one input.val vertex)
  refine ⟨⟨point⟩, fun _ _ map => ⟨point, ?_⟩⟩
  simpa using hc.comp (ContinuousMap.Homotopic.refl map)

private theorem nullConnected_fullFace [Fintype V] (degree : ℕ) {facet : Finset V}
    (hne : facet.Nonempty) : NullConnectedSet degree (simplicialRealization (fullFaceComplex facet)) := by
  obtain ⟨apex, hapex⟩ := hne
  rw [← generated_singleton]
  exact nullConnected_generated_of_common_vertex degree ⟨facet, rfl⟩
    (apex := apex) (by simpa using hapex)

private theorem nullConnected_sup [Fintype V] (degree : ℕ)
    {left right : PreAbstractSimplicialComplex V}
    (hleft : NullConnectedSet degree (simplicialRealization left))
    (hright : NullConnectedSet degree (simplicialRealization right))
    (hne : (simplicialRealization (left ⊓ right)).Nonempty)
    (hoverlap : 1 ≤ degree → NullConnectedSet (degree - 1) (simplicialRealization (left ⊓ right))) :
    NullConnectedSet degree (simplicialRealization (left ⊔ right)) := by
  by_cases hpositive : 1 ≤ degree
  · exact operationalBinaryGluing_of_openCover degree hpositive left right hleft hright (hoverlap hpositive)
  · have hzero : degree = 0 := by omega
    subst degree
    rw [simplicialRealization_sup, nullConnectedSet_zero_iff_isPathConnected]
    exact ((nullConnectedSet_zero_iff_isPathConnected _).mp hleft).union
      ((nullConnectedSet_zero_iff_isPathConnected _).mp hright)
      (by rwa [← simplicialRealization_inf])

private theorem mem_generated_image {ι : Type*} (facet : ι → Finset V) (indices : Set ι)
    (face : Finset V) :
    face ∈ generated (facet '' indices) ↔ face.Nonempty ∧ ∃ index ∈ indices, face ⊆ facet index := by
  change (face.Nonempty ∧ ∃ other ∈ facet '' indices, face ⊆ other) ↔ _
  constructor
  · rintro ⟨hne, _, ⟨index, hindex, rfl⟩, hsub⟩
    exact ⟨hne, index, hindex, hsub⟩
  · rintro ⟨hne, index, hindex, hsub⟩
    exact ⟨hne, _, ⟨index, hindex, rfl⟩, hsub⟩

def ridgeUnion [DecidableEq V] (facet deleted : Finset V) : PreAbstractSimplicialComplex V :=
  generated ((fun pivot => facet.erase pivot) '' (deleted : Set V))

private theorem mem_ridgeUnion [DecidableEq V] {facet deleted face : Finset V} :
    face ∈ ridgeUnion facet deleted ↔ face.Nonempty ∧ ∃ pivot ∈ deleted, face ⊆ facet.erase pivot :=
  mem_generated_image _ _ _

private theorem ridgeUnion_realization_nonempty [Fintype V] [DecidableEq V]
    {facet deleted : Finset V} (hsubset : deleted ⊆ facet) (hdeleted : deleted.Nonempty)
    (hcard : 2 ≤ facet.card) : (simplicialRealization (ridgeUnion facet deleted)).Nonempty := by
  obtain ⟨pivot, hpivot⟩ := hdeleted
  have herase : (facet.erase pivot).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (hsubset hpivot)]
    omega
  obtain ⟨point⟩ := (nullConnected_fullFace 0 herase).1
  exact ⟨point.val, mem_ridgeUnion.mpr ⟨point.property.1, pivot, hpivot, point.property.2⟩⟩

theorem ridgeUnion_nullConnected [Fintype V] [DecidableEq V] (degree : ℕ)
    {facet deleted : Finset V} (hsubset : deleted ⊆ facet) (hdeleted : deleted.Nonempty)
    (hcard : degree + 3 ≤ facet.card) :
    NullConnectedSet degree (simplicialRealization (ridgeUnion facet deleted)) := by
  induction degree using Nat.strong_induction_on generalizing facet deleted with
  | h degree ih =>
    obtain ⟨pivot, hpivot⟩ := hdeleted
    let rest := deleted.erase pivot
    have hpf := hsubset hpivot
    have hsize := Finset.card_erase_of_mem hpf
    have hfacet : NullConnectedSet degree (simplicialRealization (fullFaceComplex (facet.erase pivot))) :=
      nullConnected_fullFace degree (Finset.card_pos.mp (by omega))
    have hsplit : ridgeUnion facet deleted = ridgeUnion facet rest ⊔ fullFaceComplex (facet.erase pivot) := by
      ext face
      change face ∈ ridgeUnion facet deleted ↔
        face ∈ ridgeUnion facet rest ∨ (face.Nonempty ∧ face ⊆ facet.erase pivot)
      constructor
      · intro hface
        obtain ⟨hne, vertex, hvertex, hsub⟩ := mem_ridgeUnion.mp hface
        by_cases heq : vertex = pivot
        · exact Or.inr ⟨hne, heq ▸ hsub⟩
        · exact Or.inl (mem_ridgeUnion.mpr ⟨hne, vertex, Finset.mem_erase.mpr ⟨heq, hvertex⟩, hsub⟩)
      · rintro (hface | ⟨hne, hsub⟩)
        · obtain ⟨hne, vertex, hvertex, hsub⟩ := mem_ridgeUnion.mp hface
          exact mem_ridgeUnion.mpr ⟨hne, vertex, Finset.mem_of_mem_erase hvertex, hsub⟩
        · exact mem_ridgeUnion.mpr ⟨hne, pivot, hpivot, hsub⟩
    by_cases hrest : rest.Nonempty
    · have hsmall : rest ⊆ facet.erase pivot := fun _ hv =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hsubset (Finset.mem_of_mem_erase hv)⟩
      have hcommon : NullConnectedSet degree (simplicialRealization (ridgeUnion facet rest)) := by
        apply nullConnected_generated_of_common_vertex degree (apex := pivot)
        · obtain ⟨vertex, hv⟩ := hrest
          exact ⟨_, vertex, hv, rfl⟩
        · rintro _ ⟨vertex, hv, rfl⟩
          exact Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hv).1, hpf⟩
      have hinf : ridgeUnion facet rest ⊓ fullFaceComplex (facet.erase pivot) =
          ridgeUnion (facet.erase pivot) rest := by
        ext face
        change (face ∈ ridgeUnion facet rest ∧ (face.Nonempty ∧ face ⊆ facet.erase pivot)) ↔
          face ∈ ridgeUnion (facet.erase pivot) rest
        rw [mem_ridgeUnion, mem_ridgeUnion]
        constructor
        · rintro ⟨⟨hne, vertex, hv, hsub⟩, _, hbase⟩
          exact ⟨hne, vertex, hv, fun item hi => Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (hsub hi)).1, hbase hi⟩⟩
        · rintro ⟨hne, vertex, hv, hsub⟩
          refine ⟨⟨hne, vertex, hv, ?_⟩, hne, fun _ hi => Finset.mem_of_mem_erase (hsub hi)⟩
          intro item hi
          obtain ⟨hneVertex, hbase⟩ := Finset.mem_erase.mp (hsub hi)
          exact Finset.mem_erase.mpr ⟨hneVertex, Finset.mem_of_mem_erase hbase⟩
      rw [hsplit]
      refine nullConnected_sup degree hcommon hfacet ?_ ?_
      · rw [hinf]
        exact ridgeUnion_realization_nonempty hsmall hrest (by omega)
      · intro hpositive
        rw [hinf]
        exact ih (degree - 1) (by omega) hsmall hrest (by omega)
    · have heq : ridgeUnion facet deleted = fullFaceComplex (facet.erase pivot) := by
        ext face
        change face ∈ ridgeUnion facet deleted ↔ face.Nonempty ∧ face ⊆ facet.erase pivot
        rw [mem_ridgeUnion]
        constructor
        · rintro ⟨hne, vertex, hv, hsub⟩
          have heq : vertex = pivot := by
            by_contra hne
            exact hrest ⟨vertex, Finset.mem_erase.mpr ⟨hne, hv⟩⟩
          exact ⟨hne, heq ▸ hsub⟩
        · exact fun ⟨hne, hsub⟩ => ⟨hne, pivot, hpivot, hsub⟩
      rwa [heq]

def facetComplex {ι : Type*} (facet : ι → Finset V) : PreAbstractSimplicialComplex V :=
  generated (Set.range facet)

theorem facetComplex_nullConnected_of_shelling [Fintype V] [DecidableEq V]
    {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α]
    (facet : ι → Finset V) (key : ι → α) (hinj : Function.Injective key)
    (rank : ℕ) (hrank : 2 ≤ rank) (hsize : ∀ index, (facet index).card = rank)
    (hcriterion : ∀ left right, key left < key right →
      ∃ previous pivot, key previous < key right ∧ pivot ∈ facet right ∧
        facet left ∩ facet right ⊆ (facet right).erase pivot ∧
        (facet right).erase pivot ⊆ facet previous) :
    NullConnectedSet (rank - 2) (simplicialRealization (facetComplex facet)) := by
  classical
  let pieces (indices : Finset ι) := generated (facet '' (indices : Set ι))
  have hmem (indices : Finset ι) (face : Finset V) :
      face ∈ pieces indices ↔ face.Nonempty ∧ ∃ index ∈ indices, face ⊆ facet index :=
    mem_generated_image facet _ face
  have hprefix : ∀ indices : Finset ι, indices.Nonempty →
      (∀ right ∈ indices, ∀ left, key left < key right → left ∈ indices) →
      NullConnectedSet (rank - 2) (simplicialRealization (pieces indices)) := by
    apply Finset.eraseInduction
    intro indices ih hne hclosed
    obtain ⟨right, hright, hmax⟩ := Finset.exists_max_image indices key hne
    let earlierIndices := indices.erase right
    have hlast : NullConnectedSet (rank - 2) (simplicialRealization (fullFaceComplex (facet right))) :=
      nullConnected_fullFace _ (Finset.card_pos.mp (by rw [hsize]; omega))
    by_cases hnonempty : earlierIndices.Nonempty
    · have hbefore (left : ι) (hlt : key left < key right) : left ∈ earlierIndices :=
        Finset.mem_erase.mpr ⟨fun heq => (lt_irrefl _ (heq ▸ hlt)), hclosed right hright left hlt⟩
      have hlt (left : ι) (hleft : left ∈ earlierIndices) : key left < key right :=
        lt_of_le_of_ne (hmax _ (Finset.mem_of_mem_erase hleft))
          (fun heq => (Finset.mem_erase.mp hleft).1 (hinj heq))
      have hclosed' : ∀ older ∈ earlierIndices, ∀ left, key left < key older → left ∈ earlierIndices :=
        fun older holder left hless => hbefore left (hless.trans (hlt older holder))
      have hsplit : pieces indices = pieces earlierIndices ⊔ fullFaceComplex (facet right) := by
        ext face
        change face ∈ pieces indices ↔ face ∈ pieces earlierIndices ∨ (face.Nonempty ∧ face ⊆ facet right)
        rw [hmem, hmem]
        constructor
        · rintro ⟨hnf, index, hi, hsub⟩
          by_cases heq : index = right
          · exact Or.inr ⟨hnf, heq ▸ hsub⟩
          · exact Or.inl ⟨hnf, index, Finset.mem_erase.mpr ⟨heq, hi⟩, hsub⟩
        · rintro (⟨hnf, index, hi, hsub⟩ | ⟨hnf, hsub⟩)
          · exact ⟨hnf, index, Finset.mem_of_mem_erase hi, hsub⟩
          · exact ⟨hnf, right, hright, hsub⟩
      let deleted := (facet right).filter (fun pivot =>
        ∃ previous ∈ earlierIndices, (facet right).erase pivot ⊆ facet previous)
      have hdeleted : deleted.Nonempty := by
        obtain ⟨left, hleft⟩ := hnonempty
        obtain ⟨previous, pivot, hp, hpivot, _, hsub⟩ := hcriterion left right (hlt left hleft)
        exact ⟨pivot, Finset.mem_filter.mpr ⟨hpivot, previous, hbefore previous hp, hsub⟩⟩
      have hsubDeleted : deleted ⊆ facet right := Finset.filter_subset _ _
      have hinf : pieces earlierIndices ⊓ fullFaceComplex (facet right) = ridgeUnion (facet right) deleted := by
        ext face
        change (face ∈ pieces earlierIndices ∧ (face.Nonempty ∧ face ⊆ facet right)) ↔
          face ∈ ridgeUnion (facet right) deleted
        rw [hmem, mem_ridgeUnion]
        constructor
        · rintro ⟨⟨hnf, left, hleft, hsub⟩, _, hsubRight⟩
          obtain ⟨previous, pivot, hp, hpivot, hcap, hprev⟩ := hcriterion left right (hlt left hleft)
          exact ⟨hnf, pivot, Finset.mem_filter.mpr ⟨hpivot, previous, hbefore previous hp, hprev⟩,
            fun item hi => hcap (Finset.mem_inter.mpr ⟨hsub hi, hsubRight hi⟩)⟩
        · rintro ⟨hnf, pivot, hpivot, hsub⟩
          obtain ⟨_, previous, hprevious, hprev⟩ := Finset.mem_filter.mp hpivot
          exact ⟨⟨hnf, previous, hprevious, hsub.trans hprev⟩,
            hnf, hsub.trans (Finset.erase_subset _ _)⟩
      rw [hsplit]
      refine nullConnected_sup _ (ih right hright hnonempty hclosed') hlast ?_ ?_
      · rw [hinf]
        exact ridgeUnion_realization_nonempty hsubDeleted hdeleted (by rw [hsize]; omega)
      · intro hpositive
        rw [hinf]
        exact ridgeUnion_nullConnected _ hsubDeleted hdeleted (by rw [hsize]; omega)
    · have heq : pieces indices = fullFaceComplex (facet right) := by
        ext face
        change face ∈ pieces indices ↔ face.Nonempty ∧ face ⊆ facet right
        rw [hmem]
        constructor
        · rintro ⟨hnf, index, hi, hsub⟩
          have heq : index = right := by
            by_contra hneq
            exact hnonempty ⟨index, Finset.mem_erase.mpr ⟨hneq, hi⟩⟩
          exact ⟨hnf, heq ▸ hsub⟩
        · exact fun ⟨hnf, hsub⟩ => ⟨hnf, right, hright, hsub⟩
      rwa [heq]
  have heq : pieces Finset.univ = facetComplex facet := by
    simp [pieces, facetComplex, Set.image_univ]
  rw [← heq]
  exact hprefix _ Finset.univ_nonempty (fun _ _ _ _ => Finset.mem_univ _)

open FairDivision.Topology.Chessboard.RookPacking FairDivision.Topology.Chessboard.ShellingOrder FairDivision.Topology.Chessboard.Shelling
open scoped BigOperators

private def rookFacet {Row Col : Type*} [Fintype Row]
    (placement : Placement Row Col) : Finset (Σ _ : Row, Col) :=
  Finset.univ.sigma placement

private theorem mem_rookFacet {Row Col : Type*} [Fintype Row]
    {placement : Placement Row Col} {rook : Σ _ : Row, Col} :
    rook ∈ rookFacet placement ↔ rook.2 ∈ placement rook.1 := by
  simp [rookFacet, Finset.mem_sigma]

def fixedCapacityComplex {Row Col : Type*} [Fintype Row] (capacity : Row → ℕ) :
    PreAbstractSimplicialComplex (Σ _ : Row, Col) :=
  facetComplex (fun placement : {p : Placement Row Col // IsSaturated capacity p} =>
    rookFacet placement.val)

theorem fixed_capacity_nullConnected {Row Col : Type*}
    [Fintype Row] [Fintype Col] [LinearOrder Row] [LinearOrder Col]
    (capacity : Row → ℕ) (rows : List Row) (hnodup : rows.Nodup) (hrows : ∀ row, row ∈ rows)
    (hwidth : (∑ row, capacity row) + Fintype.card Row - 1 ≤ Fintype.card Col)
    (hrank : 2 ≤ ∑ row, capacity row) :
    NullConnectedSet ((∑ row, capacity row) - 2)
      (simplicialRealization (fixedCapacityComplex (Col := Col) capacity)) := by
  classical
  have hrowCount : 1 ≤ Fintype.card Row := by
    by_contra! hzero
    let : IsEmpty Row := Fintype.card_eq_zero_iff.mp (by omega)
    have hsum : (∑ row, capacity row) = 0 := by simp
    omega
  have hwidth' : (∑ row, capacity row) ≤ Fintype.card Col := by omega
  have hempty : IsFace capacity (fun _ => (∅ : Finset Col)) := ⟨by simp, by simp [Pairwise]⟩
  obtain ⟨initial, hinitial, _⟩ := exists_saturated_extension capacity hwidth' _ hempty
  let facets := {p : Placement Row Col // IsSaturated capacity p}
  let : Fintype facets := Fintype.ofFinite facets
  let : Nonempty facets := ⟨⟨initial, hinitial⟩⟩
  let key (placement : facets) := shellingTrace rows Finset.univ placement.val
  have hinj : Function.Injective key := by
    intro left right heq
    apply Subtype.ext
    funext row
    ext column
    exact shellingTrace_agreement rows Finset.univ left.val right.val
      (fun hne => left.property.2 hne) (fun hne => right.property.2 hne) heq
      row (hrows row) column (Finset.mem_univ column)
  refine facetComplex_nullConnected_of_shelling (fun placement : facets => rookFacet placement.val)
    key hinj _ hrank ?_ ?_
  · intro placement
    change (Finset.univ.sigma placement.val).card = _
    rw [Finset.card_sigma]
    simp only [placement.property.1]
  · intro left right hlt
    obtain ⟨previous, row, pivot, hprevious, hbefore, hpivot, hinter⟩ :=
      fixed_capacity_one_rook_criterion hnodup hrows hwidth left.property right.property hlt
    refine ⟨⟨previous, hprevious⟩, ⟨row, pivot⟩, hbefore, mem_rookFacet.mpr hpivot, ?_, ?_⟩
    · rintro ⟨itemRow, itemCol⟩ hitem
      obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp hitem
      have hcommon := (hinter itemRow).1
        (Finset.mem_inter.mpr ⟨mem_rookFacet.mp hleft, mem_rookFacet.mp hright⟩)
      refine Finset.mem_erase.mpr ⟨?_, hright⟩
      intro heq
      have hrow : itemRow = row := congrArg Sigma.fst heq
      subst itemRow
      have hcol : itemCol = pivot := by simpa using heq
      subst itemCol
      rw [(hinter row).2, ite_eq_left rfl] at hcommon
      exact (Finset.mem_erase.mp hcommon).1 rfl
    · rintro ⟨itemRow, itemCol⟩ hitem
      obtain ⟨hne, hright⟩ := Finset.mem_erase.mp hitem
      have hcommon : itemCol ∈ previous itemRow ∩ right.val itemRow := by
        rw [(hinter itemRow).2]
        by_cases hrow : itemRow = row
        · subst itemRow
          rw [ite_eq_left rfl]
          exact Finset.mem_erase.mpr ⟨fun heq => hne (by subst itemCol; rfl), mem_rookFacet.mp hright⟩
        · rw [ite_eq_right hrow]
          exact mem_rookFacet.mp hright
      exact mem_rookFacet.mpr (Finset.mem_inter.mp hcommon).1


end FairDivision.Topology.Chessboard.ShellingTopology
