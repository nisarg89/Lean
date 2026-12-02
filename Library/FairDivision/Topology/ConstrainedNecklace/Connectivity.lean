import FairDivision.Topology.Chessboard.ShellingTopology
import FairDivision.Topology.ConstrainedNecklace.Configuration
import FairDivision.Topology.NerveConnectivity.RealizationEquiv

/-! The constrained necklace source is the union of fixed-capacity chessboards with one short row. -/

namespace FairDivision.Topology.ConstrainedNecklace.Connectivity

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.Chessboard.RookPacking FairDivision.Topology.Chessboard.ShellingTopology
open FairDivision.Topology.ConstrainedNecklace.Configuration (Vertex Allowed allowed_iff_symmetrized source)
open scoped BigOperators

abbrev Slot := FairDivision.Topology.ConstrainedNecklace.Configuration.Slot

abbrev Rook (n : ℕ) := Σ _ : Fin n, Slot n

def capacity {n : ℕ} (short : Finset (Fin n)) (row : Fin n) : ℕ :=
  if row ∈ short then 1 else 2

theorem capacity_sum {n : ℕ} (short : Finset (Fin n)) :
    ∑ row, capacity short row = 2 * n - short.card := by
  have hsum : ∑ row, (capacity short row + if row ∈ short then 1 else 0) = 2 * n := by
    calc
      _ = ∑ _row : Fin n, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro row _
        by_cases h : row ∈ short <;> simp [capacity, h]
      _ = _ := by simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib] at hsum
  have hcard : (∑ row : Fin n, if row ∈ short then (1 : ℕ) else 0) = short.card := by
    simp
  omega

def board {n : ℕ} (short : Finset (Fin n)) : PreAbstractSimplicialComplex (Rook n) :=
  fixedCapacityComplex (capacity short)

private def rowSlots {n : ℕ} (face : Finset (Rook n)) (row : Fin n) : Finset (Slot n) :=
  Finset.univ.filter fun col => Sigma.mk row col ∈ face

private theorem mem_rowSlots {n : ℕ} {face : Finset (Rook n)}
    {row : Fin n} {col : Slot n} : col ∈ rowSlots face row ↔ Sigma.mk row col ∈ face := by
  simp [rowSlots]

private def DistinctColumns {n : ℕ} (face : Finset (Rook n)) : Prop :=
  ∀ first ∈ face, ∀ second ∈ face, first.2 = second.2 → first = second

private theorem distinctColumns_iff {n : ℕ} (face : Finset (Rook n)) :
    DistinctColumns face ↔ Pairwise (fun left right => Disjoint (rowSlots face left) (rowSlots face right)) := by
  constructor
  · intro hDistinct left right hne
    refine Finset.disjoint_left.mpr fun col hleft hright => hne ?_
    exact congrArg Sigma.fst (hDistinct _ (mem_rowSlots.mp hleft) _ (mem_rowSlots.mp hright) rfl)
  · rintro hPair ⟨left, col⟩ hleft ⟨right, other⟩ hright (heq : col = other)
    subst other
    by_cases hrow : left = right
    · subst right
      rfl
    · exact (Finset.disjoint_left.mp (hPair hrow) (mem_rowSlots.mpr hleft)
        (mem_rowSlots.mpr hright)).elim

theorem mem_board_iff {n : ℕ} (short : Finset (Fin n))
    (hwidth : (∑ row, capacity short row) ≤ Fintype.card (Slot n)) (face : Finset (Rook n)) :
    face ∈ board short ↔
      face.Nonempty ∧ DistinctColumns face ∧ ∀ row, (rowSlots face row).card ≤ capacity short row := by
  classical
  change (face.Nonempty ∧ ∃ other ∈
    Set.range (fun placement : {p : Placement (Fin n) (Slot n) // IsSaturated (capacity short) p} =>
      Finset.univ.sigma placement.val), face ⊆ other) ↔ _
  constructor
  · rintro ⟨hne, _, ⟨placement, rfl⟩, hsub⟩
    have hrow (row : Fin n) : rowSlots face row ⊆ placement.val row := by
      intro col hcol
      exact (Finset.mem_sigma.mp (hsub (mem_rowSlots.mp hcol))).2
    exact ⟨hne, (distinctColumns_iff face).mpr (fun {_ _} hne' =>
      (placement.property.2 hne').mono (hrow _) (hrow _)), fun row =>
        (Finset.card_le_card (hrow row)).trans_eq (placement.property.1 row)⟩
  · rintro ⟨hne, hDistinct, hCaps⟩
    obtain ⟨placement, hsat, hsub⟩ := exists_saturated_extension (capacity short) hwidth
      (rowSlots face) ⟨hCaps, (distinctColumns_iff face).mp hDistinct⟩
    refine ⟨hne, _, ⟨⟨placement, hsat⟩, rfl⟩, ?_⟩
    rintro ⟨row, col⟩ hcol
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hsub row (mem_rowSlots.mpr hcol)⟩

private theorem board_width {n : ℕ} {short : Finset (Fin n)} (hshort : short.Nonempty) :
    (∑ row, capacity short row) + Fintype.card (Fin n) - 1 ≤ Fintype.card (Slot n) := by
  have hpos := hshort.card_pos
  rw [capacity_sum]
  simp only [Fintype.card_fin]
  omega

private theorem board_mem {n : ℕ} {short : Finset (Fin n)} (hshort : short.Nonempty)
    (face : Finset (Rook n)) : face ∈ board short ↔
      face.Nonempty ∧ DistinctColumns face ∧ ∀ row, (rowSlots face row).card ≤ capacity short row :=
  mem_board_iff short (by
    have hwidth := board_width hshort
    obtain ⟨row, _⟩ := hshort
    have hrow := row.isLt
    rw [Fintype.card_fin] at hwidth
    omega) face

def shortBoard {n : ℕ} (row : Fin n) : PreAbstractSimplicialComplex (Rook n) := board {row}

theorem mem_intersection_iff {n : ℕ} {short : Finset (Fin n)} (hshort : short.Nonempty)
    (face : Finset (Rook n)) : (∀ row ∈ short, face ∈ shortBoard row) ↔ face ∈ board short := by
  have hsingle (row : Fin n) := board_mem (Finset.singleton_nonempty row) face
  rw [board_mem hshort]
  constructor
  · intro hall
    obtain ⟨first, hfirst⟩ := hshort
    have hface := (hsingle first).mp (hall first hfirst)
    refine ⟨hface.1, hface.2.1, fun row => ?_⟩
    by_cases hrow : row ∈ short
    · simpa [capacity, hrow] using ((hsingle row).mp (hall row hrow)).2.2 row
    · have heq : row ≠ first := by
        intro heq
        subst row
        exact hrow hfirst
      simpa [capacity, hrow, heq] using hface.2.2 row
  · rintro ⟨hne, hdistinct, hcaps⟩ row hrow
    refine (hsingle row).mpr ⟨hne, hdistinct, fun other => ?_⟩
    have hbound := hcaps other
    by_cases heq : other = row
    · subst other
      simpa [capacity, hrow] using hbound
    · by_cases hother : other ∈ short <;> simp [capacity, heq, hother] at hbound ⊢ <;> omega

theorem realization_intersection {n : ℕ} {short : Finset (Fin n)} (hshort : short.Nonempty) :
    coverIntersection (fun row => simplicialRealization (shortBoard row)) short =
      simplicialRealization (board short) := by
  ext weight
  simp only [coverIntersection, Set.mem_iInter, simplicialRealization, Set.mem_ofPred_eq]
  exact mem_intersection_iff hshort _

theorem intersection_nullConnected {n : ℕ} (hn : 2 ≤ n) {short : Finset (Fin n)}
    (hshort : short.Nonempty) :
    NullConnectedSet (2 * n - short.card - 2)
      (coverIntersection (fun row => simplicialRealization (shortBoard row)) short) := by
  have hcard : short.card ≤ n := Finset.card_le_univ short |>.trans_eq (Fintype.card_fin n)
  have hrank : 2 ≤ ∑ row, capacity short row := by rw [capacity_sum]; omega
  rw [realization_intersection hshort, ← capacity_sum]
  exact fixed_capacity_nullConnected (capacity short) (List.finRange n) (List.nodup_finRange n)
    List.mem_finRange (board_width hshort) hrank

theorem cover_nullConnected {n : ℕ} (hn : 2 ≤ n) :
    NullConnectedSet (2 * n - 3) (simplicialRealization (⨆ row : Fin n, shortBoard row)) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply operationalFiniteCover (2 * n - 3)
  constructor
  · obtain ⟨point⟩ := (intersection_nullConnected hn
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty)).1
    have hpoint := point.property
    simp only [coverIntersection, Set.mem_iInter, Finset.mem_univ, true_implies] at hpoint
    exact ⟨point.val, hpoint⟩
  · intro short hshort _
    have hdegree : 2 * n - 3 + 1 - short.card = 2 * n - short.card - 2 := by omega
    rw [hdegree]
    exact intersection_nullConnected hn hshort

private theorem mem_cover_iff {n : ℕ} (face : Finset (Rook n)) :
    face ∈ (⨆ row : Fin n, shortBoard row) ↔
      face.Nonempty ∧ DistinctColumns face ∧
        (∀ row, (rowSlots face row).card ≤ 2) ∧ ∃ row, (rowSlots face row).card ≤ 1 := by
  have hunion : face ∈ (⨆ row : Fin n, shortBoard row) ↔ ∃ row, face ∈ shortBoard row := by
    change face ∈ (⋃ piece ∈ Set.range (@shortBoard n), piece.faces) ↔ _
    constructor
    · intro hface
      obtain ⟨piece, ⟨row, rfl⟩, hmem⟩ := Set.mem_iUnion₂.mp hface
      exact ⟨row, hmem⟩
    · rintro ⟨row, hmem⟩
      exact Set.mem_iUnion₂.mpr ⟨shortBoard row, Set.mem_range_self row, hmem⟩
  rw [hunion]
  constructor
  · rintro ⟨short, hface⟩
    obtain ⟨hne, hdistinct, hcaps⟩ := (board_mem (Finset.singleton_nonempty short) face).mp hface
    refine ⟨hne, hdistinct, fun row => (hcaps row).trans ?_, short, ?_⟩
    · by_cases heq : row = short <;> simp [capacity, heq]
    · simpa [capacity] using hcaps short
  · rintro ⟨hne, hdistinct, hcaps, short, hshort⟩
    refine ⟨short, (board_mem (Finset.singleton_nonempty short) face).mpr
      ⟨hne, hdistinct, fun row => ?_⟩⟩
    by_cases heq : row = short
    · subst row
      simpa [capacity] using hshort
    · simpa [capacity, heq] using hcaps row

private def sourceComplex (n : ℕ) : PreAbstractSimplicialComplex (Vertex n) where
  faces := {face | face.Nonempty ∧ Allowed face}
  isRelLowerSet_faces := by
    intro face hface
    change face.Nonempty ∧ Allowed face at hface
    refine ⟨hface.1, ?_⟩
    intro smaller hsub hne
    exact ⟨hne, hface.2.mono hsub⟩

private theorem realization_source (n : ℕ) : simplicialRealization (sourceComplex n) = source n := by
  ext weight
  change (finiteSimplexSupport weight).Nonempty ∧ Allowed (finiteSimplexSupport weight) ↔
    Allowed (finiteSimplexSupport weight)
  exact ⟨And.right, fun h => ⟨finiteSimplexSupport_nonempty weight, h⟩⟩

private def rookEquiv (n : ℕ) : Rook n ≃ Vertex n := Equiv.sigmaEquivProd (Fin n) (Slot n)

private theorem row_count_image {n : ℕ} (face : Finset (Rook n)) (row : Fin n) :
    ((face.image (rookEquiv n)).filter (fun vertex => vertex.1 = row)).card =
      (rowSlots face row).card := by
  have heq : (face.image (rookEquiv n)).filter (fun vertex => vertex.1 = row) =
      (rowSlots face row).image (fun col => (row, col)) := by
    ext vertex
    rcases vertex with ⟨itemRow, col⟩
    simp only [Finset.mem_filter, Finset.mem_image, mem_rowSlots]
    constructor
    · rintro ⟨⟨⟨oldRow, oldCol⟩, hold, heq⟩, hrow⟩
      change itemRow = row at hrow
      subst itemRow
      change (oldRow, oldCol) = (row, col) at heq
      obtain ⟨hrow, hcol⟩ := Prod.mk.inj heq
      subst oldRow
      subst oldCol
      exact ⟨col, hold, rfl⟩
    · rintro ⟨oldCol, hold, heq⟩
      obtain ⟨hrow, hcol⟩ := Prod.mk.inj heq
      subst itemRow
      subst oldCol
      exact ⟨⟨⟨row, col⟩, hold, rfl⟩, rfl⟩
  rw [heq]
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

private theorem distinctColumns_image {n : ℕ} (face : Finset (Rook n)) :
    DistinctColumns face ↔
      ∀ first ∈ face.image (rookEquiv n), ∀ second ∈ face.image (rookEquiv n),
        first.2 = second.2 → first = second := by
  constructor
  · intro h first hfirst second hsecond hcol
    obtain ⟨oldFirst, holdFirst, rfl⟩ := Finset.mem_image.mp hfirst
    obtain ⟨oldSecond, holdSecond, rfl⟩ := Finset.mem_image.mp hsecond
    exact congrArg (rookEquiv n) (h oldFirst holdFirst oldSecond holdSecond hcol)
  · intro h first hfirst second hsecond hcol
    apply (rookEquiv n).injective
    exact h _ (Finset.mem_image.mpr ⟨first, hfirst, rfl⟩)
      _ (Finset.mem_image.mpr ⟨second, hsecond, rfl⟩) hcol

private theorem mem_cover_iff_source_image {n : ℕ} (hn : 0 < n) (face : Finset (Rook n)) :
    face ∈ (⨆ row : Fin n, shortBoard row) ↔ face.image (rookEquiv n) ∈ sourceComplex n := by
  change _ ↔ (face.image (rookEquiv n)).Nonempty ∧ Allowed (face.image (rookEquiv n))
  rw [mem_cover_iff, allowed_iff_symmetrized hn, Finset.image_nonempty, ← distinctColumns_image]
  simp only [row_count_image]

/-- Reindexing a rook by its row and column identifies the cover union with the necklace source. -/
noncomputable def sourceHomeomorph {n : ℕ} (hn : 0 < n) :
    simplicialRealization (⨆ row : Fin n, shortBoard row) ≃ₜ source n := by
  refine (realizationHomeomorphOfVertexEquiv _ (sourceComplex n) (rookEquiv n)
    (fun face => (mem_cover_iff_source_image hn face).mp) ?_).trans
    (Homeomorph.setCongr (realization_source n))
  intro face hface
  apply (mem_cover_iff_source_image hn (face.image (rookEquiv n).symm)).mpr
  have himage : (face.image (rookEquiv n).symm).image (rookEquiv n) = face := by
    rw [Finset.image_image]
    simp [Function.comp_def]
  rwa [himage]

theorem source_nullConnected {n : ℕ} (hn : 2 ≤ n) :
    NullConnectedSpace (2 * n - 3) (source n) :=
  NullConnectedSpace.ofHomotopyEquiv (sourceHomeomorph (by omega)).toHomotopyEquiv
    (cover_nullConnected hn)


end FairDivision.Topology.ConstrainedNecklace.Connectivity
