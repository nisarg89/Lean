import FairDivision.Topology.FiniteSimplexSupport

/-! The constrained necklace source and its equal-length slice. -/

namespace FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource

open FairDivision.Topology

abbrev Slot (n : ℕ) := Fin (3 * n - 2)

abbrev Vertex (n : ℕ) := Fin n × Slot n

/-- A face records labels of separate ordered slots, even when adjacent labels agree. -/
def Allowed {n : ℕ} (face : Finset (Vertex n)) : Prop :=
  (∀ first ∈ face, ∀ second ∈ face, first.2 = second.2 → first = second) ∧
  (∀ label : Fin n, (face.filter (fun vertex => vertex.1 = label)).card ≤ 2) ∧
  face.card ≤ 2 * n - 1

theorem Allowed.mono {n : ℕ} {small large : Finset (Vertex n)}
    (hLarge : Allowed large) (hSub : small ⊆ large) : Allowed small := by
  refine ⟨?_, ?_, (Finset.card_le_card hSub).trans hLarge.2.2⟩
  · intro first hFirst second hSecond hSlot
    exact hLarge.1 first (hSub hFirst) second (hSub hSecond) hSlot
  · intro label
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans (hLarge.2.1 label)

/-- The total cap is equivalent to requiring at least one row of capacity one. -/
theorem allowed_iff_symmetrized {n : ℕ} (hn : 0 < n) (face : Finset (Vertex n)) :
    Allowed face ↔
      (∀ first ∈ face, ∀ second ∈ face, first.2 = second.2 → first = second) ∧
      (∀ label : Fin n, (face.filter (fun vertex => vertex.1 = label)).card ≤ 2) ∧
      (∃ label : Fin n, (face.filter (fun vertex => vertex.1 = label)).card ≤ 1) := by
  let rowCount (label : Fin n) := (face.filter (fun vertex => vertex.1 = label)).card
  have hSum : face.card = ∑ label : Fin n, rowCount label :=
    Finset.card_eq_sum_card_fiberwise (f := (Prod.fst : Vertex n → Fin n))
      (s := face) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Allowed face ↔ _ ∧ (∀ label, rowCount label ≤ 2) ∧ ∃ label, rowCount label ≤ 1
  constructor
  · rintro ⟨hDistinct, hRows, hTotal⟩
    refine ⟨hDistinct, hRows, ?_⟩
    by_contra! hShort
    have hLower : (∑ _label : Fin n, (2 : ℕ)) ≤ ∑ label, rowCount label := by
      apply Finset.sum_le_sum
      intro label _
      have := hShort label
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, ← hSum] at hLower
    omega
  · rintro ⟨hDistinct, hRows, short, hShort⟩
    refine ⟨hDistinct, hRows, ?_⟩
    have hUpper : (∑ label, rowCount label) < ∑ _label : Fin n, (2 : ℕ) := by
      apply Finset.sum_lt_sum (fun label _ => hRows label)
      exact ⟨short, Finset.mem_univ short, by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, ← hSum] at hUpper
    omega

abbrev Weights (n : ℕ) :=
  {weight : Vertex n → ℝ // (∀ vertex, 0 ≤ weight vertex) ∧ ∑ vertex, weight vertex = 1}

def source (n : ℕ) : Set (Weights n) := {weight | Allowed (finiteSimplexSupport weight)}

def labelMass {n : ℕ} (weight : Weights n) (label : Fin n) : ℝ :=
  ∑ slot : Slot n, weight.val (label, slot)

theorem continuous_labelMass {n : ℕ} (label : Fin n) :
    Continuous (fun weight : Weights n => labelMass weight label) :=
  continuous_finsetSum _ fun slot _ => (continuous_apply (label, slot)).comp continuous_subtype_val

def equalLength (n : ℕ) : Set (Weights n) :=
  {weight | ∀ label, labelMass weight label = (n : ℝ)⁻¹}

def slice (n : ℕ) : Set (Weights n) := source n ∩ equalLength n

theorem isClosed_equalLength (n : ℕ) : IsClosed (equalLength n) := by
  rw [show equalLength n = ⋂ label : Fin n,
      {weight : Weights n | labelMass weight label = (n : ℝ)⁻¹} by
    ext weight
    simp [equalLength]]
  exact isClosed_iInter fun label => isClosed_eq (continuous_labelMass label) continuous_const

def facePoints {n : ℕ} (face : Finset (Vertex n)) : Set (Weights n) :=
  {weight | ∀ vertex, vertex ∉ face → weight.val vertex = 0}

theorem mem_facePoints_iff {n : ℕ} (face : Finset (Vertex n)) (weight : Weights n) :
    weight ∈ facePoints face ↔ finiteSimplexSupport weight ⊆ face := by
  constructor
  · intro h vertex hVertex
    by_contra hOutside
    have hPos := (mem_finiteSimplexSupport_iff weight vertex).mp hVertex
    rw [h vertex hOutside] at hPos
    exact (lt_irrefl 0) hPos
  · intro h vertex hOutside
    refine le_antisymm (le_of_not_gt fun hPos => hOutside (h ?_)) (weight.property.1 vertex)
    exact (mem_finiteSimplexSupport_iff weight vertex).mpr hPos

theorem isClosed_facePoints {n : ℕ} (face : Finset (Vertex n)) : IsClosed (facePoints face) := by
  rw [show facePoints face = ⋂ vertex : Vertex n, ⋂ (_ : vertex ∉ face),
      {weight : Weights n | weight.val vertex = 0} by
    ext weight
    simp [facePoints]]
  exact isClosed_iInter fun vertex => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply vertex).comp continuous_subtype_val) continuous_const

theorem isClosed_source (n : ℕ) : IsClosed (source n) := by
  rw [show source n = ⋃ face : {face : Finset (Vertex n) // Allowed face},
      facePoints face.val by
    ext weight
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨finiteSimplexSupport weight, h⟩,
        (mem_facePoints_iff _ _).mpr (fun _ hVertex => hVertex)⟩
    · intro h
      obtain ⟨face, hFace⟩ := Set.mem_iUnion.mp h
      exact face.property.mono ((mem_facePoints_iff _ _).mp hFace)]
  exact isClosed_iUnion_of_finite fun face => isClosed_facePoints face.val

theorem isClosed_slice (n : ℕ) : IsClosed (slice n) :=
  (isClosed_source n).inter (isClosed_equalLength n)

def vertexPerm {n : ℕ} (perm : Equiv.Perm (Fin n)) : Equiv.Perm (Vertex n) :=
  perm.prodCongr (Equiv.refl (Slot n))

def relabel {n : ℕ} (perm : Equiv.Perm (Fin n)) (weight : Weights n) : Weights n :=
  ⟨fun vertex => weight.val ((vertexPerm perm).symm vertex),
    fun vertex => weight.property.1 ((vertexPerm perm).symm vertex),
    ((vertexPerm perm).symm.sum_comp weight.val).trans weight.property.2⟩

@[simp] theorem relabel_apply {n : ℕ} (perm : Equiv.Perm (Fin n)) (weight : Weights n)
    (label : Fin n) (slot : Slot n) :
    (relabel perm weight).val (perm label, slot) = weight.val (label, slot) := by
  change weight.val ((vertexPerm perm).symm (vertexPerm perm (label, slot))) = _
  rw [Equiv.symm_apply_apply]

theorem continuous_relabel {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    Continuous (relabel perm) := by
  have h : Continuous (fun (weight : Weights n) (vertex : Vertex n) =>
      weight.val ((vertexPerm perm).symm vertex)) :=
    continuous_pi fun vertex =>
      (continuous_apply ((vertexPerm perm).symm vertex)).comp continuous_subtype_val
  exact h.subtype_mk _

@[simp] theorem relabel_refl {n : ℕ} (weight : Weights n) :
    relabel (Equiv.refl (Fin n)) weight = weight := by
  apply Subtype.ext
  rfl

theorem relabel_trans {n : ℕ} (first second : Equiv.Perm (Fin n)) (weight : Weights n) :
    relabel second (relabel first weight) = relabel (first.trans second) weight := by
  apply Subtype.ext
  rfl

theorem Allowed.relabel {n : ℕ} {face : Finset (Vertex n)} (hFace : Allowed face)
    (perm : Equiv.Perm (Fin n)) : Allowed (face.map (vertexPerm perm).toEmbedding) := by
  refine ⟨?_, ?_, by simpa only [Finset.card_map] using hFace.2.2⟩
  · intro first hFirst second hSecond hSlot
    obtain ⟨oldFirst, hOldFirst, rfl⟩ := Finset.mem_map.mp hFirst
    obtain ⟨oldSecond, hOldSecond, rfl⟩ := Finset.mem_map.mp hSecond
    exact congrArg _ (hFace.1 oldFirst hOldFirst oldSecond hOldSecond hSlot)
  · intro label
    rw [Finset.filter_map, Finset.card_map]
    have hPred : (fun vertex : Vertex n => vertex.1 = label) ∘
        (vertexPerm perm).toEmbedding = (fun vertex => vertex.1 = perm.symm label) := by
      funext vertex
      change (perm vertex.1 = label) = (vertex.1 = perm.symm label)
      exact propext ⟨fun h => perm.injective (h.trans (perm.apply_symm_apply label).symm),
        fun h => (congrArg perm h).trans (perm.apply_symm_apply label)⟩
    have hFilter : face.filter ((fun vertex => vertex.1 = label) ∘
        (vertexPerm perm).toEmbedding) = face.filter (fun vertex => vertex.1 = perm.symm label) := by
      ext vertex
      simp only [Finset.mem_filter, congrFun hPred vertex]
    rw [hFilter]
    exact hFace.2.1 (perm.symm label)

theorem support_relabel {n : ℕ} (perm : Equiv.Perm (Fin n)) (weight : Weights n) :
    finiteSimplexSupport (relabel perm weight) =
      (finiteSimplexSupport weight).map (vertexPerm perm).toEmbedding := by
  ext vertex
  rw [Finset.mem_map]
  constructor
  · intro h
    have hPos := (mem_finiteSimplexSupport_iff (relabel perm weight) vertex).mp h
    exact ⟨(vertexPerm perm).symm vertex, (mem_finiteSimplexSupport_iff _ _).mpr hPos,
      (vertexPerm perm).apply_symm_apply vertex⟩
  · rintro ⟨old, hOld, rfl⟩
    apply (mem_finiteSimplexSupport_iff (relabel perm weight) _).mpr
    change 0 < weight.val ((vertexPerm perm).symm (vertexPerm perm old))
    rw [Equiv.symm_apply_apply]
    exact (mem_finiteSimplexSupport_iff _ _).mp hOld

theorem relabel_mem_source {n : ℕ} (perm : Equiv.Perm (Fin n)) {weight : Weights n}
    (hWeight : weight ∈ source n) : relabel perm weight ∈ source n := by
  change Allowed (finiteSimplexSupport (relabel perm weight))
  rw [support_relabel]
  exact (show Allowed (finiteSimplexSupport weight) from hWeight).relabel perm

@[simp] theorem labelMass_relabel {n : ℕ} (perm : Equiv.Perm (Fin n))
    (weight : Weights n) (label : Fin n) : labelMass (relabel perm weight) (perm label) =
      labelMass weight label := by
  simp [labelMass]

theorem relabel_mem_slice {n : ℕ} (perm : Equiv.Perm (Fin n)) {weight : Weights n}
    (hWeight : weight ∈ slice n) : relabel perm weight ∈ slice n := by
  refine ⟨relabel_mem_source perm hWeight.1, ?_⟩
  intro label
  obtain ⟨old, rfl⟩ := perm.surjective label
  rw [labelMass_relabel]
  exact hWeight.2 old

theorem exists_slot_pos_of_mem_slice {n : ℕ} (hn : 0 < n) {weight : Weights n}
    (hWeight : weight ∈ slice n) (label : Fin n) : ∃ slot, 0 < weight.val (label, slot) := by
  by_contra! hNone
  have hZero (slot : Slot n) : weight.val (label, slot) = 0 :=
    le_antisymm (hNone slot) (weight.property.1 _)
  have hMass : labelMass weight label = (n : ℝ)⁻¹ := hWeight.2 label
  have hPos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  rw [labelMass, Finset.sum_eq_zero (fun slot _ => hZero slot)] at hMass
  exact (ne_of_gt hPos) hMass.symm

theorem fixes_label_of_support_relabel_eq {n : ℕ} (perm : Equiv.Perm (Fin n))
    {weight : Weights n} (hWeight : weight ∈ source n)
    (hFixed : finiteSimplexSupport (relabel perm weight) = finiteSimplexSupport weight)
    {label : Fin n} {slot : Slot n} (hOld : (label, slot) ∈ finiteSimplexSupport weight) :
    perm label = label := by
  have hNew : (perm label, slot) ∈ finiteSimplexSupport weight := by
    rw [← hFixed, support_relabel]
    exact Finset.mem_map.mpr ⟨(label, slot), hOld, rfl⟩
  exact congrArg Prod.fst (hWeight.1 _ hNew _ hOld rfl)

/-- A fixed-point-free label permutation cannot stabilize an ambient support. -/
theorem exists_fixed_label_of_support_relabel_eq {n : ℕ} (perm : Equiv.Perm (Fin n))
    {weight : Weights n} (hWeight : weight ∈ source n)
    (hFixed : finiteSimplexSupport (relabel perm weight) = finiteSimplexSupport weight) :
    ∃ label, perm label = label := by
  obtain ⟨⟨label, slot⟩, hOld⟩ := finiteSimplexSupport_nonempty weight
  exact ⟨label, fixes_label_of_support_relabel_eq perm hWeight hFixed hOld⟩

/-- A permutation stabilizing the positive support of a balanced point fixes every label. -/
theorem eq_refl_of_support_relabel_eq {n : ℕ} (hn : 0 < n) (perm : Equiv.Perm (Fin n))
    {weight : Weights n} (hWeight : weight ∈ slice n)
    (hFixed : finiteSimplexSupport (relabel perm weight) = finiteSimplexSupport weight) :
    perm = Equiv.refl (Fin n) := by
  apply Equiv.ext
  intro label
  obtain ⟨slot, hPos⟩ := exists_slot_pos_of_mem_slice hn hWeight label
  exact fixes_label_of_support_relabel_eq perm hWeight.1 hFixed
    ((mem_finiteSimplexSupport_iff weight (label, slot)).mpr hPos)

/-- The one-measure specialization of Theorem 6.14, to be proved for `n = p^r`
with `p` prime and `0 < r`. This defines a proposition, without asserting it.
The paper's route needs `NullConnectedSpace (2 * n - 3) (source n)` for the
symmetrized row capacities in `allowed_iff_symmetrized` (Theorem 2.7).
Transfer from the universal join with `2 * n - 1` colors, using the regular
elementary abelian label action. The paired length/preference test map takes
values in two reduced real regular representations: use the odd-prime character
obstruction at `q = n - 1`, or the DKGM sign-character obstruction with each
nontrivial sign character repeated twice at `p = 2`. The closed-cover step
uses subordinate preference weights, a positive-support matching, and a limit. -/
def ClosedCoverMatching (n : ℕ) : Prop :=
  ∀ cover : Fin n → Fin n → Set (source n),
    (∀ agent label, IsClosed (cover agent label)) →
    (∀ agent point, ∃ label, point ∈ cover agent label) →
    (∀ perm agent label (point : source n),
      (⟨relabel perm point.val, relabel_mem_source perm point.property⟩ : source n) ∈
        cover agent (perm label) ↔ point ∈ cover agent label) →
    ∃ (point : source n) (matchLabels : Equiv.Perm (Fin n)),
      point.val ∈ equalLength n ∧ ∀ agent, point ∈ cover agent (matchLabels agent)


end FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
