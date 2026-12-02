import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform graph approximation for affine interpolation of real interval fibers. -/

namespace FairDivision.BF.Addendum.IdenticalItemsGraphSelection

open Set
open scoped BigOperators

variable {X ι : Type*} [MetricSpace X] {graph : Set (X × ℝ)}

private theorem exists_pair_mesh (hcompact : IsCompact graph)
    (hfiber : ∀ x : X, Convex ℝ {value : ℝ | (x, value) ∈ graph})
    {radius : ℝ} (hpositive : 0 < radius) :
    ∃ mesh > 0, ∀ first ∈ graph, ∀ second ∈ graph, ∀ weight ∈ Icc (0 : ℝ) 1,
      dist first.1 second.1 < mesh →
      (first.1, (1 - weight) * first.2 + weight * second.2) ∈
        Metric.thickening radius graph := by
  let interpolate (pair : (X × ℝ) × ((X × ℝ) × ℝ)) : X × ℝ :=
    (pair.1.1, (1 - pair.2.2) * pair.1.2 + pair.2.2 * pair.2.1.2)
  let separation (pair : (X × ℝ) × ((X × ℝ) × ℝ)) : ℝ :=
    dist pair.1.1 pair.2.1.1
  have hcontinuous : Continuous interpolate := by
    unfold interpolate
    fun_prop
  have hseparation : Continuous separation :=
    continuous_fst.fst.dist continuous_snd.fst.fst
  let bad := (graph ×ˢ (graph ×ˢ Icc (0 : ℝ) 1)) ∩
    (interpolate ⁻¹' Metric.thickening radius graph)ᶜ
  have hbad : IsCompact bad :=
    (hcompact.prod (hcompact.prod isCompact_Icc)).inter_right
      (Metric.isOpen_thickening.preimage hcontinuous).isClosed_compl
  have hbadPositive : ∀ pair ∈ bad, 0 < separation pair := by
    intro pair hp
    rcases pair with ⟨first, second, weight⟩
    change dist first.1 second.1 > 0
    apply dist_pos.mpr
    intro heq
    have hmem : interpolate (first, second, weight) ∈ graph := by
      have hfirst : first.2 ∈ {value : ℝ | (first.1, value) ∈ graph} := hp.1.1
      have hsecond : second.2 ∈ {value : ℝ | (first.1, value) ∈ graph} := by
        change (first.1, second.2) ∈ graph
        rw [heq]
        exact hp.1.2.1
      have hweight : weight ∈ Icc (0 : ℝ) 1 := hp.1.2.2
      simpa [interpolate, smul_eq_mul] using
        hfiber first.1 hfirst hsecond (sub_nonneg.mpr hweight.2) hweight.1
          (sub_add_cancel 1 weight)
    exact hp.2 (Metric.mem_thickening_iff.mpr ⟨_, hmem, by simpa using hpositive⟩)
  by_cases hnonempty : bad.Nonempty
  · obtain ⟨pair, hp, hmin⟩ := hbad.exists_isMinOn hnonempty hseparation.continuousOn
    refine ⟨separation pair, hbadPositive pair hp, ?_⟩
    intro first hfirst second hsecond weight hweight hclose
    by_contra hfar
    have hmem : (first, second, weight) ∈ bad := ⟨⟨hfirst, hsecond, hweight⟩, hfar⟩
    exact (not_lt_of_ge (hmin hmem)) hclose
  · refine ⟨1, zero_lt_one, ?_⟩
    intro first hfirst second hsecond weight hweight _
    by_contra hfar
    exact hnonempty ⟨(first, second, weight), ⟨hfirst, hsecond, hweight⟩, hfar⟩

/-- A single mesh bound works for every finite convex combination, regardless of the
number of sampled points. The product metric is the maximum of the coordinate distances. -/
theorem exists_mesh_for_finite_interpolation (hcompact : IsCompact graph)
    (hfiber : ∀ x : X, Convex ℝ {value : ℝ | (x, value) ∈ graph})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mesh > 0, ∀ (x : X) (indices : Finset ι) (base : ι → X) (value weight : ι → ℝ),
      (∀ i ∈ indices, (base i, value i) ∈ graph) →
      (∀ i ∈ indices, dist (base i) x < mesh) →
      (∀ i ∈ indices, 0 ≤ weight i) → (∑ i ∈ indices, weight i = 1) →
      (x, ∑ i ∈ indices, weight i * value i) ∈ Metric.thickening ε graph := by
  obtain ⟨pairMesh, hpairMesh, hpair⟩ := exists_pair_mesh hcompact hfiber (half_pos hε)
  refine ⟨min (ε / 2) (pairMesh / 2), lt_min (half_pos hε) (half_pos hpairMesh), ?_⟩
  intro x indices base value weight hgraph hnear hnonneg hsum
  have hindices : indices.Nonempty := by
    by_contra hempty
    simp [Finset.not_nonempty_iff_eq_empty.mp hempty] at hsum
  obtain ⟨first, hfirst, hmin⟩ := indices.exists_min_image value hindices
  obtain ⟨last, hlast, hmax⟩ := indices.exists_max_image value hindices
  have hinterval : Convex ℝ (Icc (value first) (value last)) := convex_Icc _ _
  have hbetween : (∑ i ∈ indices, weight i • value i) ∈ Icc (value first) (value last) :=
    hinterval.sum_mem hnonneg hsum (fun i hi => ⟨hmin i hi, hmax i hi⟩)
  rw [← segment_eq_Icc (hmin last hlast), segment_eq_image] at hbetween
  obtain ⟨parameter, hparameter, heq⟩ := hbetween
  have hclose (i : ι) (hi : i ∈ indices) : dist (base i) x < pairMesh / 2 :=
    (hnear i hi).trans_le (min_le_right _ _)
  have hpairClose : dist (base first) (base last) < pairMesh := calc
    _ ≤ dist (base first) x + dist (base last) x := by
      rw [dist_comm (base last) x]
      exact dist_triangle _ _ _
    _ < pairMesh / 2 + pairMesh / 2 := add_lt_add (hclose first hfirst) (hclose last hlast)
    _ = pairMesh := add_halves _
  let average := ∑ i ∈ indices, weight i * value i
  have havg : (1 - parameter) * value first + parameter * value last = average := by
    simpa only [average, smul_eq_mul] using heq
  have hnearFirst : (base first, average) ∈ Metric.thickening (ε / 2) graph := by
    rw [← havg]
    exact hpair (base first, value first) (hgraph first hfirst)
      (base last, value last) (hgraph last hlast) parameter hparameter hpairClose
  obtain ⟨point, hpoint, hdist⟩ := Metric.mem_thickening_iff.mp hnearFirst
  have hshift : dist (x, average) (base first, average) < ε / 2 := by
    change max (dist x (base first)) (dist average average) < ε / 2
    rw [dist_self, dist_comm x (base first)]
    exact max_lt ((hnear first hfirst).trans_le (min_le_left _ _)) (half_pos hε)
  apply Metric.mem_thickening_iff.mpr
  refine ⟨point, hpoint, (dist_triangle _ (base first, average) _).trans_lt ?_⟩
  calc
    _ < ε / 2 + ε / 2 := add_lt_add hshift hdist
    _ = ε := add_halves _

/-- For a supplied affine interpolant, the only required mesh certificate is that every
input has a barycentric representation using nearby sampled vertices. -/
theorem exists_mesh_for_affine_interpolants (hcompact : IsCompact graph)
    (hfiber : ∀ x : X, Convex ℝ {value : ℝ | (x, value) ∈ graph})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mesh > 0, ∀ (interpolant : X → ℝ) (base : ι → X) (value : ι → ℝ),
      (∀ i, (base i, value i) ∈ graph) →
      (∀ x, ∃ (indices : Finset ι) (weight : ι → ℝ),
        (∀ i ∈ indices, dist (base i) x < mesh) ∧
        (∀ i ∈ indices, 0 ≤ weight i) ∧ (∑ i ∈ indices, weight i = 1) ∧
        interpolant x = ∑ i ∈ indices, weight i * value i) →
      ∀ x, (x, interpolant x) ∈ Metric.thickening ε graph := by
  obtain ⟨mesh, hmesh, hfinite⟩ := exists_mesh_for_finite_interpolation hcompact hfiber hε
  refine ⟨mesh, hmesh, ?_⟩
  intro interpolant base value hgraph hlocal x
  obtain ⟨indices, weight, hnear, hnonneg, hsum, heq⟩ := hlocal x
  rw [heq]
  exact hfinite x indices base value weight (fun i _ => hgraph i) hnear hnonneg hsum


end FairDivision.BF.Addendum.IdenticalItemsGraphSelection
