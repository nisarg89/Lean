import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnRationalMesh
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnRationalLabelBridge
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.ComputationalKKMRecovery
import Algorithms.Complexity.Kuhn.Triangulation.SpernerND

/-!
# A fully labeled Kuhn cell gives the near-feasible common-label LP point

This is the quantitative step in the manuscript's computational KKM lemma.
At every grid vertex, the query returns a region containing that vertex and
an auxiliary extension. A panchromatic cell supplies one such vertex for
each label. The exact Kuhn mesh bound then makes these selected extensions
feasible for the common-label LP at objective `1/q`, hence also at the
manuscript's looser `2n/q` objective. No search or LP runtime is asserted.


-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- Select one vertex carrying every color of a panchromatic Kuhn cell. -/
theorem kuhnCell_rainbow_vertex_for_color {d q : ℕ}
    (c : Cell d q) (color : Pt d q → Fin (d + 1))
    (hpan : isPanchromatic color c.simplexVerts)
    (i : Fin (d + 1)) :
    ∃ k : Fin (d + 1), color (c.vertex k) = i := by
  have hi : i ∈ c.simplexVerts.image color := by
    rw [hpan.2]
    exact Finset.mem_univ i
  obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp hi
  obtain ⟨k, _, hpk⟩ := Finset.mem_image.mp hp
  exact ⟨k, hpk.symm ▸ hpi⟩

/-- The selected color vertices, with their original auxiliary extensions,
form a feasible point of the manuscript's near-coincidence LP. The bound
`1/q` is exact for the Kuhn triangulation used here. -/
theorem kuhnCell_rainbow_commonLabelFeasible
    {d q : ℕ} {Aux : Type*} (hq : 0 < q)
    (c : Cell d q) (color : Pt d q → Fin (d + 1))
    (hpan : isPanchromatic color c.simplexVerts)
    (Q : Fin (d + 1) → (Fin (d + 1) → ℚ) → Aux → Prop)
    (extension : Pt d q → Aux)
    (hquery : ∀ p : Pt d q,
      Q (color p) (kuhnRationalGridPoint p) (extension p)) :
    ∃ (a : Fin (d + 1) → Fin (d + 1) → ℚ)
      (z : Fin (d + 1) → Aux),
      CommonLabelFeasible Q a z (1 / (q : ℚ)) := by
  classical
  let selected : Fin (d + 1) → Fin (d + 1) :=
    fun i => (kuhnCell_rainbow_vertex_for_color c color hpan i).choose
  have hselected : ∀ i : Fin (d + 1),
      color (c.vertex (selected i)) = i := by
    intro i
    exact (kuhnCell_rainbow_vertex_for_color c color hpan i).choose_spec
  let a : Fin (d + 1) → Fin (d + 1) → ℚ :=
    fun i => kuhnRationalGridPoint (c.vertex (selected i))
  let z : Fin (d + 1) → Aux := fun i => extension (c.vertex (selected i))
  refine ⟨a, z, ?_, ?_, ?_⟩
  · have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
    exact div_nonneg (by norm_num) hqQ.le
  · intro i
    simpa only [a, z, hselected i] using
      hquery (c.vertex (selected i))
  · intro i j k
    have hmesh := kuhnCell_rational_coord_mesh hq c
      (selected i) (selected j) k
    simpa [a, kuhnRationalGridPoint,
      SpernerGridVertex.toWeight, kuhnCellFEVertex,
      SpernerGridVertex.ofCRNTPt] using hmesh

/-- The manuscript uses the more generous `2n/q` diameter. The exact
`1/q` certificate above supplies that same LP interface directly. -/
theorem kuhnCell_rainbow_commonLabelFeasible_manuscript
    {d q : ℕ} {Aux : Type*} (hq : 0 < q)
    (c : Cell d q) (color : Pt d q → Fin (d + 1))
    (hpan : isPanchromatic color c.simplexVerts)
    (Q : Fin (d + 1) → (Fin (d + 1) → ℚ) → Aux → Prop)
    (extension : Pt d q → Aux)
    (hquery : ∀ p : Pt d q,
      Q (color p) (kuhnRationalGridPoint p) (extension p)) :
    ∃ (a : Fin (d + 1) → Fin (d + 1) → ℚ)
      (z : Fin (d + 1) → Aux),
      CommonLabelFeasible Q a z
        ((2 * ((d + 1 : ℕ) : ℚ)) / (q : ℚ)) := by
  obtain ⟨a, z, hnear⟩ :=
    kuhnCell_rainbow_commonLabelFeasible hq c color hpan Q extension hquery
  refine ⟨a, z, ?_⟩
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hconst : (1 : ℚ) ≤ 2 * ((d + 1 : ℕ) : ℚ) := by
    have hd : (0 : ℚ) ≤ d := by exact_mod_cast Nat.zero_le d
    push_cast
    linarith
  have hbound : (1 : ℚ) / q ≤
      (2 * ((d + 1 : ℕ) : ℚ)) / q :=
    (div_le_div_iff_of_pos_right hqQ).mpr hconst
  exact ⟨le_trans hnear.1 hbound, hnear.2.1,
    fun i j k => le_trans (hnear.2.2 i j k) hbound⟩


/-- Local retained-region near feasibility. Each selected vertex supplies
only its OWN region and original auxiliary extension. Auxiliary types may
depend on the label, and no boundedness or global color-region hypothesis
is assumed. The parameter d may be zero, so singleton simplices are covered. -/
theorem kuhnCell_local_retained_regions_near
    {d q : ℕ} {Aux : Fin (d + 1) → Type*}
    (hq : 0 < q) (c : Cell d q)
    (selected : Fin (d + 1) → Fin (d + 1))
    (Q : ∀ i : Fin (d + 1), (Fin (d + 1) → ℚ) → Aux i → Prop)
    (z : ∀ i : Fin (d + 1), Aux i)
    (hquery : ∀ i : Fin (d + 1),
      Q i (kuhnRationalGridPoint (c.vertex (selected i))) (z i)) :
    ∃ a : Fin (d + 1) → Fin (d + 1) → ℚ,
      (∀ i, a i = kuhnRationalGridPoint (c.vertex (selected i))) ∧
      (∀ i, (∀ k, 0 ≤ a i k) ∧ (∑ k, a i k) = 1) ∧
      (∀ i, Q i (a i) (z i)) ∧
      (∀ i j k, |a i k - a j k| ≤ 1 / (q : ℚ)) ∧
      (∀ i j k, |a i k - a j k| ≤
        (2 * ((d + 1 : ℕ) : ℚ)) / (q : ℚ)) := by
  let a : Fin (d + 1) → Fin (d + 1) → ℚ :=
    fun i => kuhnRationalGridPoint (c.vertex (selected i))
  have hmesh : ∀ i j k, |a i k - a j k| ≤ 1 / (q : ℚ) := by
    intro i j k
    have h := kuhnCell_rational_coord_mesh hq c (selected i) (selected j) k
    simpa [a, kuhnRationalGridPoint, SpernerGridVertex.toWeight,
      kuhnCellFEVertex, SpernerGridVertex.ofCRNTPt] using h
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hconst : (1 : ℚ) ≤ 2 * ((d + 1 : ℕ) : ℚ) := by
    have hd : (0 : ℚ) ≤ d := by exact_mod_cast Nat.zero_le d
    push_cast
    linarith
  have hbound : (1 : ℚ) / q ≤
      (2 * ((d + 1 : ℕ) : ℚ)) / q :=
    (div_le_div_iff_of_pos_right hqQ).mpr hconst
  refine ⟨a, (fun _ => rfl), ?_, hquery, hmesh, ?_⟩
  · intro i
    exact kuhnRationalGridPoint_mem_simplex hq (c.vertex (selected i))
  · intro i j k
    exact (hmesh i j k).trans hbound

/-- The local retained-region adapter in the existing common-label LP
interface, after auxiliary dimensions have been padded to one common type.
The supplied z is retained exactly; no replacement extensions are chosen. -/
theorem kuhnCell_local_commonLabelFeasible
    {d q : ℕ} {Aux : Type*} (hq : 0 < q) (c : Cell d q)
    (selected : Fin (d + 1) → Fin (d + 1))
    (Q : Fin (d + 1) → (Fin (d + 1) → ℚ) → Aux → Prop)
    (z : Fin (d + 1) → Aux)
    (hquery : ∀ i : Fin (d + 1),
      Q i (kuhnRationalGridPoint (c.vertex (selected i))) (z i)) :
    ∃ a : Fin (d + 1) → Fin (d + 1) → ℚ,
      (∀ i, a i = kuhnRationalGridPoint (c.vertex (selected i))) ∧
      CommonLabelFeasible Q a z ((2 * ((d + 1 : ℕ) : ℚ)) / (q : ℚ)) := by
  obtain ⟨a, ha, _, hlocal, _, hnear⟩ :=
    kuhnCell_local_retained_regions_near (Aux := fun _ => Aux)
      hq c selected Q z hquery
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  refine ⟨a, ha, ?_⟩
  exact ⟨div_nonneg (by positivity) hqQ.le, hlocal, hnear⟩

/-- The one-label case needs no Kuhn search: retain its local region at
its unique simplex point and use coincidence zero. Auxiliary values are
unrestricted and are retained exactly. -/
theorem singleton_local_commonLabelFeasible
    {Aux : Type*}
    (Q : Fin 1 → (Fin 1 → ℚ) → Aux → Prop)
    (z : Fin 1 → Aux)
    (hquery : ∀ i : Fin 1, Q i (fun _ => (1 : ℚ)) (z i)) :
    CommonLabelFeasible Q (fun _ _ => (1 : ℚ)) z 0 := by
  refine ⟨le_rfl, hquery, ?_⟩
  intro i j k
  norm_num

end FairDivision.FE

#print axioms FairDivision.FE.kuhnCell_local_retained_regions_near
#print axioms FairDivision.FE.kuhnCell_local_commonLabelFeasible
#print axioms FairDivision.FE.singleton_local_commonLabelFeasible
