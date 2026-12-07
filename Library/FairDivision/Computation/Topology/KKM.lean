import EconCSLib.Math.FixedPoint.KKM

/-!
# Closed KKM on the simplex subtype

The imported KKM theorem uses closed subsets of the ambient coordinate space.
This adapter states the form used in the fair-division manuscript: the label
sets are closed relative to the simplex. The proof adds no mathematical axiom.
-/

set_option autoImplicit false

namespace FairDivision.Topology

/-- Closed KKM for sets of simplex points, with the face condition stated
pointwise. The separate whole-simplex cover assumption in the paper follows
from the face condition by taking all vertices. -/
theorem kkm_closed_subtype {n : ℕ} (hn : 0 < n)
    (F : Fin n → Set (stdSimplex ℝ (Fin n)))
    (hclosed : ∀ i, IsClosed (F i))
    (hface : ∀ (σ : Finset (Fin n)) (x : stdSimplex ℝ (Fin n)),
      (∀ i ∉ σ, x.1 i = 0) → ∃ i ∈ σ, x ∈ F i) :
    ∃ x : stdSimplex ℝ (Fin n), ∀ i, x ∈ F i := by
  classical
  let G : Fin n → Set (Fin n → ℝ) := fun i => Subtype.val '' F i
  have hG_closed : ∀ i, IsClosed (G i) := by
    intro i
    exact (isClosed_stdSimplex ℝ (Fin n)).isClosedMap_subtype_val (F i) (hclosed i)
  have hG_kkm : IsKKMCover G := by
    intro σ x hx
    obtain ⟨i, hi, hFi⟩ := hface σ ⟨x, hx.1⟩ hx.2
    exact Set.mem_iUnion.mpr ⟨i,
      Set.mem_iUnion.mpr ⟨hi, ⟨⟨x, hx.1⟩, hFi, rfl⟩⟩⟩
  obtain ⟨x, hx, hall⟩ := kkm_closed_cover hn G hG_closed hG_kkm
  refine ⟨⟨x, hx⟩, ?_⟩
  intro i
  obtain ⟨y, hy, hxy⟩ := hall i
  have : y = ⟨x, hx⟩ := Subtype.ext hxy
  exact this ▸ hy

end FairDivision.Topology
