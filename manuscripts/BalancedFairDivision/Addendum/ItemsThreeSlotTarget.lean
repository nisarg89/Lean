import FairDivision.Topology.OrderedIntervalPacking.Spec
import FairDivision.Topology.ConstrainedNecklace.FullLabelFaces
import FairDivision.Topology.NerveConnectivity.ClosedRealization

/-! One persistent finite target for the ordered roundings of all source faces. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSlotTarget

open FairDivision.Topology.ConstrainedNecklace.FullLabelFaces FairDivision.Topology.FiniteOrderComplex FairDivision.Topology.OrderedIntervalPacking.Spec
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open scoped BigOperators

/-- Ambient coordinates remember the actual label and ordered slot of each interval. -/
abbrev RoundingAmbient (n m : ℕ) := (Vertex n → Finset (Fin m)) × (Fin n → Fin 2)

/-- Constrain the ambient coordinates by a face, the real quota, and the credit budget. -/
def facePacking {n m : ℕ} (F : Finset (Vertex n)) (x : RoundingAmbient n m) : Prop :=
  (∀ a, HasAtMostIntervals 1 (x.1 a)) ∧
  (∀ a ∉ F, x.1 a = ∅) ∧
  (∀ a b, a.2 < b.2 → ∀ i ∈ x.1 a, ∀ j ∈ x.1 b, i < j) ∧
  (∀ s, upperSize n m - 1 ≤ (∑ c, (x.1 (s, c)).card) + (x.2 s : ℕ)) ∧
  (∑ s, (x.2 s : ℕ)) ≤ n * upperSize n m - m

/-- Only vertices supported on some allowed face are needed by the carrier. -/
abbrev SlotTarget (n m : ℕ) :=
  {x : RoundingAmbient n m // ∃ F, Allowed F ∧ facePacking F x}

noncomputable instance (n m : ℕ) : Fintype (SlotTarget n m) := Fintype.ofFinite _

abbrev SlotFaceTarget {n : ℕ} (m : ℕ) (F : AllowedFace n) :=
  {x : SlotTarget n m // facePacking F.val x.val}

noncomputable instance {n : ℕ} (m : ℕ) (F : AllowedFace n) :
    Fintype (SlotFaceTarget m F) := Fintype.ofFinite _

theorem facePacking_mono {n m : ℕ} {F G : Finset (Vertex n)} (hFG : F ⊆ G)
    {x : RoundingAmbient n m} (hx : facePacking F x) : facePacking G x :=
  ⟨hx.1, fun a outside => hx.2.1 a (fun present => outside (hFG present)), hx.2.2⟩

/-- The common target carries a face when all positive support vertices satisfy its guard. -/
def slotCarrier {n m : ℕ} (F : AllowedFace n) : Set (OrderPoint (SlotTarget n m)) :=
  {x | ∀ vertex ∈ finiteSimplexSupport x.val, facePacking F.val vertex.val}

theorem slotCarrier_mono {n m : ℕ} {F G : AllowedFace n} (le : F ≤ G) :
    slotCarrier (m := m) F ⊆ slotCarrier G := by
  intro x atF v hv
  exact facePacking_mono le (atF v hv)

theorem slotCarrier_isClosed {n m : ℕ} (F : AllowedFace n) :
    IsClosed (slotCarrier (m := m) F) := by
  let good (v : SlotTarget n m) := facePacking F.val v.val
  have eq : slotCarrier (m := m) F = (Subtype.val : OrderPoint (SlotTarget n m) → _)
      ⁻¹' simplicialRealization (constrainedComplex good) := by
    ext x
    exact ⟨fun valid => ⟨x.property, valid⟩, fun valid => valid.2⟩
  rw [eq]
  exact (simplicialRealization_isClosed _).preimage continuous_subtype_val


end FairDivision.BF.Addendum.ItemsThreeSlotTarget
