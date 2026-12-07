import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotQueryRegion

/-!
# Finite weak rows for a recorded-sign query region

The QP active set, price signs, and signed-slot assignment are fixed in `T`.
Each continuous constraint is represented by one weak rational row; an
equality is represented by its two orientations. The slot assignment's
injectivity, sign, and balance conditions are discrete side conditions.

The rows below are affine in the continuous weight, QP point, KKT multiplier,
and slot-LP multiplier coordinates. The explicit integer coefficient matrix,
its uniform height bound, and the standard-form LP embedding are subsequent
obligations. This is mathematical source staging, not a runtime claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- One continuous weak inequality in the closed fixed-template region. -/
inductive SpernerRecordedSlotQueryRow (n m : ℕ) where
  | qp (row : SpernerQPRow n m)
  | kktNonnegative (row : SpernerQPRow n m)
  | activeLower (row : SpernerQPRow n m)
  | activeUpper (row : SpernerQPRow n m)
  | stationarityLower (col : SpernerQPVar n m)
  | stationarityUpper (col : SpernerQPVar n m)
  | priceSign (g : Fin m)
  | slotDualNonnegative (row : SpernerRecordedSlotLPRow n m)
  | slotDualColumn (edge : SpernerRecordedSlotLPEdge n m)
  | slotDualValue
  deriving DecidableEq, Fintype

/-- The signed slack of one weak row; feasibility is `0 ≤ slack`.
Inactive KKT rows give the tautology `0 ≤ 0`. -/
def spernerRecordedSlotQueryRowSlack {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (mu : SpernerQPRow n m → ℚ)
    (u : SpernerRecordedSlotLPRow n m → ℚ) :
    SpernerRecordedSlotQueryRow n m → ℚ
  | .qp row =>
      spernerQPRowValue row y - (spernerQPRhs v rho M₀ row).eval w
  | .kktNonnegative row =>
      if row ∈ T.active then mu row else 0
  | .activeLower row =>
      if row ∈ T.active then
        spernerQPRowValue row y - (spernerQPRhs v rho M₀ row).eval w
      else 0
  | .activeUpper row =>
      if row ∈ T.active then
        (spernerQPRhs v rho M₀ row).eval w - spernerQPRowValue row y
      else 0
  | .stationarityLower col =>
      spernerQPQuadratic lam col * spernerQPVarValue y col +
        spernerQPLinear col -
          ∑ row ∈ T.active, mu row * spernerQPRowCoefficient row col
  | .stationarityUpper col =>
      (∑ row ∈ T.active,
        mu row * spernerQPRowCoefficient row col) -
          (spernerQPQuadratic lam col * spernerQPVarValue y col +
            spernerQPLinear col)
  | .priceSign g =>
      if T.sign g then y.price g else -y.price g
  | .slotDualNonnegative row => u row
  | .slotDualColumn edge =>
      spernerRecordedSlotLPCost v (spernerRationalWeight n rho w)
        y.price eps T.sign edge -
          ∑ row : SpernerRecordedSlotLPRow n m,
            u row * spernerRecordedSlotLPA T.sign row edge
  | .slotDualValue =>
      (∑ row : SpernerRecordedSlotLPRow n m,
        u row * spernerRecordedSlotLPB row) +
          spernerRecordedSlotScore v (spernerRationalWeight n rho w)
            y.price eps T.sign T.slots

/-- The finite row system, with the static slot-assignment condition kept
outside the continuous matrix. -/
def SpernerRecordedSlotQueryRowsHold {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (mu : SpernerQPRow n m → ℚ)
    (u : SpernerRecordedSlotLPRow n m → ℚ) : Prop :=
  ∀ row : SpernerRecordedSlotQueryRow n m,
    0 ≤ spernerRecordedSlotQueryRowSlack T v rho eps lam M₀ w y mu u row

/-- Every field of the manuscript's fixed-template region yields one of
the finite weak rows. -/
theorem SpernerRecordedSlotQueryRegion.rowsHold {n m : ℕ}
    {T : SpernerRecordedSlotQueryTemplate n m}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ} {y : SpernerRationalQPPoint n m}
    {mu : SpernerQPRow n m → ℚ}
    {u : SpernerRecordedSlotLPRow n m → ℚ}
    (h : SpernerRecordedSlotQueryRegion T v rho eps lam M₀ w y mu u) :
    SpernerRecordedSlotQueryRowsHold T v rho eps lam M₀ w y mu u := by
  intro row
  cases row with
  | qp r =>
      exact sub_nonneg.mpr (h.qpFeasible r)
  | kktNonnegative r =>
      by_cases hr : r ∈ T.active
      · simpa [spernerRecordedSlotQueryRowSlack, hr] using
          h.multiplierNonnegative r hr
      · simp [spernerRecordedSlotQueryRowSlack, hr]
  | activeLower r =>
      by_cases hr : r ∈ T.active
      · simp [spernerRecordedSlotQueryRowSlack, hr, h.activeTight r hr]
      · simp [spernerRecordedSlotQueryRowSlack, hr]
  | activeUpper r =>
      by_cases hr : r ∈ T.active
      · simp [spernerRecordedSlotQueryRowSlack, hr, h.activeTight r hr]
      · simp [spernerRecordedSlotQueryRowSlack, hr]
  | stationarityLower col =>
      simp [spernerRecordedSlotQueryRowSlack, h.stationary col]
  | stationarityUpper col =>
      simp [spernerRecordedSlotQueryRowSlack, h.stationary col]
  | priceSign g =>
      have hg := h.slotLP.signCompatible g
      by_cases hs : T.sign g
      · simpa [spernerRecordedSlotQueryRowSlack, hs] using hg
      · simp only [hs, ↓reduceIte] at hg
        simpa [spernerRecordedSlotQueryRowSlack, hs] using
          (neg_nonneg.mpr hg)
  | slotDualNonnegative r =>
      simpa [spernerRecordedSlotQueryRowSlack] using h.slotLP.dualNonnegative r
  | slotDualColumn edge =>
      exact sub_nonneg.mpr (h.slotLP.dualColumns edge)
  | slotDualValue =>
      have hv := h.slotLP.dualValue
      simp only [spernerRecordedSlotQueryRowSlack]
      linarith

/-- Conversely, the finite weak rows and static assignment condition
reconstruct the exact QP KKT and recorded-sign LP witness region. -/
theorem spernerRecordedSlotQueryRegion_of_rows {n m : ℕ}
    {T : SpernerRecordedSlotQueryTemplate n m}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ} {y : SpernerRationalQPPoint n m}
    {mu : SpernerQPRow n m → ℚ}
    {u : SpernerRecordedSlotLPRow n m → ℚ}
    (hstatic : T.slots.FeasibleForSign T.sign)
    (hrows : SpernerRecordedSlotQueryRowsHold
      T v rho eps lam M₀ w y mu u) :
    SpernerRecordedSlotQueryRegion T v rho eps lam M₀ w y mu u := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact sub_nonneg.mp (hrows (.qp r))
  · intro r hr
    simpa [spernerRecordedSlotQueryRowSlack, hr] using
      hrows (.kktNonnegative r)
  · intro r hr
    have hlo := hrows (.activeLower r)
    have hhi := hrows (.activeUpper r)
    simp only [spernerRecordedSlotQueryRowSlack, if_pos hr] at hlo hhi
    exact le_antisymm (sub_nonneg.mp hhi) (sub_nonneg.mp hlo)
  · intro col
    have hlo := hrows (.stationarityLower col)
    have hhi := hrows (.stationarityUpper col)
    simp only [spernerRecordedSlotQueryRowSlack] at hlo hhi
    exact le_antisymm (sub_nonneg.mp hhi) (sub_nonneg.mp hlo)
  · refine ⟨?_, hstatic, ?_, ?_, ?_⟩
    · intro g
      have hg := hrows (.priceSign g)
      by_cases hs : T.sign g
      · simpa [spernerRecordedSlotQueryRowSlack, hs] using hg
      · have hneg : y.price g ≤ 0 := by
          have h := hg
          simpa [spernerRecordedSlotQueryRowSlack, hs] using h
        simpa [hs] using hneg
    · intro r
      simpa [spernerRecordedSlotQueryRowSlack] using
        hrows (.slotDualNonnegative r)
    · intro edge
      exact sub_nonneg.mp (hrows (.slotDualColumn edge))
    · have hv := hrows .slotDualValue
      simp only [spernerRecordedSlotQueryRowSlack] at hv
      linarith

end FairDivision.FE
