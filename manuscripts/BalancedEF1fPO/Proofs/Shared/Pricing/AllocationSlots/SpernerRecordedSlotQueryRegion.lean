import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPUnconditionalWitness
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTExistence
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTSound
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerRationalLabelQuery

/-!
# A closed recorded-sign QP/flow witness region at one query

Fixing the QP active rows, the item's price signs, and the integral signed-slot
assignment leaves only rational continuous variables: the query weight, QP
point and multipliers, and slot-LP row multipliers. The fields of `Region` are
the manuscript's finite affine equalities and weak inequalities. In particular,
the sign rows remain weak when a negative price reaches zero.

The pointwise existence theorem chooses this discrete template at the query
from the rational KKT certificate and the unconditional integral-flow/LP-dual
witness. It is meant to supply the query-independent `Q i w z` region and
finite `Aux` witness data in `common_point_of_integer_standard_gram_mesh`:
the subsequent cell lemma must keep one template at each selected vertex and
solve those rational row systems at one common weight. Pointwise existence
alone does not assert that common witness or an FP solver.

The main theorems compile; a focused axiom audit is staged separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The discrete data held fixed as the weight and price vary in a cell. -/
structure SpernerRecordedSlotQueryTemplate (n m : ℕ) where
  active : Finset (SpernerQPRow n m)
  sign : Fin m → Bool
  slots : SpernerSignedSlotAssignment n m

/-- For fixed discrete data, these are finite affine rational rows in
`w`, `y`, `mu`, and `u`. The final field includes the weak recorded-sign
halfspaces and the rational slot-LP dual rows. -/
structure SpernerRecordedSlotQueryRegion {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (mu : SpernerQPRow n m → ℚ)
    (u : SpernerRecordedSlotLPRow n m → ℚ) : Prop where
  qpFeasible : SpernerQPMatrixFeasible v rho M₀ w y
  multiplierNonnegative : ∀ row ∈ T.active, 0 ≤ mu row
  activeTight : ∀ row ∈ T.active,
    spernerQPRowValue row y = (spernerQPRhs v rho M₀ row).eval w
  stationary : ∀ col : SpernerQPVar n m,
    spernerQPQuadratic lam col * spernerQPVarValue y col +
      spernerQPLinear col =
        ∑ row ∈ T.active,
          mu row * spernerQPRowCoefficient row col
  slotLP : SpernerRecordedSlotLPWitnessRegion v eps T.sign T.slots
    (spernerRationalWeight n rho w) y.price u

/-- Reconstruct the exact rational QP KKT certificate from the displayed
affine rows; the fixed active set is part of the template. -/
def SpernerRecordedSlotQueryRegion.toKKT {n m : ℕ}
    {T : SpernerRecordedSlotQueryTemplate n m}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ} {y : SpernerRationalQPPoint n m}
    {mu : SpernerQPRow n m → ℚ}
    {u : SpernerRecordedSlotLPRow n m → ℚ}
    (h : SpernerRecordedSlotQueryRegion T v rho eps lam M₀ w y mu u) :
    SpernerRationalQPKKT v rho M₀ lam w y :=
  { active := T.active
    multiplier := mu
    feasible := h.qpFeasible
    multiplier_nonneg := h.multiplierNonnegative
    tight := h.activeTight
    stationary := h.stationary }

/-- The fixed-sign LP rows certify the manuscript's balanced-score maximum
at every point of this same weak closed region, including zero-price ties. -/
theorem SpernerRecordedSlotQueryRegion.scoreMax {n m : ℕ}
    {T : SpernerRecordedSlotQueryTemplate n m}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ} {y : SpernerRationalQPPoint n m}
    {mu : SpernerQPRow n m → ℚ}
    {u : SpernerRecordedSlotLPRow n m → ℚ}
    (h : SpernerRecordedSlotQueryRegion T v rho eps lam M₀ w y mu u)
    (heps : 0 ≤ eps) :
    IsScoreMax (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ))
      (fun g => (y.price g : ℝ)) (eps : ℝ)
      T.slots.allocation :=
  spernerRecordedSlotLPWitness_scoreMax v eps heps T.sign T.slots
    (spernerRationalWeight n rho w) y.price u h.slotLP

/-- At the original query, where the stored sign agrees with the deterministic
tie rule, the region reconstructs the existing exact rational label-query
record. This conversion is deliberately restricted to the original query:
after a negative recorded price reaches zero, the fixed-sign region remains
valid even though the deterministic tie rule may change. -/
def SpernerRecordedSlotQueryRegion.toLabelQueryOfCanonical {n m : ℕ}
    {T : SpernerRecordedSlotQueryTemplate n m}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ} {y : SpernerRationalQPPoint n m}
    {mu : SpernerQPRow n m → ℚ}
    {u : SpernerRecordedSlotLPRow n m → ℚ}
    (h : SpernerRecordedSlotQueryRegion T v rho eps lam M₀ w y mu u)
    (hlam : 0 ≤ lam)
    (hcanonical : T.sign = spernerPriceSign y.price) :
    SpernerRationalLabelQuery v rho eps lam M₀ w := by
  have hslots : T.slots.Feasible y.price := by
    simpa [SpernerSignedSlotAssignment.Feasible,
      SpernerSignedSlotAssignment.FeasibleForSign, hcanonical] using
      h.slotLP.assignmentFeasible
  have hmax : ∀ U : SpernerSignedSlotAssignment n m,
      U.Feasible y.price →
        spernerSignedSlotScore v (spernerRationalWeight n rho w)
          y.price eps U ≤
        spernerSignedSlotScore v (spernerRationalWeight n rho w)
          y.price eps T.slots := by
    intro U hU
    have hUrecorded : U.FeasibleForSign T.sign := by
      simpa [SpernerSignedSlotAssignment.Feasible,
        SpernerSignedSlotAssignment.FeasibleForSign, hcanonical] using hU
    have hbound := spernerRecordedSlotLPWitness_integralMax
      v eps T.sign T.slots (spernerRationalWeight n rho w)
      y.price u h.slotLP U hUrecorded
    rw [spernerRecordedSlotScore_eq_pointwise
        v (spernerRationalWeight n rho w) y.price eps
          T.sign h.slotLP.signCompatible U,
      spernerRecordedSlotScore_eq_pointwise
        v (spernerRationalWeight n rho w) y.price eps
          T.sign h.slotLP.signCompatible T.slots] at hbound
    exact hbound
  exact
    { dual := y
      dualOptimal := SpernerRationalQPKKT.optimal_rational
        v rho M₀ lam w y hlam h.toKKT
      slots := T.slots
      slotsFeasible := hslots
      slotsMax := hmax }

/-- At one rational query, an already selected QP KKT certificate and the
unconditional signed-slot LP theorem select one nonempty closed template.
The sign is canonical only at this initial query; the region itself keeps
that sign fixed and allows the price to reach zero later. -/
theorem exists_spernerRecordedSlotQueryRegion_of_kkt {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (heps : 0 ≤ eps)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y) :
    ∃ (T : SpernerRecordedSlotQueryTemplate n m)
        (u : SpernerRecordedSlotLPRow n m → ℚ),
      T.active = cert.active ∧
      T.sign = spernerPriceSign y.price ∧
      SpernerRecordedSlotQueryRegion T v rho eps lam M₀ w y
        cert.multiplier u ∧
      IsScoreMax (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ))
        (fun g => (y.price g : ℝ)) (eps : ℝ)
        T.slots.allocation := by
  let sign := spernerPriceSign y.price
  have hsign : SpernerRecordedSignCompatible sign y.price :=
    spernerPriceSign_compatible y.price
  obtain ⟨S, u, hslot, hscore⟩ :=
    exists_spernerRecordedSlotLPWitness_and_scoreMax
      hn v eps heps sign (spernerRationalWeight n rho w) y.price hsign
  refine ⟨⟨cert.active, sign, S⟩, u, rfl, rfl, ?_, hscore⟩
  exact
    { qpFeasible := cert.feasible
      multiplierNonnegative := cert.multiplier_nonneg
      activeTight := cert.tight
      stationary := cert.stationary
      slotLP := hslot }

/-- The manuscript radius `M₀=4V+1` has a pointwise closed witness region
whenever the weighted item values obey the already proved midpoint bound. -/
theorem exists_spernerRecordedSlotQueryRegion_at_manuscript_radius
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (rho eps lam : ℚ)
    (heps : 0 ≤ eps) (w : Fin n → ℚ) (V : ℚ)
    (hV : 0 ≤ V) (hlam : 0 ≤ lam)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V) :
    ∃ (y : SpernerRationalQPPoint n m)
        (cert : SpernerRationalQPKKT v rho (4 * V + 1) lam w y)
        (T : SpernerRecordedSlotQueryTemplate n m)
        (u : SpernerRecordedSlotLPRow n m → ℚ),
      T.active = cert.active ∧
      T.sign = spernerPriceSign y.price ∧
      SpernerRecordedSlotQueryRegion T v rho eps lam (4 * V + 1) w y
        cert.multiplier u ∧
      IsScoreMax (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ))
        (fun g => (y.price g : ℝ)) (eps : ℝ)
        T.slots.allocation := by
  obtain ⟨⟨y, cert⟩⟩ :=
    exists_spernerRationalQPKKT_at_manuscript_radius
      v rho lam w V hV hlam hweighted
  obtain ⟨T, u, hactive, hsign, hregion, hscore⟩ :=
    exists_spernerRecordedSlotQueryRegion_of_kkt
      hn v rho eps lam (4 * V + 1) heps w y cert
  exact ⟨y, cert, T, u, hactive, hsign, hregion, hscore⟩

end FairDivision.FE
