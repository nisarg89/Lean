import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotQueryRows
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.ComputationalKKMGramRecovery
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerRationalShiftedLabel

/-!
# A fixed-template common-label region for the FE computational KKM step

A recorded-sign QP/slot-LP template alone does not make the rational label
region affine: shifted fairness flows contain positive parts. We additionally
fix one Boolean branch for every ordered agent pair, as in
`AffineWitnessBranches`. The template also carries the static slot feasibility
proof, so its projected allocation is balanced throughout the region.

`SpernerRecordedSlotCommonQ` is a concrete finite weak-row relation for one
label. The generic Gram-mesh recovery theorem can be specialized to this
relation. Constructing a fully labeled near-coincident point, integerizing
these rows with a polynomial coefficient-height bound, and obtaining an
optimal basic LP solution remain explicit separate obligations. No solver
runtime follows from this mathematical wrapper.

The main theorems compile; a focused axiom audit is staged separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- All discrete data fixed on one closed cell witness region. -/
structure SpernerRecordedSlotCommonTemplate (n m : ℕ) where
  base : SpernerRecordedSlotQueryTemplate n m
  static : base.slots.FeasibleForSign base.sign
  flowBranch : Fin n → Fin n → Bool

/-- The selected integral allocation is balanced independently of the
continuous weight, price, and multiplier variables. -/
def SpernerRecordedSlotCommonTemplate.allocation {n m : ℕ}
    (T : SpernerRecordedSlotCommonTemplate n m) :
    BalancedAllocation n m :=
  ⟨T.base.slots.allocation, T.static.2.2⟩

/-- The already compiled rational capped residual for this fixed allocation. -/
def SpernerRecordedSlotCommonTemplate.residual {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (T : SpernerRecordedSlotCommonTemplate n m) :
    Fin n → Fin n → ℚ :=
  fun i j => rationalFairnessResidual hn hmn v T.allocation i j

/-- Weak branch halfspaces. Equality belongs to either branch, as required
at a positive-part boundary. -/
def SpernerRecordedSlotCommonTemplate.branchConsistent {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (T : SpernerRecordedSlotCommonTemplate n m) : Prop :=
  ∀ i j, i ≠ j →
    if T.flowBranch i j then
      0 ≤ (shiftedFlowArgumentAffine rho gamma delta
        (T.residual hn hmn v) i j).eval w
    else
      (shiftedFlowArgumentAffine rho gamma delta
        (T.residual hn hmn v) i j).eval w ≤ 0

/-- The fixed-branch divergence is an affine form in the query weight. -/
def SpernerRecordedSlotCommonTemplate.divergenceAffine {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ)
    (T : SpernerRecordedSlotCommonTemplate n m)
    (i : Fin n) : RationalAffine n :=
  shiftedDivergenceAffine rho gamma delta (T.residual hn hmn v)
    T.flowBranch i

/-- The label `i` is a weak minimum of the fixed-branch affine divergences.
These are precisely the remaining label rows after the signs are recorded. -/
def SpernerRecordedSlotCommonTemplate.labelRows {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (T : SpernerRecordedSlotCommonTemplate n m)
    (i : Fin n) : Prop :=
  ∀ k : Fin n,
    (T.divergenceAffine hn hmn v rho gamma delta i).eval w ≤
      (T.divergenceAffine hn hmn v rho gamma delta k).eval w

/-- On the weak branch halfspaces, the stored affine divergence agrees
with the exact rational positive-part divergence. -/
theorem SpernerRecordedSlotCommonTemplate.divergenceAffine_sound {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (T : SpernerRecordedSlotCommonTemplate n m)
    (hbranch : T.branchConsistent hn hmn v rho gamma delta w)
    (i : Fin n) :
    (T.divergenceAffine hn hmn v rho gamma delta i).eval w =
      spernerRationalShiftedDivergence hn hmn v rho gamma delta w
        T.allocation i := by
  have hflow (a b : Fin n) :
      (if a = b then 0 else
        max ((shiftedFlowArgumentAffine rho gamma delta
          (T.residual hn hmn v) a b).eval w) 0) =
        spernerRationalShiftedFlow hn hmn v rho gamma delta w
          T.allocation a b := by
    by_cases hab : a = b
    · simp [spernerRationalShiftedFlow, hab]
    · simp [spernerRationalShiftedFlow, hab,
        shiftedFlowArgumentAffine_eval,
        SpernerRecordedSlotCommonTemplate.residual,
        spernerRationalWeight]
  calc
    (T.divergenceAffine hn hmn v rho gamma delta i).eval w =
        (∑ j : Fin n,
          if i = j then 0 else
            max ((shiftedFlowArgumentAffine rho gamma delta
              (T.residual hn hmn v) i j).eval w) 0) -
          (∑ j : Fin n,
            if j = i then 0 else
              max ((shiftedFlowArgumentAffine rho gamma delta
                (T.residual hn hmn v) j i).eval w) 0) :=
      shiftedDivergenceAffine_eval rho gamma delta
        (T.residual hn hmn v) T.flowBranch w hbranch i
    _ = spernerRationalShiftedDivergence hn hmn v rho gamma delta w
          T.allocation i := by
      unfold spernerRationalShiftedDivergence
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        exact hflow i j
      · apply Finset.sum_congr rfl
        intro j _
        exact hflow j i

/-- The affine minimum row is the manuscript's exact rational minimum
on a branch-consistent cell. -/
theorem SpernerRecordedSlotCommonTemplate.labelRows_sound {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (T : SpernerRecordedSlotCommonTemplate n m)
    (i : Fin n)
    (hbranch : T.branchConsistent hn hmn v rho gamma delta w)
    (hlabel : T.labelRows hn hmn v rho gamma delta w i) :
    ∀ k : Fin n,
      spernerRationalShiftedDivergence hn hmn v rho gamma delta w
          T.allocation i ≤
        spernerRationalShiftedDivergence hn hmn v rho gamma delta w
          T.allocation k := by
  intro k
  calc
    spernerRationalShiftedDivergence hn hmn v rho gamma delta w
        T.allocation i =
      (T.divergenceAffine hn hmn v rho gamma delta i).eval w :=
        (T.divergenceAffine_sound hn hmn v rho gamma delta w hbranch i).symm
    _ ≤ (T.divergenceAffine hn hmn v rho gamma delta k).eval w :=
      hlabel k
    _ = spernerRationalShiftedDivergence hn hmn v rho gamma delta w
          T.allocation k :=
      T.divergenceAffine_sound hn hmn v rho gamma delta w hbranch k

/-- The rational continuous coordinates retained for one label. -/
structure SpernerRecordedSlotCommonAux (n m : ℕ) where
  point : SpernerRationalQPPoint n m
  kktMultiplier : SpernerQPRow n m → ℚ
  slotMultiplier : SpernerRecordedSlotLPRow n m → ℚ

/-- The finite-row predicate `Q_i(w,z)` used by computational KKM. The
static slot assignment and positive-part signs are stored in `T`. -/
def SpernerRecordedSlotCommonQ {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (i : Fin n) (w : Fin n → ℚ)
    (z : SpernerRecordedSlotCommonAux n m) : Prop :=
  SpernerRecordedSlotQueryRowsHold (T i).base v rho eps lam M₀
      w z.point z.kktMultiplier z.slotMultiplier ∧
    (T i).branchConsistent hn hmn v rho gamma delta w ∧
    (T i).labelRows hn hmn v rho gamma delta w i

/-- The mathematical meaning of one fixed-template label witness. -/
def SpernerRecordedSlotCommonValid {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (i : Fin n) (T : SpernerRecordedSlotCommonTemplate n m)
    (w : Fin n → ℚ) : Prop :=
  ∃ z : SpernerRecordedSlotCommonAux n m,
    SpernerRecordedSlotQueryRegion T.base v rho eps lam M₀
      w z.point z.kktMultiplier z.slotMultiplier ∧
    T.branchConsistent hn hmn v rho gamma delta w ∧
    T.labelRows hn hmn v rho gamma delta w i

/-- Exact row soundness for the generic common-point recovery interface. -/
theorem spernerRecordedSlotCommonQ_sound {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (i : Fin n) (w : Fin n → ℚ)
    (z : SpernerRecordedSlotCommonAux n m)
    (h : SpernerRecordedSlotCommonQ hn hmn v
      rho eps lam M₀ gamma delta T i w z) :
    SpernerRecordedSlotCommonValid hn hmn v
      rho eps lam M₀ gamma delta i (T i) w := by
  refine ⟨z, ?_, h.2.1, h.2.2⟩
  exact spernerRecordedSlotQueryRegion_of_rows (T i).static h.1

/-- The compiled Gram-mesh zero-gap implication specialized to the concrete
recorded-sign and positive-part branch witness relation. Its near-cell and
integer optimal-basis premises are deliberately still visible. -/
theorem common_point_of_recorded_slot_integer_gram_mesh
    {n m r c : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (B : ℕ) (hentry : ∀ row col, |A row col| ≤ (B : ℤ))
    (a₀ : Fin n → Fin n → ℚ)
    (z₀ : Fin n → SpernerRecordedSlotCommonAux n m)
    (hnear : CommonLabelFeasible
      (SpernerRecordedSlotCommonQ hn hmn v
        rho eps lam M₀ gamma delta T) a₀ z₀
      ((2 * (n : ℚ)) /
        (spernerMeshScale n (gramGapDenominator r B) : ℚ)))
    (xLP : Fin c → ℚ) (j : Fin c)
    (hfeasible : StandardFeasible
      (A.map (Int.castRingHom ℚ)) (fun row => (b row : ℚ)) xLP)
    (hbasic : IsBasicStandardSolution
      (A.map (Int.castRingHom ℚ)) xLP)
    (a : Fin n → Fin n → ℚ)
    (z : Fin n → SpernerRecordedSlotCommonAux n m) (t : ℚ)
    (hlabel : CommonLabelFeasible
      (SpernerRecordedSlotCommonQ hn hmn v
        rho eps lam M₀ gamma delta T) a z t)
    (hminimal : ∀ a' z' t',
      CommonLabelFeasible
        (SpernerRecordedSlotCommonQ hn hmn v
          rho eps lam M₀ gamma delta T) a' z' t' → t ≤ t')
    (ht : t = xLP j) :
    ∃ w : Fin n → ℚ, ∀ i,
      SpernerRecordedSlotCommonValid hn hmn v
        rho eps lam M₀ gamma delta i (T i) w := by
  exact common_point_of_integer_standard_gram_mesh hn
    (SpernerRecordedSlotCommonQ hn hmn v
      rho eps lam M₀ gamma delta T)
    T
    (SpernerRecordedSlotCommonValid hn hmn v
      rho eps lam M₀ gamma delta)
    (spernerRecordedSlotCommonQ_sound hn hmn v
      rho eps lam M₀ gamma delta T)
    A b B hentry a₀ z₀ hnear xLP j hfeasible hbasic
    a z t hlabel hminimal ht

end FairDivision.FE
