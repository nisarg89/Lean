import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotQueryInputHeight

/-!
# Explicit coefficient-extraction target for the FE closed query region

The row slacks are already defined by the fixed QP active set, recorded price
signs, and signed-slot assignment. This module assigns one finite coordinate
type to their continuous variables and defines a concrete rational augmented
matrix by evaluating each row at zero and at its coordinate basis vectors.
There is no query weight or continuous witness in that matrix definition.

`SpernerRecordedSlotQueryAffineIdentity` states the exact linearization still
to prove; `SpernerRecordedSlotQueryPolynomialHeight` is the precise uniform
input-height target for every entry of the augmented matrix. Both are kept as
explicit proof obligations, not asserted results. The input-only denominator
budget from `SpernerRecordedSlotQueryInputHeight` is a separate proved target.
No polynomial-time LP or QP solver is claimed.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every continuous coordinate of the closed query region. -/
inductive SpernerRecordedSlotQueryVar (n m : ℕ) where
  | weight (i : Fin n)
  | qp (col : SpernerQPVar n m)
  | kktMultiplier (row : SpernerQPRow n m)
  | slotMultiplier (row : SpernerRecordedSlotLPRow n m)
  deriving DecidableEq, Fintype

/-- Decode a vector of continuous coordinates into the existing point and
multiplier structures. -/
def spernerRecordedSlotQueryState {n m : ℕ}
    (x : SpernerRecordedSlotQueryVar n m → ℚ) :
    (Fin n → ℚ) × SpernerRationalQPPoint n m ×
      (SpernerQPRow n m → ℚ) ×
        (SpernerRecordedSlotLPRow n m → ℚ) :=
  (fun i => x (.weight i),
    ⟨(fun i => x (.qp (.xi i))),
      (fun g => x (.qp (.price g))),
      (fun i => x (.qp (.positiveXi i)))⟩,
    (fun row => x (.kktMultiplier row)),
    (fun row => x (.slotMultiplier row)))

/-- The value of one row on a flattened continuous vector. -/
def spernerRecordedSlotQueryRowAt {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (row : SpernerRecordedSlotQueryRow n m)
    (x : SpernerRecordedSlotQueryVar n m → ℚ) : ℚ :=
  let z := spernerRecordedSlotQueryState x
  spernerRecordedSlotQueryRowSlack T v rho eps lam M₀
    z.1 z.2.1 z.2.2.1 z.2.2.2 row

/-- The constant term of a fixed affine row. -/
def spernerRecordedSlotQueryConstant {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (row : SpernerRecordedSlotQueryRow n m) : ℚ :=
  spernerRecordedSlotQueryRowAt T v rho eps lam M₀ row (fun _ => 0)

/-- The coefficient of one coordinate, recovered by one basis evaluation.
Its arguments contain only the fixed instance and the discrete template. -/
def spernerRecordedSlotQueryCoefficient {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (row : SpernerRecordedSlotQueryRow n m)
    (col : SpernerRecordedSlotQueryVar n m) : ℚ :=
  spernerRecordedSlotQueryRowAt T v rho eps lam M₀ row
      (fun j => if j = col then 1 else 0) -
    spernerRecordedSlotQueryConstant T v rho eps lam M₀ row

/-- One augmented matrix contains every coefficient and the constant term.
Mathlib's `Matrix.den` can later clear this finite matrix uniformly. -/
def spernerRecordedSlotQueryAugmented {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ) :
    Matrix (SpernerRecordedSlotQueryRow n m)
      (Option (SpernerRecordedSlotQueryVar n m)) ℚ :=
  fun row col => match col with
    | none => spernerRecordedSlotQueryConstant T v rho eps lam M₀ row
    | some j => spernerRecordedSlotQueryCoefficient T v rho eps lam M₀ row j

/-- The exact affine-identity obligation for the basis-extracted matrix.
This is a semantic obligation, not a theorem supplied by definition. -/
def SpernerRecordedSlotQueryAffineIdentity {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ) : Prop :=
  ∀ (row : SpernerRecordedSlotQueryRow n m)
    (x : SpernerRecordedSlotQueryVar n m → ℚ),
    spernerRecordedSlotQueryRowAt T v rho eps lam M₀ row x =
      spernerRecordedSlotQueryConstant T v rho eps lam M₀ row +
        ∑ col : SpernerRecordedSlotQueryVar n m,
          spernerRecordedSlotQueryCoefficient T v rho eps lam M₀
            row col * x col

/-- A coarse polynomial target for row evaluation at zero and one basis
vector. Its sufficiency is a separate row-by-row proof obligation. -/
def spernerRecordedSlotQueryEvalBudget {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  64 * (n + 1) * (m + 1) *
    (1 + Nat.size n + Nat.size m + rationalTableInputBits v +
      spernerRecordedQueryParameterBits rho eps lam M₀ gamma delta)

/-- The augmented-matrix coefficient budget is four evaluation budgets plus
one bit for the final difference. It is polynomial in the fixed instance
length and independent of the query coordinates. -/
def spernerRecordedSlotQueryBitBudget {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  1 + 4 * spernerRecordedSlotQueryEvalBudget
    v rho eps lam M₀ gamma delta

/-- Exact uniform coefficient-height target. All quantifiers over template
choices are explicit, so a proof cannot hide query-dependent coefficients.
The positive-part branch rows additionally need the `RationalAffine`
coefficient bound from `SpernerRecordedSlotCommonLabel`. -/
def SpernerRecordedSlotQueryPolynomialHeight {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : Prop :=
  ∀ (T : SpernerRecordedSlotQueryTemplate n m)
    (row : SpernerRecordedSlotQueryRow n m)
    (col : Option (SpernerRecordedSlotQueryVar n m)),
    sparseRatBits
      (spernerRecordedSlotQueryAugmented T v rho eps lam M₀ row col) ≤
      spernerRecordedSlotQueryBitBudget
        v rho eps lam M₀ gamma delta


/-- The parallel input-height target for the already explicit
`RationalAffine` positive-part and minimum-label rows. It quantifies over
all fixed balanced slot templates but not over any query weight or witness. -/
def SpernerRecordedSlotBranchPolynomialHeight {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : Prop :=
  ∀ (T : SpernerRecordedSlotCommonTemplate n m)
    (i j k : Fin n),
    sparseRatBits
        (shiftedFlowArgumentAffine rho gamma delta
          (T.residual hn hmn v) i j).constant ≤
      spernerRecordedSlotQueryBitBudget
        v rho eps lam M₀ gamma delta ∧
    sparseRatBits
        ((shiftedFlowArgumentAffine rho gamma delta
          (T.residual hn hmn v) i j).coefficient k) ≤
      spernerRecordedSlotQueryBitBudget
        v rho eps lam M₀ gamma delta ∧
    sparseRatBits
        (T.divergenceAffine hn hmn v rho gamma delta i).constant ≤
      spernerRecordedSlotQueryBitBudget
        v rho eps lam M₀ gamma delta ∧
    sparseRatBits
        ((T.divergenceAffine hn hmn v rho gamma delta i).coefficient k) ≤
      spernerRecordedSlotQueryBitBudget
        v rho eps lam M₀ gamma delta

end FairDivision.FE
