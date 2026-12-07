import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotAffineExpansion

/-!
# Affine identity for the fixed recorded-slot query rows

Each discrete active set, price sign, and signed-slot assignment is frozen.
The helper lemmas expose every QP coordinate, weight form, KKT multiplier,
and signed-slot score as a finite affine function of the flattened continuous
coordinate vector. The final theorem identifies the row with its zero/basis
augmented-matrix expansion.

 No input-height or
runtime theorem follows from this affine identity alone.
-/

set_option autoImplicit false

namespace FairDivision.FE

private abbrev QueryVar (n m : ℕ) := SpernerRecordedSlotQueryVar n m

private theorem affine_weight {n m : ℕ} (rho : ℚ) (i : Fin n) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        spernerRationalWeight n rho (fun j => x (.weight j)) i) := by
  change IsFiniteRationalAffine
    (fun x : QueryVar n m → ℚ =>
      rho + (1 - (n : ℚ) * rho) * x (.weight i))
  exact finiteRationalAffine_add
    (finiteRationalAffine_const rho)
    (finiteRationalAffine_smul (1 - (n : ℚ) * rho)
      (finiteRationalAffine_coord (α := QueryVar n m) (.weight i)))

private theorem affine_qpValue {n m : ℕ} (col : SpernerQPVar n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        spernerQPVarValue (spernerRecordedSlotQueryState x).2.1 col) := by
  cases col with
  | xi i =>
      simpa [spernerRecordedSlotQueryState, spernerQPVarValue] using
        (finiteRationalAffine_coord
          (α := QueryVar n m) (.qp (.xi i)))
  | price g =>
      simpa [spernerRecordedSlotQueryState, spernerQPVarValue] using
        (finiteRationalAffine_coord
          (α := QueryVar n m) (.qp (.price g)))
  | positiveXi i =>
      simpa [spernerRecordedSlotQueryState, spernerQPVarValue] using
        (finiteRationalAffine_coord
          (α := QueryVar n m) (.qp (.positiveXi i)))

private theorem affine_kktMultiplier {n m : ℕ}
    (row : SpernerQPRow n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ => x (.kktMultiplier row)) :=
  finiteRationalAffine_coord _

private theorem affine_slotMultiplier {n m : ℕ}
    (row : SpernerRecordedSlotLPRow n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ => x (.slotMultiplier row)) :=
  finiteRationalAffine_coord _

private theorem affine_qpRowValue {n m : ℕ}
    (row : SpernerQPRow n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        spernerQPRowValue row (spernerRecordedSlotQueryState x).2.1) := by
  have hsum : IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        ∑ col : SpernerQPVar n m,
          spernerQPRowCoefficient row col *
            spernerQPVarValue (spernerRecordedSlotQueryState x).2.1 col) := by
    apply finiteRationalAffine_sum Finset.univ
      (fun col (x : QueryVar n m → ℚ) => spernerQPRowCoefficient row col *
        spernerQPVarValue (spernerRecordedSlotQueryState x).2.1 col)
    intro col _
    exact finiteRationalAffine_smul _ (affine_qpValue col)
  convert hsum using 1
  funext x
  exact spernerQPRowValue_eq_matrix row
    (spernerRecordedSlotQueryState x).2.1

private theorem affine_qpRhs {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (row : SpernerQPRow n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        (spernerQPRhs v rho M₀ row).eval
          (fun i => x (.weight i))) := by
  let a := spernerQPRhs v rho M₀ row
  change IsFiniteRationalAffine
    (fun x : QueryVar n m → ℚ =>
      a.constant + ∑ i : Fin n, a.coefficient i * x (.weight i))
  apply finiteRationalAffine_add
    (finiteRationalAffine_const a.constant)
  apply finiteRationalAffine_sum Finset.univ
    (fun i (x : QueryVar n m → ℚ) => a.coefficient i * x (.weight i))
  intro i _
  exact finiteRationalAffine_smul _
    (finiteRationalAffine_coord (α := QueryVar n m) (.weight i))

private theorem affine_kktSum {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (col : SpernerQPVar n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        ∑ row ∈ T.active,
          x (.kktMultiplier row) * spernerQPRowCoefficient row col) := by
  apply finiteRationalAffine_sum T.active
    (fun row (x : QueryVar n m → ℚ) =>
      x (.kktMultiplier row) * spernerQPRowCoefficient row col)
  intro row _
  convert finiteRationalAffine_smul
    (spernerQPRowCoefficient row col) (affine_kktMultiplier row) using 1
  funext x
  ring

private theorem affine_signedMagnitude {n m : ℕ}
    (sign : Fin m → Bool) (g : Fin m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        spernerRecordedSignedMagnitude sign
          (fun h => x (.qp (.price h))) g) := by
  cases hs : sign g with
  | false =>
      simpa [spernerRecordedSignedMagnitude, hs] using
        (finiteRationalAffine_neg
          (finiteRationalAffine_coord
            (α := QueryVar n m) (.qp (.price g))))
  | true =>
      simpa [spernerRecordedSignedMagnitude, hs] using
        (finiteRationalAffine_coord
          (α := QueryVar n m) (.qp (.price g)))

private theorem affine_arcScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool)
    (edge : SpernerRecordedSlotLPEdge n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        spernerRecordedItemSlotArcScore v
          (spernerRationalWeight n rho (fun i => x (.weight i)))
          (fun g => x (.qp (.price g))) eps sign edge.1 edge.2) := by
  unfold spernerRecordedItemSlotArcScore
  apply finiteRationalAffine_add
  · convert finiteRationalAffine_smul
      (v edge.2.1 edge.1) (affine_weight (m := m) rho edge.2.1) using 1
    funext x
    ring
  · exact finiteRationalAffine_smul
      (eps * (((m / n + 1 : ℕ) : ℚ) - (edge.2.2.2.val : ℚ)))
      (affine_signedMagnitude sign edge.1)

private theorem affine_slotCost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool)
    (edge : SpernerRecordedSlotLPEdge n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        spernerRecordedSlotLPCost v
          (spernerRationalWeight n rho (fun i => x (.weight i)))
          (fun g => x (.qp (.price g))) eps sign edge) := by
  simpa [spernerRecordedSlotLPCost] using
    finiteRationalAffine_neg (affine_arcScore v rho eps sign edge)

private theorem affine_slotScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        spernerRecordedSlotScore v
          (spernerRationalWeight n rho (fun i => x (.weight i)))
          (fun g => x (.qp (.price g))) eps sign S) := by
  change IsFiniteRationalAffine
    (fun x : QueryVar n m → ℚ =>
      ∑ g : Fin m,
        spernerRecordedItemSlotArcScore v
          (spernerRationalWeight n rho (fun i => x (.weight i)))
          (fun h => x (.qp (.price h))) eps sign g (S.slot g))
  apply finiteRationalAffine_sum Finset.univ
    (fun g (x : QueryVar n m → ℚ) => spernerRecordedItemSlotArcScore v
      (spernerRationalWeight n rho (fun i => x (.weight i)))
      (fun h => x (.qp (.price h))) eps sign g (S.slot g))
  intro g _
  exact affine_arcScore v rho eps sign (g, S.slot g)

private theorem affine_slotDualSum {n m : ℕ}
    (sign : Fin m → Bool)
    (edge : SpernerRecordedSlotLPEdge n m) :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        ∑ row : SpernerRecordedSlotLPRow n m,
          x (.slotMultiplier row) *
            spernerRecordedSlotLPA sign row edge) := by
  apply finiteRationalAffine_sum Finset.univ
    (fun row (x : QueryVar n m → ℚ) => x (.slotMultiplier row) *
      spernerRecordedSlotLPA sign row edge)
  intro row _
  convert finiteRationalAffine_smul
    (spernerRecordedSlotLPA sign row edge)
    (affine_slotMultiplier row) using 1
  funext x
  ring

private theorem affine_slotDualValue {n m : ℕ} :
    IsFiniteRationalAffine
      (fun x : QueryVar n m → ℚ =>
        ∑ row : SpernerRecordedSlotLPRow n m,
          x (.slotMultiplier row) * spernerRecordedSlotLPB row) := by
  apply finiteRationalAffine_sum Finset.univ
    (fun row (x : QueryVar n m → ℚ) => x (.slotMultiplier row) * spernerRecordedSlotLPB row)
  intro row _
  convert finiteRationalAffine_smul
    (spernerRecordedSlotLPB row)
    (affine_slotMultiplier row) using 1
  funext x
  ring

/-- Every fixed-template row is affine in the continuous coordinates. -/
theorem spernerRecordedSlotQueryRow_finiteAffine {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (row : SpernerRecordedSlotQueryRow n m) :
    IsFiniteRationalAffine
      (spernerRecordedSlotQueryRowAt T v rho eps lam M₀ row) := by
  change IsFiniteRationalAffine
    (fun x : QueryVar n m → ℚ =>
      spernerRecordedSlotQueryRowAt T v rho eps lam M₀ row x)
  dsimp only [spernerRecordedSlotQueryRowAt]
  cases row with
  | qp r =>
      change IsFiniteRationalAffine
        (fun x : QueryVar n m → ℚ =>
          spernerQPRowValue r (spernerRecordedSlotQueryState x).2.1 -
            (spernerQPRhs v rho M₀ r).eval (fun i => x (.weight i)))
      exact finiteRationalAffine_sub
        (affine_qpRowValue r) (affine_qpRhs v rho M₀ r)
  | kktNonnegative r =>
      by_cases hr : r ∈ T.active
      · simpa [spernerRecordedSlotQueryRowAt,
          spernerRecordedSlotQueryRowSlack,
          spernerRecordedSlotQueryState, hr] using
          (affine_kktMultiplier r)
      · simpa [spernerRecordedSlotQueryRowAt,
          spernerRecordedSlotQueryRowSlack, spernerRecordedSlotQueryState, hr] using
          (finiteRationalAffine_const (α := QueryVar n m) 0)
  | activeLower r =>
      by_cases hr : r ∈ T.active
      · simpa [spernerRecordedSlotQueryRowAt,
          spernerRecordedSlotQueryRowSlack, spernerRecordedSlotQueryState, hr] using
          (finiteRationalAffine_sub
            (affine_qpRowValue r) (affine_qpRhs v rho M₀ r))
      · simpa [spernerRecordedSlotQueryRowAt,
          spernerRecordedSlotQueryRowSlack, spernerRecordedSlotQueryState, hr] using
          (finiteRationalAffine_const (α := QueryVar n m) 0)
  | activeUpper r =>
      by_cases hr : r ∈ T.active
      · simpa [spernerRecordedSlotQueryRowAt,
          spernerRecordedSlotQueryRowSlack, spernerRecordedSlotQueryState, hr] using
          (finiteRationalAffine_sub
            (affine_qpRhs v rho M₀ r) (affine_qpRowValue r))
      · simpa [spernerRecordedSlotQueryRowAt,
          spernerRecordedSlotQueryRowSlack, spernerRecordedSlotQueryState, hr] using
          (finiteRationalAffine_const (α := QueryVar n m) 0)
  | stationarityLower col =>
      simpa [spernerRecordedSlotQueryRowAt,
        spernerRecordedSlotQueryRowSlack,
        spernerRecordedSlotQueryState] using
        (finiteRationalAffine_sub
          (finiteRationalAffine_add
            (finiteRationalAffine_smul
              (spernerQPQuadratic lam col) (affine_qpValue col))
            (finiteRationalAffine_const (α := QueryVar n m)
              (spernerQPLinear col)))
          (affine_kktSum T col))
  | stationarityUpper col =>
      simpa [spernerRecordedSlotQueryRowAt,
        spernerRecordedSlotQueryRowSlack,
        spernerRecordedSlotQueryState] using
        (finiteRationalAffine_sub (affine_kktSum T col)
          (finiteRationalAffine_add
            (finiteRationalAffine_smul
              (spernerQPQuadratic lam col) (affine_qpValue col))
            (finiteRationalAffine_const (α := QueryVar n m)
              (spernerQPLinear col))))
  | priceSign g =>
      cases hs : T.sign g with
      | false =>
          simpa [spernerRecordedSlotQueryRowAt,
            spernerRecordedSlotQueryRowSlack,
            spernerRecordedSlotQueryState, spernerQPVarValue, hs] using
            (finiteRationalAffine_neg (affine_qpValue (.price g)))
      | true =>
          simpa [spernerRecordedSlotQueryRowAt,
            spernerRecordedSlotQueryRowSlack,
            spernerRecordedSlotQueryState, spernerQPVarValue, hs] using
            (affine_qpValue (.price g))
  | slotDualNonnegative r =>
      simpa [spernerRecordedSlotQueryRowAt,
        spernerRecordedSlotQueryRowSlack,
        spernerRecordedSlotQueryState] using
        (affine_slotMultiplier r)
  | slotDualColumn edge =>
      simpa [spernerRecordedSlotQueryRowAt,
        spernerRecordedSlotQueryRowSlack,
        spernerRecordedSlotQueryState] using
        (finiteRationalAffine_sub
          (affine_slotCost v rho eps T.sign edge)
          (affine_slotDualSum T.sign edge))
  | slotDualValue =>
      simpa [spernerRecordedSlotQueryRowAt,
        spernerRecordedSlotQueryRowSlack,
        spernerRecordedSlotQueryState] using
        (finiteRationalAffine_add
          (affine_slotDualValue (n := n) (m := m))
          (affine_slotScore v rho eps T.sign T.slots))

/-- Exact identity between every fixed-template weak row and the concrete
augmented matrix obtained by evaluating at zero and the coordinate basis. -/
theorem spernerRecordedSlotQuery_affineIdentity {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ) :
    SpernerRecordedSlotQueryAffineIdentity T v rho eps lam M₀ := by
  intro row x
  have h := finiteRationalAffine_basis_expansion
    (spernerRecordedSlotQueryRow_finiteAffine T v rho eps lam M₀ row) x
  have hBasis (j : QueryVar n m) : finiteRationalBasis j =
      (fun i : QueryVar n m => if i = j then (1 : ℚ) else 0) := rfl
  simp_rw [hBasis] at h
  simpa only [spernerRecordedSlotQueryConstant,
    spernerRecordedSlotQueryCoefficient] using h

end FairDivision.FE
