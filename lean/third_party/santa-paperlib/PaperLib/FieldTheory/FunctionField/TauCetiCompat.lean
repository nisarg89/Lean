/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.FieldTheory.FunctionField.AffineModel.Place

/-! Selected lemmas from TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0,
adapted for 1f9b4414105d86e487a4ac4c3d3397076a44d0d2. -/
public section

open Polynomial

namespace TauCeti.AlgebraicGeometry.WeilDivisor
variable {X : Type*}

/-- An effective divisor has nonnegative coefficients. -/
lemma coeff_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) (x : X) : 0 ≤ coeff D x :=
  hD x

/-- The divisor of a single point is effective. -/
@[simp]
lemma ofPoint_nonneg (x : X) : 0 ≤ ofPoint x :=
  by
    rw [← one_zsmul (ofPoint x), ← single_eq_zsmul_ofPoint]
    exact Finsupp.single_nonneg.2 zero_le_one

end TauCeti.AlgebraicGeometry.WeilDivisor

namespace TauCeti.Place
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- **Polynomials in a regular element are regular**: if `a` is regular at `P` and equals the image
of `X` under a `k`-algebra structure of `k[X]` on `F`, then the image of every polynomial is
regular at `P`. -/
theorem algebraMap_polynomial_mem_integers [Algebra (Polynomial k) F]
    [IsScalarTower k (Polynomial k) F] {a : F} (ha : a ∈ P.integers)
    (haX : a = algebraMap (Polynomial k) F Polynomial.X) (r : Polynomial k) :
    algebraMap (Polynomial k) F r ∈ P.integers := by
  have h : algebraMap (Polynomial k) F r = Polynomial.aeval a r := by
    rw [haX, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [h]
  exact P.adjoin_le_integers_iff.mpr ha _ (Polynomial.aeval_mem_adjoin_singleton k a)

/-- Evaluating a polynomial over `k` commutes with the inclusion of the valuation ring. -/
@[simp, norm_cast]
theorem coe_aeval_integers (p : Polynomial k) (y : P.integers) :
    ((Polynomial.aeval y p : P.integers) : F) = Polynomial.aeval (y : F) p := by
  rw [← ValuationSubring.algebraMap_apply, ← Polynomial.aeval_algebraMap_apply,
    ValuationSubring.algebraMap_apply]

/-- Evaluating a polynomial over `k` commutes with evaluation at a place. The low simp priority
lets `TauCeti.Place.residue_aeval_of_residue_eq_zero` fire first when it applies. -/
@[simp low]
theorem residue_aeval (p : Polynomial k) (y : P.integers) :
    IsLocalRing.residue P.integers (Polynomial.aeval y p) =
      Polynomial.aeval (IsLocalRing.residue P.integers y) p := by
  rw [← IsLocalRing.ResidueField.algebraMap_eq, Polynomial.aeval_algebraMap_apply]

/-- The function `x` has no pole at the finite place of an irreducible polynomial. -/
theorem X_mem_integers_adicOfIrreducible {q : k[X]} (hq : Irreducible q) :
    (RatFunc.X : RatFunc k) ∈ (adicOfIrreducible hq).integers := by
  by_contra h
  exact adicOfIrreducible_ne_infty hq (X_notMem_integers_iff_eq_infty.mp h)

/-- The value of the function `t` at the place `t = a` is `a`. -/
@[simp]
theorem residue_X_adicOfIrreducible_X_sub_C (a : k) :
    IsLocalRing.residue (adicOfIrreducible (irreducible_X_sub_C a)).integers
        ⟨RatFunc.X, X_mem_integers_adicOfIrreducible _⟩ =
      algebraMap k (adicOfIrreducible (irreducible_X_sub_C a)).ResidueField a := by
  rw [IsScalarTower.algebraMap_apply k (adicOfIrreducible (irreducible_X_sub_C a)).integers,
    IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    residue_adicOfIrreducible_eq_zero_iff]
  have h : ((⟨RatFunc.X, X_mem_integers_adicOfIrreducible _⟩ -
      algebraMap k (adicOfIrreducible (irreducible_X_sub_C a)).integers a :
        (adicOfIrreducible (irreducible_X_sub_C a)).integers) : RatFunc k) =
      algebraMap k[X] (RatFunc k) (X - C a) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h, RatFunc.num_algebraMap]

end TauCeti.Place
