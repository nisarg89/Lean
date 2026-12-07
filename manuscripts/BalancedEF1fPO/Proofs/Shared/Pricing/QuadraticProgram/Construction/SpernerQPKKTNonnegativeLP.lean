import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTNonnegativeLP
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix

/-!
# The concrete FE selected-price KKT system as a rational LP

A feasible Lax vector decodes into the manuscript's exact rational KKT
certificate for the selected-price QP. Conversely, an existing certificate
canonically splits into a feasible LP point. This is a mathematical adapter;
computable row/column numbering and bit-time bounds are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- A fixed active-set LP for the concrete FE QP. Its sole purpose is to
find an exact rational KKT witness; its objective is zero. -/
def spernerQPKKTNonnegativeLP {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ)
    (active : Finset (SpernerQPRow n m))
    (rows : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active ≃ Fin r)
    (vars : FiniteKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active ≃ Fin s) :
    Program ℚ r s :=
  finiteKKTNonnegativeLP active rows vars
    (spernerQPQuadratic lam) spernerQPLinear
    spernerQPRowCoefficient
    (fun row => (spernerQPRhs v rho M₀ row).eval w)

/-- Decode any feasible LP vector into a concrete, exact rational QP KKT
certificate with the same fixed active set. -/
noncomputable def spernerQPKKTNonnegativeLP_decode {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ)
    (active : Finset (SpernerQPRow n m))
    (rows : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active ≃ Fin r)
    (vars : FiniteKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active ≃ Fin s)
    (x : Fin s → ℚ)
    (hx : PrimalFeasible
      (spernerQPKKTNonnegativeLP v rho M₀ lam w active rows vars) x) :
    Σ y : SpernerRationalQPPoint n m,
      SpernerRationalQPKKT v rho M₀ lam w y := by
  classical
  let z : FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active → ℚ :=
    finiteKKTUnsplitPoint active (LaxFiniteLP.fromFin vars x)
  have hweak : FiniteKKTWeakSystem (RingHom.id ℚ)
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      active z :=
    finiteKKTNonnegativeLP_decode active rows vars
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      x hx
  obtain ⟨hprimal, hmu, hstat, htight⟩ :=
    (finiteKKTWeakSystem_iff (RingHom.id ℚ)
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      active z).mp hweak
  let y : SpernerRationalQPPoint n m :=
    ⟨(fun i => z (.inl (.xi i))),
      (fun g => z (.inl (.price g))),
      (fun i => z (.inl (.positiveXi i)))⟩
  have hvalue (col : SpernerQPVar n m) :
      spernerQPVarValue y col = z (.inl col) := by
    cases col <;> rfl
  let multiplier : SpernerQPRow n m → ℚ :=
    fun row => if h : row ∈ active then z (.inr ⟨row, h⟩) else 0
  refine ⟨y, {
    active := active
    multiplier := multiplier
    feasible := ?_
    multiplier_nonneg := ?_
    tight := ?_
    stationary := ?_
  }⟩
  · intro row
    rw [spernerQPRowValue_eq_matrix]
    simpa only [hvalue, RingHom.id_apply] using hprimal row
  · intro row hrow
    change 0 ≤ multiplier row
    simp only [multiplier, dif_pos hrow]
    simpa only [RingHom.id_apply] using hmu ⟨row, hrow⟩
  · intro row hrow
    rw [spernerQPRowValue_eq_matrix]
    simpa only [hvalue, RingHom.id_apply] using htight ⟨row, hrow⟩
  · intro col
    rw [hvalue]
    calc
      _ = ∑ a : active,
          spernerQPRowCoefficient a.1 col * z (.inr a) := by
            simpa only [RingHom.id_apply] using hstat col
      _ = ∑ a : active,
          multiplier a.1 * spernerQPRowCoefficient a.1 col := by
            apply Finset.sum_congr rfl
            intro a _
            have hm : multiplier a.1 = z (.inr a) := by
              simp [multiplier, a.2]
            rw [hm, mul_comm]
      _ = ∑ row ∈ active,
          multiplier row * spernerQPRowCoefficient row col :=
            Finset.sum_coe_sort active
              (fun row => multiplier row *
                spernerQPRowCoefficient row col)

/-- A concrete rational KKT certificate canonically gives a feasible
point of the associated fixed-active-set Lax LP. -/
theorem spernerQPKKTNonnegativeLP_encode {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (rows : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) cert.active ≃ Fin r)
    (vars : FiniteKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) cert.active ≃ Fin s) :
    PrimalFeasible
      (spernerQPKKTNonnegativeLP v rho M₀ lam w
        cert.active rows vars)
      (LaxFiniteLP.toFin vars
        (finiteKKTSplitPoint cert.active
          (finiteKKTPoint cert.active
            (spernerQPVarValue y)
            (fun a => cert.multiplier a.1)))) := by
  classical
  let z : FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) cert.active → ℚ :=
    finiteKKTPoint cert.active (spernerQPVarValue y)
      (fun a => cert.multiplier a.1)
  have hweak : FiniteKKTWeakSystem (RingHom.id ℚ)
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      cert.active z := by
    apply (finiteKKTWeakSystem_iff (RingHom.id ℚ)
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      cert.active z).mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro row
      have h := cert.feasible row
      rw [spernerQPRowValue_eq_matrix] at h
      simpa [z, finiteKKTPoint] using h
    · intro a
      simpa [z, finiteKKTPoint] using
        cert.multiplier_nonneg a.1 a.2
    · intro col
      change spernerQPQuadratic lam col * spernerQPVarValue y col +
          spernerQPLinear col =
        ∑ a : cert.active,
          spernerQPRowCoefficient a.1 col * cert.multiplier a.1
      calc
        _ = ∑ row ∈ cert.active,
            cert.multiplier row * spernerQPRowCoefficient row col :=
          cert.stationary col
        _ = ∑ a : cert.active,
            cert.multiplier a.1 * spernerQPRowCoefficient a.1 col :=
          (Finset.sum_coe_sort cert.active
            (fun row => cert.multiplier row *
              spernerQPRowCoefficient row col)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          ring
    · intro a
      have h := cert.tight a.1 a.2
      rw [spernerQPRowValue_eq_matrix] at h
      simpa [z, finiteKKTPoint] using h
  change PrimalFeasible
    (finiteKKTNonnegativeLP cert.active rows vars
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w))
    (LaxFiniteLP.toFin vars (finiteKKTSplitPoint cert.active z))
  exact finiteKKTNonnegativeLP_encode cert.active rows vars
    (spernerQPQuadratic lam) spernerQPLinear
    spernerQPRowCoefficient
    (fun row => (spernerQPRhs v rho M₀ row).eval w) z hweak

end FairDivision.FE
