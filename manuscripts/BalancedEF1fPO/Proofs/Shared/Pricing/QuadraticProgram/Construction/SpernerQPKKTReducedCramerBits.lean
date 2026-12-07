import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTAugmentedInteger
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedOutputBits
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedReducedCramerScale

/-!
# Reduced-Cramer coordinate length for a selected FE KKT square

The manuscript's active KKT system has many weak rows but only the selected
primal and multiplier columns in the reduced solve. This module transports the
compiled integer Cramer coordinate bound through a common rational scaling
and then specializes it to a selected square of the literal FE KKT system.

The coefficient-height and square-order premises remain explicit. Bounding
them from the input encoding is separate. This is an output-length theorem,
not a polynomial-time QP algorithm.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational square and RHS obtained by dividing an integer square and
RHS by one common nonzero denominator have the integer Cramer bit bound. -/
theorem finiteRationalCramerCandidate_scaledInteger_bits_le
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℚ) (rhs : I → ℚ)
    (C : Matrix I I ℤ) (b : I → ℤ)
    (i : I) (d : ℚ) (hd : d ≠ 0)
    (hC : C.map (fun z : ℤ => (z : ℚ)) = d • M)
    (hb : (fun u => (b u : ℚ)) = d • rhs)
    (c B : ℕ) (hcard : Fintype.card I ≤ c + c)
    (hentry : ∀ u v, |C u v| ≤ (B : ℤ))
    (hrhs : ∀ u, |b u| ≤ (B : ℤ))
    (hdet : C.det ≠ 0) :
    let q := finiteRationalCramerCandidate M rhs i
    Nat.size q.num.natAbs + Nat.size q.den ≤
      2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
  have hcandidate :
      finiteRationalCramerCandidate M rhs i =
        finiteRationalCramerCandidate
          (C.map (fun z : ℤ => (z : ℚ)))
          (fun u => (b u : ℚ)) i := by
    calc
      finiteRationalCramerCandidate M rhs i =
          finiteRationalCramerCandidate (d • M) (d • rhs) i :=
        (finiteRationalCramerCandidate_smul M rhs i d hd).symm
      _ = finiteRationalCramerCandidate
          (C.map (fun z : ℤ => (z : ℚ)))
          (fun u => (b u : ℚ)) i := by rw [hC, hb]
  rw [hcandidate]
  exact finiteRationalCramerCandidate_intCast_bits_le
    C b i c B hcard hentry hrhs hdet

/-- The rational selected KKT coefficient square. -/
def spernerQPKKTSelectedSquare {n m : ℕ} {I : Type*}
    (lam : ℚ) (active : Finset (SpernerQPRow n m))
    (row : I → FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : I → FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active) : Matrix I I ℚ :=
  fun u t => finiteKKTMatrix (spernerQPQuadratic lam)
    spernerQPRowCoefficient active (row u) (col t)

/-- The rational right-hand side of the same selected KKT square. -/
def spernerQPKKTSelectedRhs {n m : ℕ} {I : Type*}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (row : I → FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active) : I → ℚ :=
  fun u => finiteKKTRhs spernerQPLinear
    (fun r => (spernerQPRhs v rho M₀ r).eval w) active (row u)

/-- Select the same square from the common-denominator integer KKT matrix. -/
def spernerQPKKTSelectedIntegerSquare {n m : ℕ} {I : Type*}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (row : I → FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : I → FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active) : Matrix I I ℤ :=
  fun u t => spernerQPKKTNum v rho M₀ lam w active
    (row u) (some (col t))

/-- Select the integerized right-hand side of the same square. -/
def spernerQPKKTSelectedIntegerRhs {n m : ℕ} {I : Type*}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (row : I → FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active) : I → ℤ :=
  fun u => spernerQPKKTNum v rho M₀ lam w active (row u) none

/-- Any nonsingular selected FE KKT square of order at most twice the
original variable count has a short rational Cramer coordinate after its
integer entries are bounded by `B`. -/
theorem spernerQPKKTSelectedCramer_bits_le
    {n m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (row : I → FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : I → FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (i : I) (c B : ℕ)
    (hcard : Fintype.card I ≤ c + c)
    (hentry : ∀ u t,
      |spernerQPKKTSelectedIntegerSquare v rho M₀ lam w active
        row col u t| ≤ (B : ℤ))
    (hrhs : ∀ u,
      |spernerQPKKTSelectedIntegerRhs v rho M₀ lam w active
        row u| ≤ (B : ℤ))
    (hdet : (spernerQPKKTSelectedIntegerSquare
      v rho M₀ lam w active row col).det ≠ 0) :
    let q := finiteRationalCramerCandidate
      (spernerQPKKTSelectedSquare lam active row col)
      (spernerQPKKTSelectedRhs v rho M₀ w active row) i
    Nat.size q.num.natAbs + Nat.size q.den ≤
      2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
  let M := spernerQPKKTSelectedSquare lam active row col
  let rhs := spernerQPKKTSelectedRhs v rho M₀ w active row
  let C := spernerQPKKTSelectedIntegerSquare
    v rho M₀ lam w active row col
  let b := spernerQPKKTSelectedIntegerRhs v rho M₀ lam w active row
  let d : ℚ := (spernerQPKKTDen v rho M₀ lam w active : ℚ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (spernerQPKKTDen_pos v rho M₀ lam w active))
  have hC : C.map (fun z : ℤ => (z : ℚ)) = d • M := by
    ext u t
    simpa [C, M, d, Matrix.map_apply, Matrix.smul_apply,
      Pi.smul_apply, spernerQPKKTSelectedIntegerSquare,
      spernerQPKKTSelectedSquare] using
      (spernerQPKKTNum_matrix_eq
        v rho M₀ lam w active (row u) (col t))
  have hb : (fun u => (b u : ℚ)) = d • rhs := by
    funext u
    simpa [b, rhs, d, Pi.smul_apply,
      spernerQPKKTSelectedIntegerRhs, spernerQPKKTSelectedRhs] using
      (spernerQPKKTNum_rhs_eq
        v rho M₀ lam w active (row u))
  exact finiteRationalCramerCandidate_scaledInteger_bits_le
    M rhs C b i d hd hC hb c B hcard hentry hrhs hdet

end FairDivision.FE
