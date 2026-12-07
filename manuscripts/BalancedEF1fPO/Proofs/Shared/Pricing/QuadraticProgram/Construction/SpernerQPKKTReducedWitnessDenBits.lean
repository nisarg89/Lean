import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedReturnedCoordinates
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedIndexedWitness
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTReducedCramerBits
import Mathlib.Data.Rat.Lemmas

/-!
# Denominator length of the reduced FE KKT witness

The exact reduced weak-system scanner returns a selected-basis witness.
Each signed coordinate in that basis is zero or a small Cramer quotient.
The KKT augmented integer matrix supplies a single common scaling for
all such quotients. This gives a denominator bound for every decoded KKT
coordinate, including each primal optimizer coordinate. The bound assumes
an explicit height `B` for the integerized augmented input entries.

This is an existence/output-size theorem; it does not charge the scanner.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational difference has no more denominator bits than the sum of
the denominator bit lengths of its operands. -/
theorem natSize_rat_sub_den_le (a b : ℚ) :
    Nat.size (a - b).den ≤ Nat.size a.den + Nat.size b.den := by
  have hpos : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have hle : (a - b).den ≤ a.den * b.den :=
    Nat.le_of_dvd hpos (Rat.sub_den_dvd a b)
  exact (Nat.size_le_size hle).trans (natSize_mul_le a.den b.den)

/-- The integer Cramer bit bound also covers a singular selected square:
Lean's rational quotient is zero when its denominator determinant is zero. -/
theorem finiteRationalCramerCandidate_scaledInteger_bits_le_anyDet
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℚ) (rhs : I → ℚ)
    (C : Matrix I I ℤ) (b : I → ℤ)
    (i : I) (d : ℚ) (hd : d ≠ 0)
    (hC : C.map (fun z : ℤ => (z : ℚ)) = d • M)
    (hb : (fun u => (b u : ℚ)) = d • rhs)
    (c B : ℕ) (hcard : Fintype.card I ≤ c + c)
    (hentry : ∀ u v, |C u v| ≤ (B : ℤ))
    (hrhs : ∀ u, |b u| ≤ (B : ℤ)) :
    let q := finiteRationalCramerCandidate M rhs i
    Nat.size q.num.natAbs + Nat.size q.den ≤
      2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
  by_cases hdet : C.det ≠ 0
  · exact finiteRationalCramerCandidate_scaledInteger_bits_le
      M rhs C b i d hd hC hb c B hcard hentry hrhs hdet
  · have hcandidate :
        finiteRationalCramerCandidate M rhs i =
          finiteRationalCramerCandidate
            (C.map (fun z : ℤ => (z : ℚ)))
            (fun u => (b u : ℚ)) i := by
      calc
        finiteRationalCramerCandidate M rhs i =
            finiteRationalCramerCandidate (d • M) (d • rhs) i :=
          (finiteRationalCramerCandidate_smul M rhs i d hd).symm
        _ = _ := by rw [hC, hb]
    rw [hcandidate, finiteRationalCramerCandidate_intCast]
    simp [not_ne_iff.mp hdet] <;> omega

/-- The literal KKT rational matrix in the explicit row/column numbering
supplied to the reduced weak-system scanner. -/
def spernerQPKKTIndexedMatrix {n m r c : ℕ}
    (lam : ℚ) (active : Finset (SpernerQPRow n m))
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (cols : Fin c ≃ FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active) : Matrix (Fin r) (Fin c) ℚ :=
  fun i j => finiteKKTMatrix (spernerQPQuadratic lam)
    spernerQPRowCoefficient active (rows i) (cols j)

/-- The matching indexed rational KKT right-hand side. -/
def spernerQPKKTIndexedRhs {n m r : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active) : Fin r → ℚ :=
  fun i => finiteKKTRhs spernerQPLinear
    (fun row => (spernerQPRhs v rho M₀ row).eval w)
    active (rows i)

/-- The signed selected square of the augmented integer KKT matrix.
Negative split columns are negated exactly as in the weak-slack scanner. -/
def spernerQPKKTSelectedSignedIntegerSquare
    {n m r c : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (cols : Fin c ≃ FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r) :
    Matrix (weakBasisVariableColumns S)
      (weakBasisVariableColumns S) ℤ :=
  fun u t =>
    let row := rows ((weakSlackFinBasisReducedOrderEquiv S hcard u).val)
    match t.val with
    | .inl j => spernerQPKKTNum v rho M₀ lam w active row
        (some (cols j))
    | .inr j => -spernerQPKKTNum v rho M₀ lam w active row
        (some (cols j))

/-- The selected integer RHS on the omitted-slack rows. -/
def spernerQPKKTSelectedSignedIntegerRhs
    {n m r c : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r) :
    weakBasisVariableColumns S → ℤ :=
  fun u => spernerQPKKTNum v rho M₀ lam w active
    (rows ((weakSlackFinBasisReducedOrderEquiv S hcard u).val)) none

/-- Every selected signed Cramer coordinate of the literal FE KKT system
has a short denominator, conditional only on an integer entry-height `B`. -/
theorem spernerQPKKTSelectedSignedCandidate_bits_le
    {n m r c : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (cols : Fin c ≃ FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r)
    (B : ℕ)
    (hheight : ∀ row col,
      |spernerQPKKTNum v rho M₀ lam w active row col| ≤ (B : ℤ))
    (t : weakBasisVariableColumns S) :
    let q := weakSlackReducedVariableCandidate
      (spernerQPKKTIndexedMatrix lam active rows cols)
      (spernerQPKKTIndexedRhs v rho M₀ w active rows)
      S hcard t
    Nat.size q.num.natAbs + Nat.size q.den ≤
      2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
  let A := spernerQPKKTIndexedMatrix lam active rows cols
  let rhs := spernerQPKKTIndexedRhs v rho M₀ w active rows
  let M := weakSlackReducedSquare A S hcard
  let b : weakBasisVariableColumns S → ℚ :=
    fun u => rhs ((weakSlackFinBasisReducedOrderEquiv S hcard u).val)
  let C := spernerQPKKTSelectedSignedIntegerSquare
    v rho M₀ lam w active rows cols S hcard
  let bi := spernerQPKKTSelectedSignedIntegerRhs
    v rho M₀ lam w active rows S hcard
  let d : ℚ := (spernerQPKKTDen v rho M₀ lam w active : ℚ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (spernerQPKKTDen_pos v rho M₀ lam w active))
  have hC : C.map (fun z : ℤ => (z : ℚ)) = d • M := by
    ext u q
    cases hq : q.val with
    | inl j =>
        simpa [C, M, A, d,
          spernerQPKKTSelectedSignedIntegerSquare,
          weakSlackReducedSquare, reducedWeakSlackMatrix,
          weakSelectedVariableMatrix, weakSignedVariableMatrix,
          spernerQPKKTIndexedMatrix, hq, Matrix.map_apply,
          Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] using
          (spernerQPKKTNum_matrix_eq v rho M₀ lam w active
            (rows ((weakSlackFinBasisReducedOrderEquiv S hcard u).val))
            (cols j))
    | inr j =>
        have h := spernerQPKKTNum_matrix_eq v rho M₀ lam w active
          (rows ((weakSlackFinBasisReducedOrderEquiv S hcard u).val))
          (cols j)
        simpa [C, M, A, d,
          spernerQPKKTSelectedSignedIntegerSquare,
          weakSlackReducedSquare, reducedWeakSlackMatrix,
          weakSelectedVariableMatrix, weakSignedVariableMatrix,
          spernerQPKKTIndexedMatrix, hq, Matrix.map_apply,
          Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          mul_neg] using congrArg Neg.neg h
  have hb : (fun u => (bi u : ℚ)) = d • b := by
    funext u
    simpa [bi, b, rhs, d,
      spernerQPKKTSelectedSignedIntegerRhs,
      spernerQPKKTIndexedRhs, Pi.smul_apply, smul_eq_mul] using
      (spernerQPKKTNum_rhs_eq v rho M₀ lam w active
        (rows ((weakSlackFinBasisReducedOrderEquiv S hcard u).val)))
  have hcardI : Fintype.card (weakBasisVariableColumns S) ≤ c + c := by
    simpa using weakSelectedVariableMatrix_card_le (weakBasisVariableColumns S)
  have hentry : ∀ u q, |C u q| ≤ (B : ℤ) := by
    intro u q
    cases hq : q.val with
    | inl j =>
        simpa [C, spernerQPKKTSelectedSignedIntegerSquare, hq] using
          hheight
            (rows ((weakSlackFinBasisReducedOrderEquiv S hcard u).val))
            (some (cols j))
    | inr j =>
        simpa [C, spernerQPKKTSelectedSignedIntegerSquare, hq,
          abs_neg] using
          hheight
            (rows ((weakSlackFinBasisReducedOrderEquiv S hcard u).val))
            (some (cols j))
  have hrhs : ∀ u, |bi u| ≤ (B : ℤ) := by
    intro u
    exact hheight
      (rows ((weakSlackFinBasisReducedOrderEquiv S hcard u).val)) none
  have h := finiteRationalCramerCandidate_scaledInteger_bits_le_anyDet
    M b C bi t d hd hC hb c B hcardI hentry hrhs
  simpa [weakSlackReducedVariableCandidate, M, b, A, rhs] using h

/-- Denominator length of every coordinate returned by the exact reduced
KKT witness search, including the primal `xi` and `price` coordinates. -/
theorem spernerQPKKTReducedWitness_den_bits_le
    {n m r c : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (cols : Fin c ≃ FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (x : FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active → ℚ)
    (hx : weakReducedIndexedWitnessSearch rows cols
      (finiteKKTMatrix (spernerQPQuadratic lam)
        spernerQPRowCoefficient active)
      (finiteKKTRhs spernerQPLinear
        (fun row => (spernerQPRhs v rho M₀ row).eval w) active) = some x)
    (B : ℕ)
    (hheight : ∀ row col,
      |spernerQPKKTNum v rho M₀ lam w active row col| ≤ (B : ℤ))
    (j : FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active) :
    Nat.size (x j).den ≤
      4 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
  let A := spernerQPKKTIndexedMatrix lam active rows cols
  let rhs := spernerQPKKTIndexedRhs v rho M₀ w active rows
  change (weakReducedWitnessSearch A rhs).map
    (fun y k => y (cols.symm k)) = some x at hx
  cases hbase : weakReducedWitnessSearch A rhs with
  | none => simp [hbase] at hx
  | some y =>
      have hxy : (fun k => y (cols.symm k)) = x := by
        simpa [hbase] using hx
      let k := cols.symm j
      obtain ⟨S, hcard, hcoord⟩ :=
        weakReducedWitnessSearch_coordinate A rhs y hbase k
      let qpos : ℚ :=
        if h : (Sum.inl k : Fin c ⊕ Fin c) ∈ weakBasisVariableColumns S then
          weakSlackReducedVariableCandidate A rhs S hcard ⟨.inl k, h⟩
        else 0
      let qneg : ℚ :=
        if h : (Sum.inr k : Fin c ⊕ Fin c) ∈ weakBasisVariableColumns S then
          weakSlackReducedVariableCandidate A rhs S hcard ⟨.inr k, h⟩
        else 0
      have hpos : Nat.size qpos.den ≤
          2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
        by_cases h : (Sum.inl k : Fin c ⊕ Fin c) ∈
            weakBasisVariableColumns S
        · have hb := spernerQPKKTSelectedSignedCandidate_bits_le
            v rho M₀ lam w active rows cols S hcard B hheight
            (⟨.inl k, h⟩ : weakBasisVariableColumns S)
          change Nat.size (weakSlackReducedVariableCandidate A rhs S hcard ⟨.inl k, h⟩).num.natAbs +
            Nat.size (weakSlackReducedVariableCandidate A rhs S hcard ⟨.inl k, h⟩).den ≤
              2 * (2 + (c + c) * ((c + c) + Nat.size B)) at hb
          simp only [qpos, dif_pos h]
          omega
        · simp [qpos, dif_neg h] <;> omega
      have hneg : Nat.size qneg.den ≤
          2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
        by_cases h : (Sum.inr k : Fin c ⊕ Fin c) ∈
            weakBasisVariableColumns S
        · have hb := spernerQPKKTSelectedSignedCandidate_bits_le
            v rho M₀ lam w active rows cols S hcard B hheight
            (⟨.inr k, h⟩ : weakBasisVariableColumns S)
          change Nat.size (weakSlackReducedVariableCandidate A rhs S hcard ⟨.inr k, h⟩).num.natAbs +
            Nat.size (weakSlackReducedVariableCandidate A rhs S hcard ⟨.inr k, h⟩).den ≤
              2 * (2 + (c + c) * ((c + c) + Nat.size B)) at hb
          simp only [qneg, dif_pos h]
          omega
        · simp [qneg, dif_neg h] <;> omega
      have hdiff := natSize_rat_sub_den_le qpos qneg
      have hcoord' : x j = qpos - qneg := by
        calc
          x j = y (cols.symm j) := (congrFun hxy j).symm
          _ = qpos - qneg := hcoord
      rw [hcoord']
      omega

end FairDivision.FE
