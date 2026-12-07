import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTReducedWitnessDenBits
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTRealSelected

/-!
# Short rational coordinates of the selected FE optimizer

A returned reduced weak-KKT witness is a concrete rational KKT certificate.
The compiled real-selection theorem identifies its primal potential and price
coordinates with the selected real optimizer. Their canonical denominators
therefore inherit the reduced Cramer bound. The integerized input-entry
height and the existence of the returned witness are explicit premises.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Decode rational weak KKT inequalities into the existing concrete
selected-price QP certificate, preserving every primal coordinate exactly. -/
theorem exists_spernerRationalQPKKT_of_weak
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (z : FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active → ℚ)
    (hz : FiniteKKTWeakSystem (RingHom.id ℚ)
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      active z) :
    ∃ y : SpernerRationalQPPoint n m,
      ∃ cert : SpernerRationalQPKKT v rho M₀ lam w y,
      ∀ col : SpernerQPVar n m,
        spernerQPVarValue y col = z (.inl col) := by
  classical
  obtain ⟨hprimal, hmu, hstat, htight⟩ :=
    (finiteKKTWeakSystem_iff (RingHom.id ℚ)
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      active z).mp hz
  let y : SpernerRationalQPPoint n m :=
    ⟨(fun i => z (.inl (.xi i))),
      (fun g => z (.inl (.price g))),
      (fun i => z (.inl (.positiveXi i)))⟩
  have hvalue (col : SpernerQPVar n m) :
      spernerQPVarValue y col = z (.inl col) := by
    cases col <;> rfl
  let μ : SpernerQPRow n m → ℚ :=
    fun row => if h : row ∈ active then z (.inr ⟨row, h⟩) else 0
  refine ⟨y, {
    active := active
    multiplier := μ
    feasible := ?_
    multiplier_nonneg := ?_
    tight := ?_
    stationary := ?_
  }, hvalue⟩
  · intro row
    rw [spernerQPRowValue_eq_matrix]
    simpa only [hvalue, RingHom.id_apply] using hprimal row
  · intro row hrow
    change 0 ≤ μ row
    simp only [μ, dif_pos hrow]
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
          μ a.1 * spernerQPRowCoefficient a.1 col := by
            apply Finset.sum_congr rfl
            intro a _
            have hm : μ a.1 = z (.inr a) := by
              simp [μ, a.2]
            rw [hm, mul_comm]
      _ = ∑ row ∈ active,
          μ row * spernerQPRowCoefficient row col :=
            Finset.sum_coe_sort active
              (fun row => μ row * spernerQPRowCoefficient row col)

/-- A reduced exact KKT witness yields rational potential and price
coordinates that equal the selected real optimizer and have short
canonical denominators. This theorem makes no runtime assertion. -/
theorem exists_selected_spernerQPKKT_with_short_denominators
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
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (selected : DualPoint n m)
    (hselected : selected ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ))
    (hselectedOptimal : ∀ z ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ),
      regularizedDualObjective (lam : ℝ) selected ≤
        regularizedDualObjective (lam : ℝ) z) :
    ∃ y : SpernerRationalQPPoint n m,
      ∃ cert : SpernerRationalQPKKT v rho M₀ lam w y,
      ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) = selected ∧
      (∀ i : Fin n,
        Nat.size (y.xi i).den ≤
          4 * (2 + (c + c) * ((c + c) + Nat.size B))) ∧
      (∀ g : Fin m,
        Nat.size (y.price g).den ≤
          4 * (2 + (c + c) * ((c + c) + Nat.size B))) := by
  have hrow := weakReducedIndexedWitnessSearch_sound rows cols
    (finiteKKTMatrix (spernerQPQuadratic lam)
      spernerQPRowCoefficient active)
    (finiteKKTRhs spernerQPLinear
      (fun row => (spernerQPRhs v rho M₀ row).eval w) active)
    x hx
  have hweak : FiniteKKTWeakSystem (RingHom.id ℚ)
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      active x := by
    intro row
    simpa [FiniteKKTWeakSystem] using hrow row
  obtain ⟨y, cert, hvalue⟩ :=
    exists_spernerRationalQPKKT_of_weak
      v rho M₀ lam w active x hweak
  have hselectedEq := SpernerRationalQPKKT.eq_selected_real
    v rho M₀ lam w y hM₀ hlam cert selected
    hselected hselectedOptimal
  refine ⟨y, cert, hselectedEq, ?_, ?_⟩
  · intro i
    have hb := spernerQPKKTReducedWitness_den_bits_le
      v rho M₀ lam w active rows cols x hx B hheight
      (.inl (.xi i))
    have hv := hvalue (.xi i)
    simp only [spernerQPVarValue] at hv
    rw [← hv] at hb
    exact hb
  · intro g
    have hb := spernerQPKKTReducedWitness_den_bits_le
      v rho M₀ lam w active rows cols x hx B hheight
      (.inl (.price g))
    have hv := hvalue (.price g)
    simp only [spernerQPVarValue] at hv
    rw [← hv] at hb
    exact hb

/-- Pack an existing concrete rational FE KKT certificate into its literal
weak inequality system, preserving its exact active set. -/
theorem spernerKKT_weak_of_certificate {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y) :
    FiniteKKTWeakSystem (RingHom.id ℚ)
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      cert.active
      (finiteKKTPoint cert.active (spernerQPVarValue y)
        (fun a => cert.multiplier a.1)) := by
  classical
  let z : FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) cert.active → ℚ :=
    finiteKKTPoint cert.active (spernerQPVarValue y)
      (fun a => cert.multiplier a.1)
  change FiniteKKTWeakSystem (RingHom.id ℚ)
    (spernerQPQuadratic lam) spernerQPLinear
    spernerQPRowCoefficient
    (fun row => (spernerQPRhs v rho M₀ row).eval w)
    cert.active z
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

/-- The selected real optimizer has a rational KKT representative with
short potential and price denominators. The prior certificate is used only
to establish nonempty KKT feasibility; the reduced witness is newly chosen. -/
theorem exists_selected_spernerQPKKT_short_denominators_of_certificate
    {n m r c : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y₀ : SpernerRationalQPPoint n m)
    (cert₀ : SpernerRationalQPKKT v rho M₀ lam w y₀)
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) cert₀.active)
    (cols : Fin c ≃ FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) cert₀.active)
    (B : ℕ)
    (hheight : ∀ row col,
      |spernerQPKKTNum v rho M₀ lam w cert₀.active row col| ≤ (B : ℤ))
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (selected : DualPoint n m)
    (hselected : selected ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ))
    (hselectedOptimal : ∀ z ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ),
      regularizedDualObjective (lam : ℝ) selected ≤
        regularizedDualObjective (lam : ℝ) z) :
    ∃ y : SpernerRationalQPPoint n m,
      ∃ cert : SpernerRationalQPKKT v rho M₀ lam w y,
      ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) = selected ∧
      (∀ i : Fin n,
        Nat.size (y.xi i).den ≤
          4 * (2 + (c + c) * ((c + c) + Nat.size B))) ∧
      (∀ g : Fin m,
        Nat.size (y.price g).den ≤
          4 * (2 + (c + c) * ((c + c) + Nat.size B))) := by
  let z := finiteKKTPoint cert₀.active
    (spernerQPVarValue y₀) (fun a => cert₀.multiplier a.1)
  have hweak := spernerKKT_weak_of_certificate
    v rho M₀ lam w y₀ cert₀
  have hrows : ∀ row,
      finiteKKTRhs spernerQPLinear
        (fun q => (spernerQPRhs v rho M₀ q).eval w)
        cert₀.active row ≤
      ∑ col, finiteKKTMatrix (spernerQPQuadratic lam)
        spernerQPRowCoefficient cert₀.active row col * z col := by
    intro row
    simpa [FiniteKKTWeakSystem, z] using hweak row
  have hnonempty := weakReducedIndexedWitnessSearch_complete rows cols
    (finiteKKTMatrix (spernerQPQuadratic lam)
      spernerQPRowCoefficient cert₀.active)
    (finiteKKTRhs spernerQPLinear
      (fun row => (spernerQPRhs v rho M₀ row).eval w) cert₀.active)
    z hrows
  cases hsearch : weakReducedIndexedWitnessSearch rows cols
      (finiteKKTMatrix (spernerQPQuadratic lam)
        spernerQPRowCoefficient cert₀.active)
      (finiteKKTRhs spernerQPLinear
        (fun row => (spernerQPRhs v rho M₀ row).eval w) cert₀.active) with
  | none => exact (hnonempty hsearch).elim
  | some x =>
      exact exists_selected_spernerQPKKT_with_short_denominators
        v rho M₀ lam w cert₀.active rows cols x hsearch B hheight
        hM₀ hlam selected hselected hselectedOptimal

end FairDivision.FE
