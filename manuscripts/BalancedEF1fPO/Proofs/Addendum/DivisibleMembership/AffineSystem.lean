import ArithmeticPrograms.LinearProgramming.ExactRecovery
import Mathlib.Algebra.BigOperators.Fin

/-! A closed affine branch region with an exact sup-norm residual LP. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding

structure RationalAffine (n : ℕ) where
  coefficient : Fin n → ℚ
  constant : ℚ

def RationalAffine.eval {n : ℕ} (f : RationalAffine n) (x : Fin n → ℚ) : ℚ :=
  (∑ j, f.coefficient j * x j) + f.constant

noncomputable def RationalAffine.evalReal {n : ℕ} (f : RationalAffine n) (x : Fin n → ℝ) : ℝ :=
  (∑ j, (f.coefficient j : ℝ) * x j) + f.constant

def RationalAffine.neg {n : ℕ} (f : RationalAffine n) : RationalAffine n :=
  ⟨fun i => -f.coefficient i, -f.constant⟩

def codeResidualRow (m k : ℕ) :
    (Fin m ⊕ (Fin k ⊕ Fin k)) ≃ Fin (m + (k + k)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def nearProgram {m n k : ℕ} (region : Fin m → RationalAffine n)
    (residual : Fin k → RationalAffine n) : Program ℚ (m + (k + k)) (n + 1) where
  A i j :=
    match (codeResidualRow m k).symm i with
    | .inl r => Fin.lastCases 0 (region r).coefficient j
    | .inr (.inl r) => Fin.lastCases (-1) (residual r).coefficient j
    | .inr (.inr r) => Fin.lastCases (-1) (residual r).neg.coefficient j
  b i :=
    match (codeResidualRow m k).symm i with
    | .inl r => -(region r).constant
    | .inr (.inl r) => -(residual r).constant
    | .inr (.inr r) => -(residual r).neg.constant
  c := residualObjective (Fin.last n)

theorem nearProgram_feasible {m n k : ℕ} (region : Fin m → RationalAffine n)
    (residual : Fin k → RationalAffine n) (x : Fin n → ℝ) (r : ℝ) :
    PrimalFeasible (toReal (nearProgram region residual)) (Fin.lastCases r x) ↔
      (∀ j, 0 ≤ x j) ∧ 0 ≤ r ∧ (∀ i, (region i).evalReal x ≤ 0) ∧
      ∀ i, |(residual i).evalReal x| ≤ r := by
  let P := toReal (nearProgram region residual)
  let z : Fin (n + 1) → ℝ := Fin.lastCases r x
  let e := codeResidualRow m k
  have pos (i : Fin k) :
      rowValue P z (e (.inr (.inl i))) ≤ P.b (e (.inr (.inl i))) ↔
        (residual i).evalReal x ≤ r := by
    simp [P, z, e, rowValue, toReal, nearProgram, Fin.sum_univ_castSucc,
      RationalAffine.evalReal]
    constructor <;> intro h <;> linarith
  have neg (i : Fin k) :
      rowValue P z (e (.inr (.inr i))) ≤ P.b (e (.inr (.inr i))) ↔
        -(residual i).evalReal x ≤ r := by
    simp [P, z, e, rowValue, toReal, nearProgram, Fin.sum_univ_castSucc,
      RationalAffine.evalReal, RationalAffine.neg, neg_mul, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  have reg (i : Fin m) :
      rowValue P z (e (.inl i)) ≤ P.b (e (.inl i)) ↔
        (region i).evalReal x ≤ 0 := by
    simp [P, z, e, rowValue, toReal, nearProgram, Fin.sum_univ_castSucc,
      RationalAffine.evalReal]
    constructor <;> intro h <;> linarith
  change PrimalFeasible P z ↔ _
  constructor
  · intro hz
    refine ⟨fun j => by simpa [z] using hz.1 j.castSucc,
      by simpa [z] using hz.1 (Fin.last n), fun i => (reg i).mp (hz.2 _), ?_⟩
    intro i
    exact abs_le.mpr ⟨neg_le.mp ((neg i).mp (hz.2 _)), (pos i).mp (hz.2 _)⟩
  · rintro ⟨hx, hr, hreg, hres⟩
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [z] using hr
      · simpa [z] using hx i
    · intro q
      obtain ⟨i, rfl⟩ := e.surjective q
      rcases i with i | i | i
      · exact (reg i).mpr (hreg i)
      · exact (pos i).mpr (abs_le.mp (hres i)).2
      · exact (neg i).mpr (neg_le.mp (abs_le.mp (hres i)).1)

private theorem cast_affine_eval {n : ℕ} (f : RationalAffine n) (x : Fin n → ℚ) :
    (f.eval x : ℝ) = f.evalReal (realVector x) := by
  simp [RationalAffine.eval, RationalAffine.evalReal, realVector]

private theorem cast_lastCases {n : ℕ} (x : Fin n → ℚ) (r : ℚ) :
    realVector (Fin.lastCases r x) = Fin.lastCases (r : ℝ) (realVector x) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [realVector]

theorem rounded_affine_region {m n k : ℕ} (region : Fin m → RationalAffine n)
    (residual : Fin k → RationalAffine n) (x : Fin n → ℚ) (r : ℚ)
    (hx : ∀ j, 0 ≤ x j) (hr : 0 ≤ r)
    (hreg : ∀ i, (region i).eval x ≤ 0)
    (hres : ∀ i, |(residual i).eval x| ≤ r)
    (hprec : r < 1 / (recoveryDenominator (nearProgram region residual) : ℚ) ^ 2) :
    ∃ (u : Fin n → ℚ) (dual : Fin (m + (k + k)) → ℚ),
      Lax109476Proofs.RamUniformSolver.solve (encodeProgram (nearProgram region residual)) =
        encodeCertificate (.optimal (Fin.lastCases 0 u) dual) ∧
      (∀ j, 0 ≤ u j) ∧ (∀ i, (region i).eval u ≤ 0) ∧
      ∀ i, (residual i).eval u = 0 := by
  let P := nearProgram region residual
  let z : Fin (n + 1) → ℚ := Fin.lastCases r x
  have hz : PrimalFeasible (toReal P) (realVector z) := by
    change PrimalFeasible (toReal P) (realVector (Fin.lastCases r x))
    rw [cast_lastCases]
    apply (nearProgram_feasible region residual _ _).mpr
    refine ⟨fun i => by change (0 : ℝ) ≤ (x i : ℝ); exact_mod_cast hx i,
      by exact_mod_cast hr, ?_, ?_⟩
    · intro i
      rw [← cast_affine_eval]
      exact_mod_cast hreg i
    · intro i
      rw [← cast_affine_eval]
      exact_mod_cast hres i
  have hsmall : z (Fin.last n) < 1 / (recoveryDenominator P : ℚ) ^ 2 := by
    simpa only [z, Fin.lastCases_last] using hprec
  obtain ⟨y, dual, hout, hy, hzero⟩ :=
    uniform_solver_returns_zero_residual P (Fin.last n) rfl z hz hsmall
  let u (i : Fin n) := y i.castSucc
  have hcast : y = Fin.lastCases 0 u := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hzero
    · simp [u]
  rw [hcast, cast_lastCases] at hy
  have hactual := (nearProgram_feasible region residual (realVector u) 0).mp
    (by simpa only [Rat.cast_zero] using hy)
  have hu (j : Fin n) : 0 ≤ u j := by
    have hj := hactual.1 j
    change (0 : ℝ) ≤ (u j : ℝ) at hj
    exact_mod_cast hj
  refine ⟨u, dual, by simpa only [P, hcast] using hout, hu, ?_, ?_⟩
  · intro i
    have h := hactual.2.2.1 i
    rw [← cast_affine_eval] at h
    exact_mod_cast h
  · intro i
    have h := hactual.2.2.2 i
    rw [← cast_affine_eval] at h
    exact_mod_cast abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end FairDivision.FE.MixedManna.DivisibleMembership
