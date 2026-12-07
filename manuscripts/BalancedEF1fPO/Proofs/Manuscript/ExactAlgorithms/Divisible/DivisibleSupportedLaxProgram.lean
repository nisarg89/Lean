import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleProgramIndex
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleProgramRationalCompleteness
import Lax109476.RationalCertificates
import Lax109476Proofs.WordDecoding
import Lax109476Proofs.RamUniformSolver
import Lax109476Proofs.Certificates
import Mathlib.Tactic

/-!
# The actual rational LP used on a divisible comparison face

The allocation coordinates are already nonnegative, so they need no free
variable splitting. The seven manuscript row families are negated into the
published solver's upper-bound convention. The support mask is an actual
part of the input word; the mathematical weights and potentials identify
that mask but are not supplied to the machine as an oracle.
-/

set_option autoImplicit false

namespace FairDivision.FE.DivisibleSupportedLaxProgram

open FairDivision.FE FairDivision.Optimization
open Lax109476.LinearProgram Lax109476.RationalEncoding
open Lax109476.RationalCertificates Lax109476Proofs.WordDecoding

structure Input where
  n : ℕ
  m : ℕ
  positive : 0 < n
  nonempty : 0 < m
  values : Fin n → Fin m → ℚ
  beta : Fin n → ℚ
  zeta : Fin n → ℚ

def rowCount (a : Input) := a.n * a.m +
  (a.m + (a.m + (a.n + (a.n + (a.n * a.n + a.n * a.m)))))

def columnCount (a : Input) := a.n * a.m

def rowCode (a : Input) : DivisibleProgramRow a.n a.m ≃ Fin (rowCount a) :=
  (divisibleRowFinEquiv a.n a.m).symm

def columnCode (a : Input) : (Fin a.n × Fin a.m) ≃ Fin (columnCount a) := finProdFinEquiv

def mass (a : Input) : ℚ := (a.m : ℚ) / (a.n : ℚ)

def mask (a : Input) : List ℕ := List.ofFn fun k : Fin (columnCount a) =>
  if IsRationalMaximizer a.values a.beta a.zeta
      ((columnCode a).symm k).1 ((columnCode a).symm k).2 then 1 else 0

def words (a : Input) : List ℕ := [a.n, a.m] ++ encodeRows a.values ++
  encodeRational (mass a) ++ mask a

def program (a : Input) : Program ℚ (rowCount a) (columnCount a) where
  A r c := -divisibleProgramA a.values a.beta a.zeta
    ((rowCode a).symm r) ((columnCode a).symm c)
  b r := -divisibleProgramB a.beta a.zeta ((rowCode a).symm r)
  c _ := 0

def allocation (a : Input) (x : Fin (columnCount a) → ℚ) : Fin a.n → Fin a.m → ℚ :=
  fun i g => x (columnCode a (i, g))

theorem words_length (a : Input) : (words a).length = 5 + 4 * a.n * a.m := by
  simp [words, mask, columnCount, Lax109476Proofs.WordDecoding.encodeRows_length,
    encodeRational]
  ring

theorem rowCount_eq (a : Input) : rowCount a = 2 * a.n * a.m +
    2 * a.m + 2 * a.n + a.n * a.n := by unfold rowCount; ring

theorem feasible_face (a : Input) (x : Fin (columnCount a) → ℚ)
    (hx : PrimalFeasible (program a) x) :
    RationalDivisibleFaceFeasible a.values a.beta a.zeta (allocation a x) := by
  apply rationalDivisibleFaceFeasible_of_program_rows a.values a.beta a.zeta
    (fun k => x (columnCode a k))
  intro r
  have h := hx.2 (rowCode a r)
  have hSum : (∑ c : Fin (columnCount a),
      (program a).A (rowCode a r) c * x c) =
      -(∑ k : Fin a.n × Fin a.m,
        divisibleProgramA a.values a.beta a.zeta r k * x (columnCode a k)) := by
    rw [← (columnCode a).sum_comp]
    simp [program, Finset.sum_neg_distrib]
  change (∑ c, (program a).A (rowCode a r) c * x c) ≤
    (program a).b (rowCode a r) at h
  rw [hSum] at h
  simpa [program] using neg_le_neg_iff.mp h

theorem face_feasible (a : Input) (y : Fin a.n → Fin a.m → ℚ)
    (hy : RationalDivisibleFaceFeasible a.values a.beta a.zeta y) :
    PrimalFeasible (program a) (fun c => y ((columnCode a).symm c).1
      ((columnCode a).symm c).2) := by
  constructor
  · intro c; exact hy.1 _ _
  · intro r
    let row := (rowCode a).symm r
    have hRows := divisibleProgram_real_feasible a.values a.beta a.zeta
      (fun i g => (y i g : ℝ))
      (by
        refine ⟨?_, ?_, ?_⟩
        · intro i g
          change (0 : ℝ) ≤ (y i g : ℝ)
          exact_mod_cast hy.1 i g
        · intro g
          change (∑ i, (y i g : ℝ)) = 1
          exact_mod_cast hy.2.1 g
        · intro i
          change (∑ g, (y i g : ℝ)) = (a.m : ℝ) / (a.n : ℝ)
          have hCast := congrArg (fun q : ℚ => (q : ℝ)) (hy.2.2.1 i)
          simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast] using hCast)
      (by
        intro i j
        change (∑ g, (y j g : ℝ) * (a.values i g : ℝ)) ≤
          ∑ g, (y i g : ℝ) * (a.values i g : ℝ)
        exact_mod_cast hy.2.2.2.1 i j)
      (by
        intro i g hne j
        change (y i g : ℝ) ≠ 0 at hne
        have hne' : y i g ≠ 0 := by exact_mod_cast hne
        change (a.beta j : ℝ) * (a.values j g : ℝ) - (a.zeta j : ℝ) ≤
          (a.beta i : ℝ) * (a.values i g : ℝ) - (a.zeta i : ℝ)
        exact_mod_cast hy.2.2.2.2 i g hne' j) row
    have hQ : divisibleProgramB a.beta a.zeta row ≤
        ∑ k, divisibleProgramA a.values a.beta a.zeta row k * y k.1 k.2 := by
      exact_mod_cast hRows
    change (∑ c, (program a).A r c *
      y ((columnCode a).symm c).1 ((columnCode a).symm c).2) ≤ (program a).b r
    rw [← (columnCode a).sum_comp]
    simpa [program, row, Finset.sum_neg_distrib, neg_mul] using neg_le_neg hQ

theorem bounded (a : Input) : IsBoundedAbove (toReal (program a)) := by
  refine ⟨0, ?_⟩
  intro x hx
  simp [primalValue, toReal, program]

theorem face_EF_PO (a : Input) (hbeta : ∀ i, 0 < a.beta i)
    (x : Fin (columnCount a) → ℚ) (hx : PrimalFeasible (program a) x) :
    IsEqualMassFractional (fun i g => (allocation a x i g : ℝ)) ∧
    IsDivisibleEF (fun i g => (a.values i g : ℝ))
      (fun i g => (allocation a x i g : ℝ)) ∧
    IsDivisiblePO (fun i g => (a.values i g : ℝ))
      (fun i g => (allocation a x i g : ℝ)) := by
  have h := feasible_face a x hx
  refine ⟨?_, rationalDivisibleFaceFeasible_EF_PO a.positive a.values a.beta a.zeta
    (allocation a x) hbeta h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i g
    change (0 : ℝ) ≤ (allocation a x i g : ℝ)
    exact_mod_cast h.1 i g
  · intro g
    change (∑ i, (allocation a x i g : ℝ)) = 1
    exact_mod_cast h.2.1 g
  · intro i
    change (∑ g, (allocation a x i g : ℝ)) = (a.m : ℝ) / (a.n : ℝ)
    have hCast := congrArg (fun q : ℚ => (q : ℝ)) (h.2.2.1 i)
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast] using hCast

/-- Real supported equal-mass EF feasibility is exactly admissible to the
same rational LP. The actual solver's certificate excludes infeasibility. -/
theorem real_feasible (a : Input) (x : Fin a.n → Fin a.m → ℝ)
    (hmass : IsEqualMassFractional x)
    (hef : IsDivisibleEF (fun i g => (a.values i g : ℝ)) x)
    (hsupport : IsSupportedFace (fun i g => (a.values i g : ℝ))
      (fun i => (a.beta i : ℝ)) (fun i => (a.zeta i : ℝ)) x) :
    IsFeasible (toReal (program a)) := by
  refine ⟨(fun c => x ((columnCode a).symm c).1 ((columnCode a).symm c).2), ?_, ?_⟩
  · intro c; exact hmass.1 _ _
  · intro r
    have hRows := divisibleProgram_real_feasible a.values a.beta a.zeta x
      hmass hef hsupport ((rowCode a).symm r)
    change (∑ c, (toReal (program a)).A r c *
      x ((columnCode a).symm c).1 ((columnCode a).symm c).2) ≤ (toReal (program a)).b r
    rw [← (columnCode a).sum_comp]
    simpa [program, toReal, rowValue, Finset.sum_neg_distrib,
      neg_mul] using neg_le_neg hRows

end FairDivision.FE.DivisibleSupportedLaxProgram
