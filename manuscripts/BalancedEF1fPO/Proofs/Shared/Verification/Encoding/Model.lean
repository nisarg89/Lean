import FairDivision.Finite.Fractional
import FairDivision.Markets.Matching.DivisibleSupportedFace
import ArithmeticPrograms.Rational.RationalTableBitstream
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.AllocationDecoding

/-! Common cardinality bounds for signed additive valuations, including empty item sets.
The complete integral assignment, additive utility and EF[1,1] predicates come from
the main manuscript. The efficiency comparison here ranges over every feasible real
fractional assignment in the specified interval. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval

def Admissible (n m : ℕ) (lo hi : ℤ) : Prop :=
  lo ≤ ((m / n : ℕ) : ℤ) ∧ (upperSize n m : ℤ) ≤ hi

def DivisibleAdmissible (n m : ℕ) (lo hi : ℚ) : Prop :=
  0 ≤ lo ∧ lo ≤ (m : ℚ) / (n : ℚ) ∧ (m : ℚ) / (n : ℚ) ≤ hi

def IntegralFeasible {n m : ℕ} (lo hi : ℤ) (A : Allocation n m) : Prop :=
  ∀ i, lo ≤ ((bundle A i).card : ℤ) ∧ ((bundle A i).card : ℤ) ≤ hi

def FractionalFeasible {n m : ℕ} (lo hi : ℝ) (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧ (∀ g, ∑ i, x i g = 1) ∧
    ∀ i, lo ≤ ∑ g, x i g ∧ (∑ g, x i g) ≤ hi

def ParetoOptimal {n m : ℕ} (lo hi : ℝ) (v x : Fin n → Fin m → ℝ) : Prop :=
  ∀ y, FractionalFeasible lo hi y →
    ¬ ((∀ i, fractionalValue v x i ≤ fractionalValue v y i) ∧
      ∃ i, fractionalValue v x i < fractionalValue v y i)

def Supported {n m : ℕ} (lo hi : ℝ) (v x : Fin n → Fin m → ℝ)
    (weights : Fin n → ℝ) : Prop :=
  (∀ i, 0 < weights i) ∧ ∀ y, FractionalFeasible lo hi y →
    Optimization.weightedWelfare v weights y ≤ Optimization.weightedWelfare v weights x

def IntegralSolution {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) : Prop :=
  IntegralFeasible lo hi A ∧ IsEF11 (additiveAsBundleValue v) A ∧
    ParetoOptimal lo hi v (integralFractional A)

def DivisibleSolution {n m : ℕ} (lo hi : ℚ) (v x : Fin n → Fin m → ℝ) : Prop :=
  FractionalFeasible lo hi x ∧ IsDivisibleEF v x ∧ ParetoOptimal lo hi v x

def SupportedEF {n m : ℕ} (lo hi : ℚ) (v x : Fin n → Fin m → ℝ) : Prop :=
  FractionalFeasible lo hi x ∧ IsDivisibleEF v x ∧ ∃ weights, Supported lo hi v x weights

noncomputable def toReal {n m : ℕ} (v : Fin n → Fin m → ℚ) : Fin n → Fin m → ℝ :=
  fun i g => (v i g : ℝ)

/-- Complete canonical signed rational table followed by two self-delimiting bounds. -/
def inputBits {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi : ℚ) : List Bool :=
  rationalInstanceBits v ++ rationalEntryBits lo ++ rationalEntryBits hi

structure IntegralInput where
  n : ℕ
  m : ℕ
  positive : 0 < n
  values : Fin n → Fin m → ℚ
  lo : ℤ
  hi : ℤ
  admissible : Admissible n m lo hi

structure FractionalInput where
  n : ℕ
  m : ℕ
  positive : 0 < n
  values : Fin n → Fin m → ℚ
  lo : ℚ
  hi : ℚ
  admissible : DivisibleAdmissible n m lo hi

def IntegralInput.word (I : IntegralInput) : List Bool := inputBits I.values I.lo I.hi

def FractionalInput.word (I : FractionalInput) : List Bool := inputBits I.values I.lo I.hi

/-- The rational output is a concrete binary row-major sequence, with no hidden advice. -/
def fractionalOutput {n m : ℕ} (x : Fin n → Fin m → ℚ) : List Bool := rationalTableBits x


/-- Passing to the indicator matrix preserves both integer quotas exactly. -/
theorem integralFractional_feasible_iff {n m : ℕ} (lo hi : ℤ) (A : Allocation n m) :
    FractionalFeasible lo hi (integralFractional A) ↔ IntegralFeasible lo hi A := by
  constructor
  · intro hx i
    have h := hx.2.2 i
    rw [integralFractional_row] at h
    exact_mod_cast h
  · intro h
    refine ⟨integralFractional_nonneg A, integralFractional_column A, fun i => ?_⟩
    rw [integralFractional_row]
    exact_mod_cast h i

theorem exists_integralFeasible {n m : ℕ} (hn : 0 < n) (lo hi : ℤ)
    (h : Admissible n m lo hi) : ∃ A : Allocation n m, IntegralFeasible lo hi A := by
  obtain ⟨A, hA⟩ := exists_balanced_allocation n m hn
  obtain ⟨hl, hh⟩ := h
  have hceil : (m / n : ℕ) ≤ upperSize n m := by simp [upperSize]
  have hceil' : ((m / n : ℕ) : ℤ) ≤ (upperSize n m : ℤ) := by exact_mod_cast hceil
  refine ⟨A, fun i => ?_⟩
  rcases hA i with he | he <;> rw [he]
  · exact ⟨hl, hceil'.trans hh⟩
  · exact ⟨hl.trans hceil', hh⟩

theorem supported_paretoOptimal {n m : ℕ} {lo hi : ℝ} {v x : Fin n → Fin m → ℝ}
    {w : Fin n → ℝ} (h : Supported lo hi v x w) : ParetoOptimal lo hi v x := by
  intro y hy hdom
  obtain ⟨hweak, i, hstrict⟩ := hdom
  apply (not_lt_of_ge (h.2 y hy))
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_left (hweak j) (h.1 j).le
  · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hstrict (h.1 i)⟩

/-- The allocation polytope is compact for any common real bounds. -/
theorem fractionalFeasible_isCompact (n m : ℕ) (lo hi : ℝ) :
    IsCompact {x : Fin n → Fin m → ℝ | FractionalFeasible lo hi x} := by
  let X := Fin n → Fin m → ℝ
  have hcoord (i : Fin n) (g : Fin m) : Continuous (fun x : X => x i g) :=
    (continuous_apply g).comp (continuous_apply i)
  have hrow (i : Fin n) : Continuous (fun x : X => ∑ g : Fin m, x i g) :=
    continuous_finsetSum _ (fun g _ => hcoord i g)
  have hcol (g : Fin m) : Continuous (fun x : X => ∑ i : Fin n, x i g) :=
    continuous_finsetSum _ (fun i _ => hcoord i g)
  apply (isCompact_Icc (α := X) (a := 0) (b := 1)).of_isClosed_subset
  · simp only [FractionalFeasible, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun g =>
      isClosed_le continuous_const (hcoord i g)).inter
      ((isClosed_iInter fun g => isClosed_eq (hcol g) continuous_const).inter
        (isClosed_iInter fun i => (isClosed_le continuous_const (hrow i)).inter
          (isClosed_le (hrow i) continuous_const)))
  · rintro x ⟨hn, hc, _⟩
    refine ⟨hn, fun i g => ?_⟩
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin n => x j g) (fun j _ => hn j g) (Finset.mem_univ i)
    change x i g ≤ 1
    simpa [hc g] using hle

/-- The uniform allocation witnesses feasibility even when there are no items. -/
theorem uniform_fractionalFeasible {n m : ℕ} (hn : 0 < n) {lo hi : ℝ}
    (hlo : lo ≤ (m : ℝ) / n) (hhi : (m : ℝ) / n ≤ hi) :
    FractionalFeasible (n := n) (m := m) lo hi (fun _ _ => 1 / (n : ℝ)) := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun _ _ => by positivity, fun _ => ?_, fun _ => ?_⟩
  · simp [hne]
  · simpa [div_eq_mul_inv] using And.intro hlo hhi

theorem exists_welfare_max {n m : ℕ} (hn : 0 < n) {lo hi : ℝ}
    (hlo : lo ≤ (m : ℝ) / n) (hhi : (m : ℝ) / n ≤ hi)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) :
    ∃ x, FractionalFeasible lo hi x ∧ ∀ y, FractionalFeasible lo hi y →
      Optimization.weightedWelfare v w y ≤ Optimization.weightedWelfare v w x := by
  obtain ⟨x, hx, hm⟩ := (fractionalFeasible_isCompact n m lo hi).exists_isMaxOn
    ⟨_, uniform_fractionalFeasible hn hlo hhi⟩
    (Optimization.weightedWelfare_continuous v w).continuousOn
  exact ⟨x, hx, fun _ hy => hm hy⟩

end FairDivision.FE.MixedManna.Interval
