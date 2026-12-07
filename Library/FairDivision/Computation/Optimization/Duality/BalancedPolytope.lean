import FairDivision.Finite.BalancedExistence
import FairDivision.Finite.Fractional

/-!
# The balanced fractional feasible set

The FE manuscript optimizes over complete fractional allocations whose row
masses lie between the two adjacent integral bundle sizes. We first record
nonemptiness and convexity independently of any valuation.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The balanced fractional allocation polytope as a set of matrices. -/
def balancedFractionalSet (n m : ℕ) : Set (Fin n → Fin m → ℝ) :=
  {x | IsBalancedFractional x}

/-- A valuation-free balanced integral allocation proves nonemptiness of the
fractional feasible set. -/
theorem balancedFractionalSet_nonempty (n m : ℕ) (hn : 0 < n) :
    (balancedFractionalSet n m).Nonempty := by
  obtain ⟨A, hA⟩ := exists_balanced_allocation n m hn
  exact ⟨integralFractional A, balanced_integral_fractional A hA⟩

/-- The feasible set is convex, including for signed item values because
valuations do not enter its constraints. -/
theorem balancedFractionalSet_convex (n m : ℕ) :
    Convex ℝ (balancedFractionalSet n m) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxnonneg, hxcol, hxrow⟩ := hx
  obtain ⟨hynonneg, hycol, hyrow⟩ := hy
  constructor
  · intro i g
    change 0 ≤ a * x i g + b * y i g
    exact add_nonneg (mul_nonneg ha (hxnonneg i g))
      (mul_nonneg hb (hynonneg i g))
  · constructor
    · intro g
      change ∑ i : Fin n, (a * x i g + b * y i g) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hxcol, hycol]
      nlinarith
    · intro i
      change ((m / n : ℕ) : ℝ) ≤
        ∑ g : Fin m, (a * x i g + b * y i g) ∧
        (∑ g : Fin m, (a * x i g + b * y i g)) ≤
          ((m / n : ℕ) : ℝ) + 1
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      obtain ⟨hxlo, hxhi⟩ := hxrow i
      obtain ⟨hylo, hyhi⟩ := hyrow i
      constructor <;> nlinarith

/-- The balanced fractional feasible set is closed in the finite matrix space. -/
theorem balancedFractionalSet_isClosed (n m : ℕ) :
    IsClosed (balancedFractionalSet n m) := by
  let X := Fin n → Fin m → ℝ
  have hcoord (i : Fin n) (g : Fin m) :
      Continuous (fun x : X => x i g) :=
    (continuous_apply g).comp (continuous_apply i)
  have hrow (i : Fin n) :
      Continuous (fun x : X => ∑ g : Fin m, x i g) :=
    continuous_finsetSum _ (fun g _ => hcoord i g)
  have hcol (g : Fin m) :
      Continuous (fun x : X => ∑ i : Fin n, x i g) :=
    continuous_finsetSum _ (fun i _ => hcoord i g)
  have hnonneg : IsClosed {x : X | ∀ i g, 0 ≤ x i g} := by
    simpa only [Set.setOf_forall] using
      (isClosed_iInter fun i : Fin n =>
        isClosed_iInter fun g : Fin m =>
          isClosed_le continuous_const (hcoord i g))
  have hcolumns : IsClosed {x : X | ∀ g, ∑ i : Fin n, x i g = 1} := by
    simpa only [Set.setOf_forall] using
      (isClosed_iInter fun g : Fin m => isClosed_eq (hcol g) continuous_const)
  have hrows : IsClosed {x : X | ∀ i,
      ((m / n : ℕ) : ℝ) ≤ ∑ g : Fin m, x i g ∧
      (∑ g : Fin m, x i g) ≤ ((m / n : ℕ) : ℝ) + 1} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and] using
      (isClosed_iInter fun i : Fin n =>
        (isClosed_le continuous_const (hrow i)).inter
          (isClosed_le (hrow i) continuous_const))
  have heq : balancedFractionalSet n m =
      {x : X | ∀ i g, 0 ≤ x i g} ∩
      {x : X | ∀ g, ∑ i : Fin n, x i g = 1} ∩
      {x : X | ∀ i,
        ((m / n : ℕ) : ℝ) ≤ ∑ g : Fin m, x i g ∧
        (∑ g : Fin m, x i g) ≤ ((m / n : ℕ) : ℝ) + 1} := by
    ext x
    simp only [balancedFractionalSet, IsBalancedFractional, Set.mem_inter_iff,
      Set.mem_ofPred_eq, and_assoc]
    rfl
  rw [heq]
  exact (hnonneg.inter hcolumns).inter hrows

/-- Every feasible matrix lies in the unit cube, so the closed feasible
polytope is compact. -/
theorem balancedFractionalSet_isCompact (n m : ℕ) :
    IsCompact (balancedFractionalSet n m) := by
  have hsub : balancedFractionalSet n m ⊆
      Set.Icc (0 : Fin n → Fin m → ℝ) 1 := by
    intro x hx
    obtain ⟨hxnonneg, hxcol, _⟩ := hx
    constructor
    · intro i g
      exact hxnonneg i g
    · intro i g
      have hle : x i g ≤ ∑ j : Fin n, x j g :=
        Finset.single_le_sum (fun j _ => hxnonneg j g) (Finset.mem_univ i)
      rw [hxcol g] at hle
      exact hle
  exact (isCompact_Icc).of_isClosed_subset
    (balancedFractionalSet_isClosed n m) hsub

end FairDivision.Optimization
