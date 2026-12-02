import BalancedFairDivision.Addendum.Definitions

/-!
# Pools, ordered roundings, and their witnesses for heterogeneous EF[1,1]

The pool and rounding orders are coordinatewise. The first coordinate is
inclusion of real stocks or slot intervals, and the second orders dummy
credits. Witnesses are compared against the same score vector throughout
the construction and completion.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeModel

open scoped BigOperators

/-- An admissible pool carries a set of real items and at most one dummy credit. -/
abbrev Pool (m short : ℕ) :=
  {pool : Finset (Fin m) × Fin 2 // HasAtMostIntervals 2 pool.1 ∧
    short ≤ pool.1.card + (pool.2 : ℕ)}

noncomputable instance (m short : ℕ) : Fintype (Pool m short) := Fintype.ofFinite _

/-- A rounding consists of disjoint item intervals in column order with enough items at each
position, counting dummy credits. The subtype order is inclusion in all columns and credits. -/
abbrev OrderedRounding {n columns : ℕ} (m short dummy : ℕ) (label : Fin columns → Fin n) :=
  {state : (Fin columns → Finset (Fin m)) × (Fin n → Fin 2) //
    (∀ c, HasAtMostIntervals 1 (state.1 c)) ∧
    (∀ c c', c < c' → ∀ g ∈ state.1 c, ∀ g' ∈ state.1 c', g < g') ∧
    (∀ position, short ≤ (∑ c, if label c = position then (state.1 c).card else 0) +
      (state.2 position : ℕ)) ∧
    (∑ position, (state.2 position : ℕ)) ≤ dummy}

noncomputable instance {n columns : ℕ} (m short dummy : ℕ) (label : Fin columns → Fin n) :
    Fintype (OrderedRounding m short dummy label) := Fintype.ofFinite _

/-- A single bundle has all lower comparisons and an upper comparison for its chosen owner.
The residual bounds are the TeX query witnesses for the three-interval result. -/
def PoolComparisons {n m q : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (owner : Fin n)
    (score : Fin n → ℝ) (B : Finset (Fin m)) : Prop :=
  let valid := fun D => CanDelete 1 D B ∧ HasAtMostIntervals 2 (B \ D) ∧
    q - 2 ≤ (B \ D).card ∧ (B \ D).card ≤ q - 1
  (∀ i, ∃ D, valid D ∧ v i (B \ D) ≤ score i) ∧
  ∃ D, valid D ∧ score owner ≤ v owner (B \ D)

/-- The owner may use a short bundle or a full bundle, with a certified shortening
when a full bundle contains no dummy. -/
def PoolChoice {n m q : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (owner : Fin n)
    (score : Fin n → ℝ) (pool : Pool m (q - 1)) : Prop :=
  ∃ (B : Finset (Fin m)) (used : Fin 2), B ⊆ pool.val.1 ∧ used ≤ pool.val.2 ∧
    HasAtMostIntervals 2 B ∧
    ((B.card + (used : ℕ) = q - 1 ∧ v owner B = score owner ∧ ∀ i, v i B ≤ score i) ∨
     (B.card + (used : ℕ) = q ∧ PoolComparisons (q := q) v owner score B ∧
      (used = 0 → ∃ g ∈ B, HasAtMostIntervals 2 (B.erase g) ∧
        PoolComparisons (q := q) v owner score (B.erase g))))

end FairDivision.BF.Addendum.ItemsThreeModel
