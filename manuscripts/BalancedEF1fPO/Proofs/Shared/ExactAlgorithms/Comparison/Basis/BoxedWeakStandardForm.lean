import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormNoRayObjectiveSearch
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.WeakInequalityBasisSearch

/-!
# Standard form for rational weak systems with bounded variables

A bounded variable is shifted by its given lower bound. One row slack
expresses each weak inequality and one upper slack expresses each upper
bound. The resulting standard-form matrix has no nonnegative null ray,
because every shifted variable appears in a nonnegative upper-bound row.
This is the generic algebra for Section 5's common-margin face test.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A weak rational system together with coordinatewise lower and upper
bounds. -/
def BoxedWeakFeasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (x : Fin c → ℚ) : Prop :=
  WeakFeasible A b x ∧ ∀ j, lo j ≤ x j ∧ x j ≤ hi j

/-- The shifted-variable, row-slack, and upper-slack matrix. -/
def boxedWeakSlackMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Matrix (Fin r ⊕ Fin c) (Fin c ⊕ (Fin r ⊕ Fin c)) ℚ
  | .inl i, .inl j => A i j
  | .inl i, .inr (.inl k) => if i = k then -1 else 0
  | .inl _, .inr (.inr _) => 0
  | .inr i, .inl j => if i = j then 1 else 0
  | .inr _, .inr (.inl _) => 0
  | .inr i, .inr (.inr j) => if i = j then 1 else 0

/-- Shifted right-hand sides of the weak and upper-bound rows. -/
def boxedWeakSlackRhs {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) : Fin r ⊕ Fin c → ℚ
  | .inl i => b i - ∑ j, A i j * lo j
  | .inr j => hi j - lo j

/-- Recover an original variable from its shifted coordinate. -/
def boxedWeakSlackDecode {r c : ℕ}
    (lo : Fin c → ℚ)
    (z : (Fin c ⊕ (Fin r ⊕ Fin c)) → ℚ) : Fin c → ℚ :=
  fun j => lo j + z (.inl j)

/-- The two kinds of standard-form row equations. -/
theorem boxedWeakSlackMatrix_mulVec {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (z : (Fin c ⊕ (Fin r ⊕ Fin c)) → ℚ) :
    (∀ i, (boxedWeakSlackMatrix A).mulVec z (.inl i) =
      (∑ j, A i j * z (.inl j)) - z (.inr (.inl i))) ∧
    (∀ j, (boxedWeakSlackMatrix A).mulVec z (.inr j) =
      z (.inl j) + z (.inr (.inr j))) := by
  constructor
  · intro i
    simp [boxedWeakSlackMatrix, Matrix.mulVec_apply_eq_sum,
      Fintype.sum_sum_type, eq_comm, sub_eq_add_neg]
  · intro j
    simp [boxedWeakSlackMatrix, Matrix.mulVec_apply_eq_sum,
      Fintype.sum_sum_type, eq_comm]

/-- A boxed standard-form solution satisfies the original weak system. -/
theorem boxedWeakSlackDecode_feasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (z : (Fin c ⊕ (Fin r ⊕ Fin c)) → ℚ)
    (hz : (∀ k, 0 ≤ z k) ∧
      (boxedWeakSlackMatrix A).mulVec z =
        boxedWeakSlackRhs A b lo hi) :
    BoxedWeakFeasible A b lo hi (boxedWeakSlackDecode lo z) := by
  constructor
  · intro i
    have heq := congrFun hz.2 (.inl i)
    rw [(boxedWeakSlackMatrix_mulVec A z).1 i] at heq
    have hs := hz.1 (.inr (.inl i))
    dsimp [boxedWeakSlackRhs] at heq
    dsimp [boxedWeakSlackDecode]
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  · intro j
    have heq := congrFun hz.2 (.inr j)
    rw [(boxedWeakSlackMatrix_mulVec A z).2 j] at heq
    have hx := hz.1 (.inl j)
    have hu := hz.1 (.inr (.inr j))
    dsimp [boxedWeakSlackRhs, boxedWeakSlackDecode] at *
    constructor <;> linarith

/-- Encode a boxed weak-system point into the shifted standard form. -/
def boxedWeakSlackEncode {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (x : Fin c → ℚ) :
    (Fin c ⊕ (Fin r ⊕ Fin c)) → ℚ
  | .inl j => x j - lo j
  | .inr (.inl i) => (∑ j, A i j * x j) - b i
  | .inr (.inr j) => hi j - x j

/-- Every boxed weak-system point has a standard-form encoding. -/
theorem boxedWeakSlackEncode_feasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (x : Fin c → ℚ)
    (hx : BoxedWeakFeasible A b lo hi x) :
    (∀ k, 0 ≤ boxedWeakSlackEncode A b lo hi x k) ∧
      (boxedWeakSlackMatrix A).mulVec
        (boxedWeakSlackEncode A b lo hi x) =
          boxedWeakSlackRhs A b lo hi := by
  constructor
  · intro k
    rcases k with j | i | j
    · exact sub_nonneg.mpr (hx.2 j).1
    · exact sub_nonneg.mpr (hx.1 i)
    · exact sub_nonneg.mpr (hx.2 j).2
  · funext row
    rcases row with i | j
    · rw [(boxedWeakSlackMatrix_mulVec A _).1 i]
      simp [boxedWeakSlackEncode, boxedWeakSlackRhs,
        Finset.sum_sub_distrib, mul_sub]
    · rw [(boxedWeakSlackMatrix_mulVec A _).2 j]
      simp [boxedWeakSlackEncode, boxedWeakSlackRhs]

/-- The upper rows annihilate shifted and upper-slack nonnegative null
directions; then the weak rows annihilate their row slacks. -/
theorem boxedWeakSlackMatrix_no_nonnegative_null {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (d : (Fin c ⊕ (Fin r ⊕ Fin c)) → ℚ)
    (hd : (boxedWeakSlackMatrix A).mulVec d = 0)
    (hdnonneg : ∀ j, 0 ≤ d j) : d = 0 := by
  have hleft (j : Fin c) : d (.inl j) = 0 := by
    have hj := congrFun hd (.inr j)
    rw [(boxedWeakSlackMatrix_mulVec A d).2 j] at hj
    simp only [Pi.zero_apply] at hj
    have hshift := hdnonneg (.inl j)
    have hupper := hdnonneg (.inr (.inr j))
    linarith
  have hupper (j : Fin c) : d (.inr (.inr j)) = 0 := by
    have hj := congrFun hd (.inr j)
    rw [(boxedWeakSlackMatrix_mulVec A d).2 j, hleft j] at hj
    simpa using hj
  have hrow (i : Fin r) : d (.inr (.inl i)) = 0 := by
    have hi := congrFun hd (.inl i)
    rw [(boxedWeakSlackMatrix_mulVec A d).1 i] at hi
    simp [hleft] at hi
    simpa using hi
  funext j
  rcases j with j | i | j
  · exact hleft j
  · exact hrow i
  · exact hupper j

/-- The signed row-slack and upper-slack columns span all row vectors. -/
theorem boxedWeakSlackMatrix_span {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Submodule.span ℚ (Set.range (boxedWeakSlackMatrix A).col) = ⊤ := by
  classical
  apply top_unique
  intro v _
  rw [← Matrix.range_mulVecLin]
  let z : (Fin c ⊕ (Fin r ⊕ Fin c)) → ℚ
    | .inl _ => 0
    | .inr (.inl i) => -v (.inl i)
    | .inr (.inr j) => v (.inr j)
  refine ⟨z, ?_⟩
  funext row
  rcases row with i | j
  · change (boxedWeakSlackMatrix A).mulVec z (.inl i) = v (.inl i)
    rw [(boxedWeakSlackMatrix_mulVec A z).1 i]
    simp [z]
  · change (boxedWeakSlackMatrix A).mulVec z (.inr j) = v (.inr j)
    rw [(boxedWeakSlackMatrix_mulVec A z).2 j]
    simp [z]

end FairDivision.FE
