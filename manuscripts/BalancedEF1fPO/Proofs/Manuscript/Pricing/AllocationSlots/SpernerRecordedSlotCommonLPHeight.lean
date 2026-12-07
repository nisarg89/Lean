import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonLPAffine
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotBranchBits
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotQueryEvaluationBits
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScalingBits
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic

/-!
# Uniform integer standard form and mesh for the actual common-label LP

Denominators are cleared after introducing the standard-form slacks. This
order matters: the coincidence coordinate remains `t`, rather than becoming
`denominator * t`. The uniform height and mesh depend on the original table
and six fixed parameters; no chosen active set, slot assignment, branch,
query vertex or LP solution appears in either bound.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRecordedSlotCommonLP

open FairDivision.FE

private theorem common_bits_neg (a : ℚ) : sparseRatBits (-a) = sparseRatBits a := by
  simp [sparseRatBits]

private theorem common_bits_sub (a b : ℚ) :
    sparseRatBits (a - b) ≤ 1 + 2 * (sparseRatBits a + sparseRatBits b) := by
  simpa only [sub_eq_add_neg, common_bits_neg] using sparseRatAdd_bits a (-b)

def entryBits {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  1 + 4 * spernerRecordedSlotQueryBitBudget v rho eps lam M₀ gamma delta

/-- Constants are either query constants, signed branch constants, two
label constants subtracted, or the literal simplex/objective constants. -/
theorem constant_bits {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (r : Row n m) :
    sparseRatBits (constant hn hmn v rho eps lam M₀ gamma delta T r) ≤
      entryBits v rho eps lam M₀ gamma delta := by
  have hB : 1 ≤ spernerRecordedSlotQueryBitBudget v rho eps lam M₀ gamma delta := by
    unfold spernerRecordedSlotQueryBitBudget
    omega
  have hBudget : spernerRecordedSlotQueryBitBudget v rho eps lam M₀ gamma delta ≤
      entryBits v rho eps lam M₀ gamma delta := by
    unfold entryBits
    omega
  have hQ := spernerRecordedSlotQueryPolynomialHeight v rho eps lam M₀ gamma delta
  have hF := spernerRecordedSlotBranchPolynomialHeight hn hmn v rho eps lam M₀ gamma delta
  cases r with
  | region i r =>
      cases r with
      | query r =>
          change sparseRatBits (spernerRecordedSlotQueryAugmented
            (T i).base v rho eps lam M₀ r none) ≤ _
          exact (hQ (T i).base r none).trans hBudget
      | branch a b =>
          have h := (hF (T i) a b a).1
          change sparseRatBits (if a = b then 0 else
            if (T i).flowBranch a b then
              (shiftedFlowArgumentAffine rho gamma delta
                ((T i).residual hn hmn v) a b).eval (fun _ => 0)
            else -(shiftedFlowArgumentAffine rho gamma delta
              ((T i).residual hn hmn v) a b).eval (fun _ => 0)) ≤ _
          simp only [RationalAffine.eval, mul_zero, Finset.sum_const_zero, add_zero]
          split_ifs <;> (try rw [common_bits_neg])
          all_goals first
            | exact h.trans hBudget
            | norm_num [sparseRatBits, entryBits]
      | label k =>
          have hi := (hF (T i) i i i).2.2.1
          have hk := (hF (T i) k k k).2.2.1
          have hs := common_bits_sub
            ((T i).divergenceAffine hn hmn v rho gamma delta k).constant
            ((T i).divergenceAffine hn hmn v rho gamma delta i).constant
          change sparseRatBits
            (((T i).divergenceAffine hn hmn v rho gamma delta k).eval (fun _ => 0) -
              ((T i).divergenceAffine hn hmn v rho gamma delta i).eval (fun _ => 0)) ≤ _
          simp only [RationalAffine.eval, mul_zero, Finset.sum_const_zero, add_zero]
          unfold entryBits
          omega
  | objectiveNonnegative | simplexNonnegative _ _ | simplexLower _ | simplexUpper _ | coincidence _ _ _ =>
      norm_num [constant, rowSlack, objectiveVar, weights, sparseRatBits, entryBits]
      all_goals omega


/-- The coefficient at an unused copy is zero. At the named copy it is
exactly the underlying query/branch coefficient; label rows subtract two
such coefficients. -/
theorem coefficient_bits {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (r : Row n m) (c : Var n m) :
    sparseRatBits (coefficient hn hmn v rho eps lam M₀ gamma delta T r c) ≤
      entryBits v rho eps lam M₀ gamma delta := by
  have hB : 1 ≤ spernerRecordedSlotQueryBitBudget v rho eps lam M₀ gamma delta := by
    unfold spernerRecordedSlotQueryBitBudget
    omega
  have hBudget : spernerRecordedSlotQueryBitBudget v rho eps lam M₀ gamma delta ≤
      entryBits v rho eps lam M₀ gamma delta := by
    unfold entryBits
    omega
  have hQ := spernerRecordedSlotQueryPolynomialHeight v rho eps lam M₀ gamma delta
  have hF := spernerRecordedSlotBranchPolynomialHeight hn hmn v rho eps lam M₀ gamma delta
  have hZeroWeights (i : Fin n) :
      weights (fun _ : Var n m => 0) i = (fun _ : Fin n => 0) := rfl
  have hZeroLocal (i : Fin n) :
      localVector (fun _ : Var n m => 0) i =
        (fun _ : SpernerRecordedSlotQueryVar n m => 0) := rfl
  have hObjectiveWeights (i : Fin n) :
      weights (finiteRationalBasis (.inl () : Var n m)) i = (fun _ : Fin n => 0) := by
    funext k
    simp [weights, finiteRationalBasis]
  have hObjectiveLocal (i : Fin n) :
      localVector (finiteRationalBasis (.inl () : Var n m)) i =
        (fun _ : SpernerRecordedSlotQueryVar n m => 0) := by
    funext q
    simp [localVector, finiteRationalBasis]
  have hLocalBasis (i : Fin n) (q : SpernerRecordedSlotQueryVar n m) :
      localVector (finiteRationalBasis (.inr (i,q) : Var n m)) i = finiteRationalBasis q := by
    funext a
    simp [localVector, finiteRationalBasis]
  have hQPWeights (i : Fin n) (a : SpernerQPVar n m) :
      weights (finiteRationalBasis (.inr (i, .qp a) : Var n m)) i = (fun _ : Fin n => 0) := by
    funext k
    simp [weights, finiteRationalBasis]
  have hKKTWeights (i : Fin n) (a : SpernerQPRow n m) :
      weights (finiteRationalBasis (.inr (i, .kktMultiplier a) : Var n m)) i =
        (fun _ : Fin n => 0) := by
    funext k
    simp [weights, finiteRationalBasis]
  have hSlotWeights (i : Fin n) (a : SpernerRecordedSlotLPRow n m) :
      weights (finiteRationalBasis (.inr (i, .slotMultiplier a) : Var n m)) i =
        (fun _ : Fin n => 0) := by
    funext k
    simp [weights, finiteRationalBasis]
  cases r with
  | region i r =>
      cases c with
      | inl u =>
          cases u
          simp only [coefficient, constant, rowSlack, auxiliary,
            hObjectiveWeights, hZeroWeights, hObjectiveLocal, hZeroLocal, sub_self]
          norm_num [sparseRatBits, entryBits]
          all_goals omega
      | inr iq =>
          rcases iq with ⟨j,q⟩
          by_cases hji : j = i
          · subst j
            cases r with
            | query r =>
                change sparseRatBits
                  (spernerRecordedSlotQueryRowAt (T i).base v rho eps lam M₀ r
                    (localVector (finiteRationalBasis (.inr (i,q))) i) -
                   spernerRecordedSlotQueryRowAt (T i).base v rho eps lam M₀ r
                    (localVector (fun _ : Var n m => 0) i)) ≤ _
                rw [hLocalBasis, hZeroLocal]
                change sparseRatBits (spernerRecordedSlotQueryAugmented
                  (T i).base v rho eps lam M₀ r (some q)) ≤ _
                exact (hQ (T i).base r (some q)).trans hBudget
            | branch a b =>
                cases q with
                | weight k =>
                    have h := (hF (T i) a b k).2.1
                    have heq : coefficient hn hmn v rho eps lam M₀ gamma delta T
                        (.region i (.branch a b)) (.inr (i, .weight k)) =
                        if a = b then 0 else
                          if (T i).flowBranch a b then
                            (shiftedFlowArgumentAffine rho gamma delta
                              ((T i).residual hn hmn v) a b).coefficient k
                          else -(shiftedFlowArgumentAffine rho gamma delta
                            ((T i).residual hn hmn v) a b).coefficient k := by
                      simp only [coefficient, constant, rowSlack,
                        spernerRecordedSlotCommonRowSlack, weights,
                        finiteRationalBasis, RationalAffine.eval]
                      split_ifs <;> simp_all <;> ring
                    rw [heq]
                    split_ifs <;> (try rw [common_bits_neg])
                    all_goals first
                      | exact h.trans hBudget
                      | norm_num [sparseRatBits, entryBits]
                | qp a | kktMultiplier a | slotMultiplier a =>
                    simp only [coefficient, constant, rowSlack,
                      spernerRecordedSlotCommonRowSlack, hQPWeights, hKKTWeights,
                      hSlotWeights, hZeroWeights, sub_self]
                    norm_num [sparseRatBits, entryBits]
                    all_goals omega
            | label k =>
                cases q with
                | weight l =>
                    have hk := (hF (T i) k k l).2.2.2
                    have hi := (hF (T i) i i l).2.2.2
                    have hs := common_bits_sub
                      (((T i).divergenceAffine hn hmn v rho gamma delta k).coefficient l)
                      (((T i).divergenceAffine hn hmn v rho gamma delta i).coefficient l)
                    have heq : coefficient hn hmn v rho eps lam M₀ gamma delta T
                        (.region i (.label k)) (.inr (i, .weight l)) =
                        ((T i).divergenceAffine hn hmn v rho gamma delta k).coefficient l -
                        ((T i).divergenceAffine hn hmn v rho gamma delta i).coefficient l := by
                      simp [coefficient, constant, rowSlack,
                        spernerRecordedSlotCommonRowSlack, RationalAffine.eval,
                        weights, finiteRationalBasis]
                      ring
                    rw [heq]
                    unfold entryBits
                    omega
                | qp a | kktMultiplier a | slotMultiplier a =>
                    simp only [coefficient, constant, rowSlack,
                      spernerRecordedSlotCommonRowSlack, hQPWeights, hKKTWeights,
                      hSlotWeights, hZeroWeights, sub_self]
                    norm_num [sparseRatBits, entryBits]
                    all_goals omega
          · have hlocal : localVector (finiteRationalBasis (.inr (j,q))) i = fun _ => 0 := by
              funext a
              simp [localVector, finiteRationalBasis, hji, Ne.symm hji]
            have hweights : weights (finiteRationalBasis (.inr (j,q))) i = fun _ => 0 := by
              funext a
              simp [weights, finiteRationalBasis, hji, Ne.symm hji]
            simp only [coefficient, constant, rowSlack, auxiliary,
              hlocal, hweights, hZeroLocal, hZeroWeights, sub_self]
            norm_num [sparseRatBits, entryBits]
            all_goals omega
  | simplexLower label | simplexUpper label =>
      cases c with
      | inl u =>
          cases u
          norm_num [coefficient, constant, rowSlack, weights, objectiveVar,
            finiteRationalBasis, sparseRatBits, entryBits]
          all_goals omega
      | inr iq =>
          rcases iq with ⟨l,q⟩
          by_cases hlabel : label = l
          · subst l
            cases q <;>
              simp [coefficient, constant, rowSlack, weights, objectiveVar,
                finiteRationalBasis, eq_comm, Finset.sum_ite_eq, Finset.sum_ite_eq']
            all_goals norm_num [sparseRatBits, entryBits]
            all_goals omega
          · cases q <;>
              simp [coefficient, constant, rowSlack, weights, objectiveVar,
                finiteRationalBasis, hlabel, Ne.symm hlabel, eq_comm,
                Finset.sum_ite_eq, Finset.sum_ite_eq']
            all_goals norm_num [sparseRatBits, entryBits]
            all_goals omega
  | objectiveNonnegative | simplexNonnegative _ _ | coincidence _ _ _ =>
      cases c with
      | inl u =>
          cases u
          norm_num [coefficient, constant, rowSlack, weights, objectiveVar,
            finiteRationalBasis, sparseRatBits, entryBits]
          all_goals omega
      | inr iq =>
          rcases iq with ⟨l,q⟩
          cases q <;>
            simp [coefficient, constant, rowSlack, weights, objectiveVar,
              finiteRationalBasis, eq_comm, Finset.sum_ite_eq, Finset.sum_ite_eq']
          all_goals try split_ifs
          all_goals norm_num [sparseRatBits, entryBits]
          all_goals omega


abbrev rows (n m : ℕ) := Fintype.card (Row n m)
abbrev freeColumns (n m : ℕ) := Fintype.card (Var n m)
abbrev columns (n m : ℕ) := freeColumns n m + freeColumns n m + rows n m

/-- The actual standard equality matrix and appended RHS, before clearing. -/
noncomputable def augmented {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) :
    Matrix (Fin (rows n m)) (Option (Fin (columns n m))) ℚ :=
  fun r c => match c with
    | none => rhs hn hmn v rho eps lam M₀ gamma delta T r
    | some c => weakSlackFinMatrix (matrix hn hmn v rho eps lam M₀ gamma delta T) r c

theorem augmented_bits {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (r : Fin (rows n m)) (c : Option (Fin (columns n m))) :
    sparseRatBits (augmented hn hmn v rho eps lam M₀ gamma delta T r c) ≤
      entryBits v rho eps lam M₀ gamma delta := by
  cases c with
  | none =>
      simpa only [augmented, rhs, common_bits_neg] using
        constant_bits hn hmn v rho eps lam M₀ gamma delta T (rowEquiv n m r)
  | some c =>
      cases hc : weakSlackFinEquiv (rows n m) (freeColumns n m) c with
      | inl q =>
          cases q with
          | inl j =>
              simpa [augmented, weakSlackFinMatrix, hc, weakSlackMatrix, matrix] using
                coefficient_bits hn hmn v rho eps lam M₀ gamma delta T
                  (rowEquiv n m r) (varEquiv n m j)
          | inr j =>
              simpa [augmented, weakSlackFinMatrix, hc, weakSlackMatrix, matrix,
                common_bits_neg] using coefficient_bits hn hmn v rho eps lam M₀ gamma delta T
                  (rowEquiv n m r) (varEquiv n m j)
      | inr j =>
          simp only [augmented, weakSlackFinMatrix, Matrix.submatrix_apply,
            hc, weakSlackMatrix]
          split_ifs <;> norm_num [sparseRatBits]
          all_goals unfold entryBits spernerRecordedSlotQueryBitBudget; omega

/-- Uniform entry count and integer magnitude exponent. Neither contains T. -/
def augmentedEntries (n m : ℕ) : ℕ := rows n m * (columns n m + 1)
def integerBits {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  2 + (augmentedEntries n m + 1) * entryBits v rho eps lam M₀ gamma delta

def integerBound {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  2 ^ integerBits v rho eps lam M₀ gamma delta

noncomputable def denominator {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) : ℕ :=
  (augmented hn hmn v rho eps lam M₀ gamma delta T).den

noncomputable def integerMatrix {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) :
    Matrix (Fin (rows n m)) (Fin (columns n m)) ℤ :=
  fun r c => (augmented hn hmn v rho eps lam M₀ gamma delta T).num r (some c)

noncomputable def integerRhs {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) : Fin (rows n m) → ℤ :=
  fun r => (augmented hn hmn v rho eps lam M₀ gamma delta T).num r none

/-- Exact positive scaling, including every slack column and the RHS. -/
theorem integer_entry_eq {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (r : Fin (rows n m)) (c : Option (Fin (columns n m))) :
    ((augmented hn hmn v rho eps lam M₀ gamma delta T).num r c : ℚ) =
      (denominator hn hmn v rho eps lam M₀ gamma delta T : ℚ) *
        augmented hn hmn v rho eps lam M₀ gamma delta T r c := by
  let M := augmented hn hmn v rho eps lam M₀ gamma delta T
  have hD : (M.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.den_ne_zero
  simpa only [denominator, mul_comm] using
    (div_eq_iff hD).mp (Matrix.num_div_den M r c)

/-- Clearing equality rows preserves the original standard-form solutions. -/
theorem integer_standard_feasible_iff {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (z : Fin (columns n m) → ℚ) :
    StandardFeasible ((integerMatrix hn hmn v rho eps lam M₀ gamma delta T).map
      (Int.castRingHom ℚ)) (fun r => (integerRhs hn hmn v rho eps lam M₀ gamma delta T r : ℚ)) z ↔
    StandardFeasible (weakSlackFinMatrix (matrix hn hmn v rho eps lam M₀ gamma delta T))
      (rhs hn hmn v rho eps lam M₀ gamma delta T) z := by
  have hD : (denominator hn hmn v rho eps lam M₀ gamma delta T : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matrix.den_ne_zero _)
  have hrow (r : Fin (rows n m)) :
      (((integerMatrix hn hmn v rho eps lam M₀ gamma delta T).map (Int.castRingHom ℚ)).mulVec z r =
        (integerRhs hn hmn v rho eps lam M₀ gamma delta T r : ℚ)) ↔
      ((weakSlackFinMatrix (matrix hn hmn v rho eps lam M₀ gamma delta T)).mulVec z r =
        rhs hn hmn v rho eps lam M₀ gamma delta T r) := by
    change
      ((∑ j : Fin (columns n m),
        ((augmented hn hmn v rho eps lam M₀ gamma delta T).num r (some j) : ℚ) * z j) =
          ((augmented hn hmn v rho eps lam M₀ gamma delta T).num r none : ℚ)) ↔
      ((∑ j : Fin (columns n m),
        weakSlackFinMatrix (matrix hn hmn v rho eps lam M₀ gamma delta T) r j * z j) =
          rhs hn hmn v rho eps lam M₀ gamma delta T r)
    simp_rw [integer_entry_eq]
    simp only [augmented, mul_assoc, ← Finset.mul_sum]
    constructor
    · exact fun h => mul_left_cancel₀ hD h
    · exact fun h => congrArg (fun q =>
        (denominator hn hmn v rho eps lam M₀ gamma delta T : ℚ) * q) h
  simp only [StandardFeasible, funext_iff]
  exact and_congr_right (fun _ => forall_congr' hrow)


/-- The matrix denominator has polynomial binary length in the entry
count and the common coefficient bit bound. -/
theorem denominator_size {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) :
    (denominator hn hmn v rho eps lam M₀ gamma delta T).size ≤
      1 + augmentedEntries n m * entryBits v rho eps lam M₀ gamma delta := by
  let M := augmented hn hmn v rho eps lam M₀ gamma delta T
  let I := Fin (rows n m) × Option (Fin (columns n m))
  have hpos : 0 < ∏ p : I, (M p.1 p.2).den := Finset.prod_pos (fun p _ => (M p.1 p.2).den_pos)
  have hdvd : M.den ∣ ∏ p : I, (M p.1 p.2).den := Finset.lcm_dvd_prod _ _
  have hden := Nat.size_le_size (Nat.le_of_dvd hpos hdvd)
  have hprod := natSize_finset_prod_le_one_add_sum Finset.univ
    (fun p : I => (M p.1 p.2).den)
  have hsum : (∑ p : I, (M p.1 p.2).den.size) ≤
      augmentedEntries n m * entryBits v rho eps lam M₀ gamma delta := by
    calc
      _ ≤ ∑ _p : I, entryBits v rho eps lam M₀ gamma delta := by
        apply Finset.sum_le_sum
        intro p _
        have h := augmented_bits hn hmn v rho eps lam M₀ gamma delta T p.1 p.2
        change sparseRatBits (M p.1 p.2) ≤ entryBits v rho eps lam M₀ gamma delta at h
        exact (Nat.le_add_left (M p.1 p.2).den.size
          (M p.1 p.2).num.natAbs.size).trans h
      _ = _ := by simp [I, augmentedEntries, Fintype.card_prod]
  change M.den.size ≤ _
  exact hden.trans (hprod.trans (Nat.add_le_add_left hsum 1))


/-- Uniform integer entry bound for every possible recorded label family. -/
theorem integer_matrix_bound {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (r : Fin (rows n m)) (c : Fin (columns n m)) :
    |integerMatrix hn hmn v rho eps lam M₀ gamma delta T r c| ≤
      (integerBound v rho eps lam M₀ gamma delta : ℤ) := by
  let M := augmented hn hmn v rho eps lam M₀ gamma delta T
  let K := entryBits v rho eps lam M₀ gamma delta
  let D := denominator hn hmn v rho eps lam M₀ gamma delta T
  have hq := augmented_bits hn hmn v rho eps lam M₀ gamma delta T r (some c)
  have hden := denominator_size hn hmn v rho eps lam M₀ gamma delta T
  have hnum : (M.num r (some c)).natAbs ≤ D * (M r (some c)).num.natAbs := by
    let q := M r (some c)
    have hdiv : q.den ∣ D := by
      change (M r (some c)).den ∣ M.den
      exact (Matrix.den_dvd_iff.mp (dvd_refl M.den)) r (some c)
    obtain ⟨k,hk⟩ := hdiv
    have hkLe : k ≤ D := by
      rw [hk]
      simpa using Nat.mul_le_mul_right k q.den_pos
    have hNum : M.num r (some c) = q.num * (k : ℤ) := by
      change (((D : ℚ) * q).num) = _
      rw [hk]
      have hValue : ((((q.den * k : ℕ) : ℚ) * q)) =
          (((q.num * (k : ℤ) : ℤ) : ℚ)) := by
        calc
          ((((q.den * k : ℕ) : ℚ) * q)) =
              (k : ℚ) * (q * (q.den : ℚ)) := by
            push_cast
            ring
          _ = (((q.num * (k : ℤ) : ℤ) : ℚ)) := by
            rw [Rat.mul_den_eq_num]
            push_cast
            ring
      rw [hValue, Rat.num_intCast]
    rw [hNum]
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      q.num.natAbs * k ≤ q.num.natAbs * D := Nat.mul_le_mul_left _ hkLe
      _ = D * q.num.natAbs := Nat.mul_comm _ _
  have hs := Nat.size_le_size hnum
  have hp := natSize_mul_le D (M r (some c)).num.natAbs
  have hqnum : (M r (some c)).num.natAbs.size ≤ K := by
    change sparseRatBits (M r (some c)) ≤ K at hq
    exact (Nat.le_add_right _ _).trans hq
  have hsmall : (M.num r (some c)).natAbs.size ≤
      1 + (augmentedEntries n m + 1) * K := by
    change D.size ≤ 1 + augmentedEntries n m * K at hden
    calc
      (M.num r (some c)).natAbs.size ≤ D.size + (M r (some c)).num.natAbs.size :=
        hs.trans hp
      _ ≤ (1 + augmentedEntries n m * K) + K := Nat.add_le_add hden hqnum
      _ = 1 + (augmentedEntries n m + 1) * K := by ring
  have hpow := (Nat.lt_size_self (M.num r (some c)).natAbs).trans_le
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hsmall)
  have hfinal : (M.num r (some c)).natAbs ≤ integerBound v rho eps lam M₀ gamma delta := by
    exact hpow.le.trans (by unfold integerBound integerBits K; gcongr <;> omega)
  change |M.num r (some c)| ≤ _
  rw [← Int.natCast_natAbs]
  exact_mod_cast hfinal


/-- The actual instance-only mesh used in the Sperner graph. -/
def mesh {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  spernerMeshScale n (gramGapDenominator (rows n m) (integerBound v rho eps lam M₀ gamma delta))

theorem mesh_pos {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : 0 < mesh v rho eps lam M₀ gamma delta :=
  spernerMeshScale_pos _ _

theorem mesh_below_gap {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) :
    (2 * (n : ℚ)) / (mesh v rho eps lam M₀ gamma delta : ℚ) <
      1 / (gramGapDenominator (rows n m) (integerBound v rho eps lam M₀ gamma delta) : ℚ) :=
  gramSpernerMesh_below_gap _ _ _

/-- Explicit bit budget; finite row/column counts are functions of n,m only. -/
theorem mesh_size {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) :
    (mesh v rho eps lam M₀ gamma delta).size ≤
      6 + n.size + rows n m * (rows n m +
        (2 + (rows n m).size + 2 * (integerBits v rho eps lam M₀ gamma delta + 1))) := by
  have h := natSize_gramSpernerMesh_le n (rows n m) (integerBound v rho eps lam M₀ gamma delta)
  simpa only [mesh, integerBound, Nat.size_pow] using h

end FairDivision.FE.SpernerRecordedSlotCommonLP
