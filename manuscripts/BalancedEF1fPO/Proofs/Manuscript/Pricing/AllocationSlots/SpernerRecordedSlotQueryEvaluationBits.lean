import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotQueryHeightReduction
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotValueCoefficients
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotScoreBasisBits
import Mathlib.Tactic

/-!
# Uniform binary height of every recorded-slot query row

The zero/basis evaluation used to extract a row contains at most one nonzero
continuous coordinate. In particular, a KKT or slot-dual sum never needs an
iterated rational-addition estimate. The sole long valuation sum is handled
by the already established common-table-denominator lemma. All bounds below
are uniform over active sets, price signs and signed slot assignments.

Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE

private abbrev inputBudget {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  1 + Nat.size n + Nat.size m + rationalTableInputBits v +
    spernerRecordedQueryParameterBits rho eps lam M₀ gamma delta

private theorem bits_neg (q : ℚ) : sparseRatBits (-q) = sparseRatBits q := by
  simp [sparseRatBits]

private theorem bits_sub (a b : ℚ) :
    sparseRatBits (a - b) ≤ 1 + 2 * (sparseRatBits a + sparseRatBits b) := by
  simpa only [sub_eq_add_neg, bits_neg] using sparseRatAdd_bits a (-b)

private theorem bits_small (q : ℚ) (hq : q = 0 ∨ q = 1 ∨ q = -1) :
    sparseRatBits q ≤ 2 := by
  rcases hq with rfl | rfl | rfl <;> norm_num [sparseRatBits]

private theorem table_entry_bits {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (i : Fin n) (g : Fin m) : sparseRatBits (v i g) ≤ rationalTableInputBits v := by
  unfold rationalTableInputBits sparseRatBits
  simpa using Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin n × Fin m)))
    (f := fun p => Nat.size (v p.1 p.2).num.natAbs + Nat.size (v p.1 p.2).den)
    (fun p _ => Nat.zero_le _) (Finset.mem_univ (i, g))

private theorem quotient_bits (n m : ℕ) :
    sparseRatBits ((m / n + 1 : ℕ) : ℚ) ≤ Nat.size m + 2 := by
  have hr := Nat.size_le_size (Nat.add_le_add_right (Nat.div_le_self m n) 1)
  have hs := natSize_succ_le m
  have hcast : sparseRatBits ((m / n + 1 : ℕ) : ℚ) = Nat.size (m / n + 1) + 1 := by
    simp only [sparseRatBits, Rat.num_natCast, Rat.den_natCast,
      Int.natAbs_natCast, Nat.size_one]
  rw [hcast]
  omega

private theorem qp_coefficient_small {n m : ℕ}
    (r : SpernerQPRow n m) (c : SpernerQPVar n m) :
    sparseRatBits (spernerQPRowCoefficient r c) ≤ 2 := by
  cases r <;> cases c <;> simp only [spernerQPRowCoefficient]
  all_goals try split_ifs
  all_goals norm_num [sparseRatBits]

private theorem slot_coefficient_small {n m : ℕ} (sign : Fin m → Bool)
    (r : SpernerRecordedSlotLPRow n m) (e : SpernerRecordedSlotLPEdge n m) :
    sparseRatBits (spernerRecordedSlotLPA sign r e) ≤ 2 := by
  cases r <;> simp only [spernerRecordedSlotLPA]
  all_goals try split_ifs
  all_goals norm_num [sparseRatBits]

private theorem slot_rhs_bits {n m : ℕ} (r : SpernerRecordedSlotLPRow n m) :
    sparseRatBits (spernerRecordedSlotLPB r) ≤ Nat.size m + 2 := by
  have hq := quotient_bits n m
  have hd : Nat.size (m / n) ≤ Nat.size m := Nat.size_le_size (Nat.div_le_self m n)
  cases r with
  | agentLower i =>
      simpa only [spernerRecordedSlotLPB, sparseRatBits, Rat.num_natCast,
        Rat.den_natCast, Int.natAbs_natCast, Nat.size_one] using
        (show Nat.size (m / n) + 1 ≤ Nat.size m + 2 by omega)
  | agentUpper i =>
      simpa only [spernerRecordedSlotLPB, bits_neg] using hq
  | itemLower g | itemUpper g | slotCapacity s | forbidSign e =>
      norm_num [spernerRecordedSlotLPB, sparseRatBits] <;> omega

private theorem qp_value_basis_bits {n m : ℕ} (r : SpernerQPRow n m)
    (col : Option (SpernerRecordedSlotQueryVar n m)) :
    sparseRatBits (spernerQPRowValue r
      (spernerRecordedSlotQueryState (spernerRecordedSlotQueryEvalPoint col)).2.1) ≤ 2 := by
  cases col with
  | none => cases r <;> norm_num [spernerRecordedSlotQueryEvalPoint,
      spernerRecordedSlotQueryState, spernerQPRowValue, sparseRatBits]
  | some c =>
      cases c with
      | weight i => cases r <;> norm_num [spernerRecordedSlotQueryEvalPoint,
          spernerRecordedSlotQueryState, spernerQPRowValue, sparseRatBits]
      | kktMultiplier a => cases r <;> norm_num [spernerRecordedSlotQueryEvalPoint,
          spernerRecordedSlotQueryState, spernerQPRowValue, sparseRatBits]
      | slotMultiplier a => cases r <;> norm_num [spernerRecordedSlotQueryEvalPoint,
          spernerRecordedSlotQueryState, spernerQPRowValue, sparseRatBits]
      | qp c =>
          cases c <;> cases r <;>
            simp [spernerRecordedSlotQueryEvalPoint,
              spernerRecordedSlotQueryState, spernerQPRowValue]
          all_goals try split_ifs
          all_goals norm_num [sparseRatBits]

private theorem weight_basis_bits {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) (i : Fin n)
    (col : Option (SpernerRecordedSlotQueryVar n m)) :
    sparseRatBits (spernerRationalWeight n rho
      (fun j => spernerRecordedSlotQueryEvalPoint col (.weight j)) i) ≤
      19 * inputBudget v rho eps lam M₀ gamma delta := by
  have hs := sparseRatBits_membershipWeightSlope_le n rho
  have ha := sparseRatAdd_bits rho (1 - (n : ℚ) * rho)
  cases col with
  | none => simp only [spernerRecordedSlotQueryEvalPoint,
      spernerRationalWeight, mul_zero, add_zero]
            unfold inputBudget spernerRecordedQueryParameterBits; omega
  | some c =>
      cases c <;>
        simp only [spernerRecordedSlotQueryEvalPoint, spernerRationalWeight,
          reduceCtorEq, ite_false, mul_zero, add_zero]
      all_goals try (unfold inputBudget spernerRecordedQueryParameterBits; omega)
      split_ifs <;> simp only [mul_one, mul_zero, add_zero]
      all_goals unfold inputBudget spernerRecordedQueryParameterBits; omega

private theorem qp_rhs_basis_bits {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) (r : SpernerQPRow n m)
    (col : Option (SpernerRecordedSlotQueryVar n m)) :
    sparseRatBits ((spernerQPRhs v rho M₀ r).eval
      (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i))) ≤
      20 * inputBudget v rho eps lam M₀ gamma delta := by
  cases r with
  | dual i g =>
      rw [spernerQPRhs_dual_eval]
      have hw := weight_basis_bits v rho eps lam M₀ gamma delta i col
      have hv := table_entry_bits v i g
      have hp := sparseRatMul_bits
        (spernerRationalWeight n rho
          (fun j => spernerRecordedSlotQueryEvalPoint col (.weight j)) i) (v i g)
      unfold inputBudget spernerRecordedQueryParameterBits at *
      omega
  | xiLower i | xiUpper i | priceLower g | priceUpper g | positiveUpper i =>
      simp only [spernerQPRhs, RationalAffine.eval_const, bits_neg]
      unfold inputBudget spernerRecordedQueryParameterBits; omega
  | positiveLower i | positiveAboveXi i =>
      norm_num [spernerQPRhs, RationalAffine.eval_const, sparseRatBits]
      unfold inputBudget; omega

/-- The KKT multiplier sum at zero or one basis vector is zero or one
coefficient of the constant QP matrix. -/
private theorem kkt_sum_basis_bits {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m) (c : SpernerQPVar n m)
    (col : Option (SpernerRecordedSlotQueryVar n m)) :
    sparseRatBits (∑ r ∈ T.active,
      spernerRecordedSlotQueryEvalPoint col (.kktMultiplier r) *
        spernerQPRowCoefficient r c) ≤ 2 := by
  cases col with
  | none => norm_num [spernerRecordedSlotQueryEvalPoint, sparseRatBits]
  | some j =>
      cases j with
      | kktMultiplier a =>
          by_cases ha : a ∈ T.active
          · simpa [spernerRecordedSlotQueryEvalPoint, ha] using qp_coefficient_small a c
          · norm_num [spernerRecordedSlotQueryEvalPoint, ha, sparseRatBits]
      | weight i | qp c | slotMultiplier r =>
          norm_num [spernerRecordedSlotQueryEvalPoint, sparseRatBits]

private theorem slot_sum_basis_bits {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m) (e : SpernerRecordedSlotLPEdge n m)
    (col : Option (SpernerRecordedSlotQueryVar n m)) :
    sparseRatBits (∑ r : SpernerRecordedSlotLPRow n m,
      spernerRecordedSlotQueryEvalPoint col (.slotMultiplier r) *
        spernerRecordedSlotLPA T.sign r e) ≤ 2 := by
  cases col with
  | none => norm_num [spernerRecordedSlotQueryEvalPoint, sparseRatBits]
  | some j =>
      cases j with
      | slotMultiplier a => simpa [spernerRecordedSlotQueryEvalPoint] using
          slot_coefficient_small T.sign a e
      | weight i | qp c | kktMultiplier r =>
          norm_num [spernerRecordedSlotQueryEvalPoint, sparseRatBits]

private theorem stationary_basis_bits {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m) (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) (c : SpernerQPVar n m)
    (col : Option (SpernerRecordedSlotQueryVar n m)) :
    sparseRatBits (spernerQPQuadratic lam c * spernerQPVarValue
      (spernerRecordedSlotQueryState (spernerRecordedSlotQueryEvalPoint col)).2.1 c +
      spernerQPLinear c - ∑ r ∈ T.active,
        spernerRecordedSlotQueryEvalPoint col (.kktMultiplier r) *
          spernerQPRowCoefficient r c) ≤
      32 * inputBudget v rho eps lam M₀ gamma delta := by
  have hsum := kkt_sum_basis_bits T c col
  have hquad : sparseRatBits (spernerQPQuadratic lam c * spernerQPVarValue
      (spernerRecordedSlotQueryState (spernerRecordedSlotQueryEvalPoint col)).2.1 c) ≤
      sparseRatBits lam + 3 := by
    have hzero : sparseRatBits (0 : ℚ) = 1 := by decide
    have htwo : sparseRatBits (2 : ℚ) = 3 := by decide
    have hmul := sparseRatMul_bits 2 lam
    rw [htwo] at hmul
    cases col <;> cases c <;>
      simp only [spernerQPQuadratic, spernerQPVarValue,
        spernerRecordedSlotQueryState, spernerRecordedSlotQueryEvalPoint]
    all_goals try split_ifs
    all_goals simp only [mul_one, mul_zero, hzero]
    all_goals omega
  have hlin : sparseRatBits (spernerQPLinear c) ≤ Nat.size m + 2 := by
    have hdiv := Nat.size_le_size (Nat.div_le_self m n)
    cases c with
    | xi i =>
        simpa only [spernerQPLinear, sparseRatBits, Rat.num_natCast,
          Rat.den_natCast, Int.natAbs_natCast, Nat.size_one] using
          (show Nat.size (m / n) + 1 ≤ Nat.size m + 2 by omega)
    | price g | positiveXi i =>
        norm_num [spernerQPLinear, sparseRatBits] <;> omega
  have hadd := sparseRatAdd_bits
    (spernerQPQuadratic lam c * spernerQPVarValue
      (spernerRecordedSlotQueryState (spernerRecordedSlotQueryEvalPoint col)).2.1 c)
    (spernerQPLinear c)
  have hsub := bits_sub
    (spernerQPQuadratic lam c * spernerQPVarValue
      (spernerRecordedSlotQueryState (spernerRecordedSlotQueryEvalPoint col)).2.1 c +
      spernerQPLinear c)
    (∑ r ∈ T.active, spernerRecordedSlotQueryEvalPoint col (.kktMultiplier r) *
      spernerQPRowCoefficient r c)
  unfold inputBudget spernerRecordedQueryParameterBits at *
  omega

private theorem slot_cost_basis_bits {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m) (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) (e : SpernerRecordedSlotLPEdge n m)
    (col : Option (SpernerRecordedSlotQueryVar n m)) :
    sparseRatBits (spernerRecordedSlotLPCost v
      (spernerRationalWeight n rho
        (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i)))
      (fun g => spernerRecordedSlotQueryEvalPoint col (.qp (.price g))) eps T.sign e) ≤
      29 * inputBudget v rho eps lam M₀ gamma delta := by
  have hv := table_entry_bits v e.2.1 e.1
  have hw := weight_basis_bits v rho eps lam M₀ gamma delta e.2.1 col
  have hbase := sparseRatMul_bits rho (v e.2.1 e.1)
  have hr := quotient_bits n m
  have hk : Nat.size e.2.2.2.val ≤ Nat.size (m / n + 1) :=
    Nat.size_le_size (Nat.le_of_lt e.2.2.2.isLt)
  have hdiv := Nat.size_le_size (Nat.add_le_add_right (Nat.div_le_self m n) 1)
  have hsucc := natSize_succ_le m
  have hkRat : sparseRatBits (e.2.2.2.val : ℚ) = Nat.size e.2.2.2.val + 1 := by
    simp only [sparseRatBits, Rat.num_natCast, Rat.den_natCast,
      Int.natAbs_natCast, Nat.size_one]
  have hrank := bits_sub ((m / n + 1 : ℕ) : ℚ) (e.2.2.2.val : ℚ)
  rw [hkRat] at hrank
  have hprice := sparseRatMul_bits eps
    (((m / n + 1 : ℕ) : ℚ) - (e.2.2.2.val : ℚ))
  have hpriceBound : sparseRatBits
      (eps * (((m / n + 1 : ℕ) : ℚ) - (e.2.2.2.val : ℚ))) ≤
      sparseRatBits eps + 4 * Nat.size m + 9 := by omega
  have hweighted := sparseRatMul_bits
    (spernerRationalWeight n rho
      (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i)) e.2.1)
    (v e.2.1 e.1)
  unfold spernerRecordedSlotLPCost spernerRecordedItemSlotArcScore
  rw [bits_neg]
  cases col with
  | none =>
      simp only [spernerRecordedSlotQueryEvalPoint, spernerRationalWeight,
        spernerRecordedSignedMagnitude, mul_zero, add_zero, neg_zero, ite_self]
      unfold inputBudget spernerRecordedQueryParameterBits at *
      omega
  | some j =>
      cases j with
      | weight i | kktMultiplier r | slotMultiplier r =>
          simp only [spernerRecordedSlotQueryEvalPoint,
            spernerRecordedSignedMagnitude, reduceCtorEq, ite_false,
            mul_zero, add_zero, neg_zero, ite_self] at hw hweighted ⊢
          unfold inputBudget spernerRecordedQueryParameterBits at *
          omega
      | qp c =>
          cases c with
          | xi i | positiveXi i =>
              simp only [spernerRecordedSlotQueryEvalPoint,
                spernerRecordedSignedMagnitude, SpernerRecordedSlotQueryVar.qp.injEq,
                reduceCtorEq, ite_false, mul_zero, add_zero, neg_zero,
                ite_self] at hw hweighted ⊢
              unfold inputBudget spernerRecordedQueryParameterBits at *
              omega
          | price g =>
              have hadd := sparseRatAdd_bits (rho * v e.2.1 e.1)
                (eps * (((m / n + 1 : ℕ) : ℚ) - (e.2.2.2.val : ℚ)))
              have hsub := bits_sub (rho * v e.2.1 e.1)
                (eps * (((m / n + 1 : ℕ) : ℚ) - (e.2.2.2.val : ℚ)))
              simp only [spernerRecordedSlotQueryEvalPoint, spernerRationalWeight,
                reduceCtorEq, ite_false, mul_zero, add_zero,
                spernerRecordedSignedMagnitude]
              split_ifs <;> simp only [mul_one, mul_zero, mul_neg, neg_zero,
                add_zero, ← sub_eq_add_neg]
              all_goals unfold inputBudget spernerRecordedQueryParameterBits at *
              all_goals omega

/-- The dual-value row at a basis point is its fixed constant plus exactly
one coefficient. This uses the exact coefficient formulas, rather than
summing rational additions over all selected items. -/
private theorem slot_value_basis_bits {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m) (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (col : Option (SpernerRecordedSlotQueryVar n m)) :
    sparseRatBits (spernerRecordedSlotQueryRowAt T v rho eps lam M₀
      .slotDualValue (spernerRecordedSlotQueryEvalPoint col)) ≤
      40 * inputBudget v rho eps lam M₀ gamma delta := by
  have hbase := sparseRatBits_mul_spernerSelectedTableSum_le_inputBits
    v T.slots.allocation Finset.univ rho
  have h0 := spernerRecordedSlotValue_constant T v rho eps lam M₀
  cases col with
  | none =>
      change sparseRatBits (spernerRecordedSlotQueryConstant T v rho eps lam M₀
        .slotDualValue) ≤ _
      rw [h0]
      unfold inputBudget spernerRecordedQueryParameterBits; omega
  | some c =>
      have heval : spernerRecordedSlotQueryRowAt T v rho eps lam M₀
          .slotDualValue (spernerRecordedSlotQueryEvalPoint (some c)) =
          spernerRecordedSlotQueryConstant T v rho eps lam M₀ .slotDualValue +
            spernerRecordedSlotQueryCoefficient T v rho eps lam M₀ .slotDualValue c := by
        unfold spernerRecordedSlotQueryCoefficient spernerRecordedSlotQueryEvalPoint
        ring
      rw [heval, h0]
      cases c with
      | weight i =>
          rw [spernerRecordedSlotValue_weightCoefficient]
          have hs := sparseRatBits_membershipWeightSlope_le n rho
          have hf := sparseRatBits_mul_spernerSelectedTableSum_le_inputBits
            v T.slots.allocation (spernerRecordedSlotAgentItems T.slots i)
            (1 - (n : ℚ) * rho)
          have ha := sparseRatAdd_bits
            (rho * spernerSelectedTableSum v T.slots.allocation Finset.univ)
            ((1 - (n : ℚ) * rho) * spernerSelectedTableSum v T.slots.allocation
              (spernerRecordedSlotAgentItems T.slots i))
          unfold inputBudget spernerRecordedQueryParameterBits at *; omega
      | qp c =>
          cases c with
          | price g =>
              rw [spernerRecordedSlotValue_priceCoefficient]
              have hp := sparseRatBits_spernerRecordedSlotPriceCoefficient_le eps T.sign T.slots g
              have hd := Nat.size_le_size (Nat.add_le_add_right (Nat.div_le_self m n) 1)
              have hs := natSize_succ_le m
              have ha := sparseRatAdd_bits
                (rho * spernerSelectedTableSum v T.slots.allocation Finset.univ)
                (spernerRecordedSlotPriceCoefficient eps T.sign T.slots g)
              unfold inputBudget spernerRecordedQueryParameterBits at *; omega
          | xi i =>
              rw [(spernerRecordedSlotValue_qpOtherCoefficient T v rho eps lam M₀ i).1, add_zero]
              unfold inputBudget spernerRecordedQueryParameterBits at *; omega
          | positiveXi i =>
              rw [(spernerRecordedSlotValue_qpOtherCoefficient T v rho eps lam M₀ i).2, add_zero]
              unfold inputBudget spernerRecordedQueryParameterBits at *; omega
      | kktMultiplier r =>
          rw [spernerRecordedSlotValue_kktCoefficient, add_zero]
          unfold inputBudget spernerRecordedQueryParameterBits at *; omega
      | slotMultiplier r =>
          rw [spernerRecordedSlotValue_slotMultiplierCoefficient]
          have hr := slot_rhs_bits r
          have ha := sparseRatAdd_bits
            (rho * spernerSelectedTableSum v T.slots.allocation Finset.univ)
            (spernerRecordedSlotLPB r)
          unfold inputBudget spernerRecordedQueryParameterBits at *; omega

/-- Every zero/basis row evaluation satisfies the concrete polynomial target.
There is no remaining height premise in this theorem. -/
theorem spernerRecordedSlotQueryEvaluationHeight {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ) :
    SpernerRecordedSlotQueryEvaluationHeight v rho eps lam M₀ gamma delta := by
  intro T row col
  let P := inputBudget v rho eps lam M₀ gamma delta
  have hP : 1 ≤ P := by unfold P inputBudget; omega
  have hzero : sparseRatBits (0 : ℚ) = 1 := by decide
  have hbudget : 64 * P ≤ spernerRecordedSlotQueryEvalBudget v rho eps lam M₀ gamma delta := by
    change 64 * P ≤ 64 * (n + 1) * (m + 1) * P
    nlinarith [Nat.zero_le (n * m)]
  apply le_trans (b := 64 * P) _ hbudget
  have hcoord (j : SpernerRecordedSlotQueryVar n m) :
      sparseRatBits (spernerRecordedSlotQueryEvalPoint col j) ≤ 2 := by
    cases col <;> simp only [spernerRecordedSlotQueryEvalPoint]
    · norm_num [sparseRatBits]
    · split_ifs <;> norm_num [sparseRatBits]
  cases row with
  | qp r =>
      have hv := qp_value_basis_bits r col
      have hr := qp_rhs_basis_bits v rho eps lam M₀ gamma delta r col
      have hs := bits_sub
        (spernerQPRowValue r (spernerRecordedSlotQueryState
          (spernerRecordedSlotQueryEvalPoint col)).2.1)
        ((spernerQPRhs v rho M₀ r).eval
          (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i)))
      change sparseRatBits
          (spernerQPRowValue r (spernerRecordedSlotQueryState
            (spernerRecordedSlotQueryEvalPoint col)).2.1 -
            (spernerQPRhs v rho M₀ r).eval
              (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i))) ≤ 64 * P
      dsimp only [P] at *
      omega
  | activeLower r | activeUpper r =>
      have hv := qp_value_basis_bits r col
      have hr := qp_rhs_basis_bits v rho eps lam M₀ gamma delta r col
      have hs := bits_sub
        (spernerQPRowValue r (spernerRecordedSlotQueryState
          (spernerRecordedSlotQueryEvalPoint col)).2.1)
        ((spernerQPRhs v rho M₀ r).eval
          (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i)))
      have hs' := bits_sub
        ((spernerQPRhs v rho M₀ r).eval
          (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i)))
        (spernerQPRowValue r (spernerRecordedSlotQueryState
          (spernerRecordedSlotQueryEvalPoint col)).2.1)
      simp only [spernerRecordedSlotQueryRowAt, spernerRecordedSlotQueryRowSlack,
        spernerRecordedSlotQueryState] at hv hr hs hs' ⊢
      split_ifs
      all_goals try simp only [hzero]
      all_goals dsimp only [P] at *
      all_goals omega
  | kktNonnegative r =>
      simp only [spernerRecordedSlotQueryRowAt, spernerRecordedSlotQueryRowSlack,
        spernerRecordedSlotQueryState]
      split_ifs
      · exact (hcoord (.kktMultiplier r)).trans (by omega)
      · rw [hzero]
        omega
  | stationarityLower c =>
      have hs := stationary_basis_bits T v rho eps lam M₀ gamma delta c col
      change sparseRatBits
          (spernerQPQuadratic lam c * spernerQPVarValue
            (spernerRecordedSlotQueryState (spernerRecordedSlotQueryEvalPoint col)).2.1 c +
            spernerQPLinear c - ∑ r ∈ T.active,
              spernerRecordedSlotQueryEvalPoint col (.kktMultiplier r) *
                spernerQPRowCoefficient r c) ≤ 64 * P
      exact hs.trans (by change 32 * P ≤ 64 * P; omega)
  | stationarityUpper c =>
      have hs := stationary_basis_bits T v rho eps lam M₀ gamma delta c col
      change sparseRatBits
          ((∑ r ∈ T.active,
            spernerRecordedSlotQueryEvalPoint col (.kktMultiplier r) *
              spernerQPRowCoefficient r c) -
            (spernerQPQuadratic lam c * spernerQPVarValue
              (spernerRecordedSlotQueryState (spernerRecordedSlotQueryEvalPoint col)).2.1 c +
              spernerQPLinear c)) ≤ 64 * P
      rw [← neg_sub, bits_neg]
      exact hs.trans (by change 32 * P ≤ 64 * P; omega)
  | priceSign g =>
      simp only [spernerRecordedSlotQueryRowAt, spernerRecordedSlotQueryRowSlack,
        spernerRecordedSlotQueryState]
      split_ifs
      all_goals try rw [bits_neg]
      all_goals exact (hcoord (.qp (.price g))).trans (by omega)
  | slotDualNonnegative r =>
      exact (hcoord (.slotMultiplier r)).trans (by omega)
  | slotDualColumn e =>
      have hc := slot_cost_basis_bits T v rho eps lam M₀ gamma delta e col
      have hu := slot_sum_basis_bits T e col
      have hs := bits_sub
        (spernerRecordedSlotLPCost v
          (spernerRationalWeight n rho
            (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i)))
          (fun g => spernerRecordedSlotQueryEvalPoint col (.qp (.price g))) eps T.sign e)
        (∑ r : SpernerRecordedSlotLPRow n m,
          spernerRecordedSlotQueryEvalPoint col (.slotMultiplier r) *
            spernerRecordedSlotLPA T.sign r e)
      change sparseRatBits
          (spernerRecordedSlotLPCost v
            (spernerRationalWeight n rho
              (fun i => spernerRecordedSlotQueryEvalPoint col (.weight i)))
            (fun g => spernerRecordedSlotQueryEvalPoint col (.qp (.price g))) eps T.sign e -
            ∑ r : SpernerRecordedSlotLPRow n m,
              spernerRecordedSlotQueryEvalPoint col (.slotMultiplier r) *
                spernerRecordedSlotLPA T.sign r e) ≤ 64 * P
      dsimp only [P] at *
      omega
  | slotDualValue =>
      exact (slot_value_basis_bits T v rho eps lam M₀ gamma delta col).trans (by
        change 40 * P ≤ 64 * P; omega)

/-- The complete fixed-template augmented query matrix has uniform
polynomial coefficient height. -/
theorem spernerRecordedSlotQueryPolynomialHeight {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ) :
    SpernerRecordedSlotQueryPolynomialHeight v rho eps lam M₀ gamma delta :=
  spernerRecordedSlotQueryPolynomialHeight_of_evaluationHeight v rho eps lam M₀ gamma delta
    (spernerRecordedSlotQueryEvaluationHeight v rho eps lam M₀ gamma delta)

end FairDivision.FE
