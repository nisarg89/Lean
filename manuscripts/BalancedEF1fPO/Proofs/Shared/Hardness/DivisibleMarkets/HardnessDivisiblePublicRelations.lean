import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicRelationsCore
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedIntegerTable
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisibleTransfer
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalReplicationScales
import FairDivision.Computation.Optimization.Convexity.PromiseTotalization

/-!
# Intrinsic public divisible FE search problems

There are A agents and A unit-supply items. An answer is the ordinary
canonical rational table word for the fractional allocation. Its real
interpretation must have nonnegative entries, unit row sums, unit column
sums, exact Pareto optimality among these fractional matrices, and the
manuscript's multiplicative goods/cost envy inequalities. The source and
relation contain no reference to a hidden HZ instance or replicated owner.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.DivisiblePublicRelations

open ExpandedPublicSourcePromises

/-- Matching PO is invariant under a positive common value scale. -/
theorem matchingPO_mul_const_iff {A:ℕ} (v x:Fin A→Fin A→ℝ)
    (c:ℝ) (hc:0<c) : IsMatchingPO (fun i g=>c*v i g) x↔IsMatchingPO v x := by
  constructor
  · rintro ⟨hx,hPO⟩
    refine ⟨hx,?_⟩
    intro y hy ⟨hweak,i,hstrict⟩
    apply hPO y hy
    refine ⟨fun j=>?_,i,?_⟩
    · simpa only [crossValue_mul_const] using mul_le_mul_of_nonneg_left (hweak j) hc.le
    · simpa only [crossValue_mul_const] using mul_lt_mul_of_pos_left hstrict hc
  · rintro ⟨hx,hPO⟩
    refine ⟨hx,?_⟩
    intro y hy ⟨hweak,i,hstrict⟩
    apply hPO y hy
    refine ⟨fun j=>?_,i,?_⟩
    · have h:=hweak j
      simpa only [crossValue_mul_const,mul_le_mul_iff_right₀ hc] using h
    · simpa only [crossValue_mul_const,mul_lt_mul_iff_right₀ hc] using hstrict

/-- The same positive scale cancels in either multiplicative comparison. -/
theorem fair_mul_const_iff {A:ℕ} (v x:Fin A→Fin A→ℝ) (chores:Bool)
    (ε c:ℝ) (hc:0<c) : fair chores ε (fun i g=>c*v i g) x↔fair chores ε v x := by
  have hneg : (fun i g => -(c * v i g)) = (fun i g => c * (-v i g)) := by
    funext i g
    exact (mul_neg c (v i g)).symm
  cases chores <;> simp only [fair, Bool.false_eq_true, ite_false, ite_true, hneg,
    crossValue_mul_const, mul_left_comm (1 + ε), mul_le_mul_iff_right₀ hc]

/-- Square positive integer source; this is the Q=1 specialization of the
already shared integer alphabet, without any replicated integral items. -/
def goodsTable (ζ:ℚ) {n:ℕ} (u:Fin n→Fin n→ℚ) :
    Fin (expandedFixedAgentCount ζ n)→Fin (expandedFixedAgentCount ζ n)→ℚ :=
  fun i g=>(expandedGoodsIntegerEntry
    (k:=ComputedFixedRecovery.copies ζ n) (T:=expandedRationalInterpolation ζ)
    (d:=expandedRationalDimension ζ) (expandedRationalInterpolation_pos ζ) u i g:ℚ)

def choresTable (ζ:ℚ) {n:ℕ} (u:Fin n→Fin n→ℚ) :
    Fin (expandedFixedAgentCount ζ n)→Fin (expandedFixedAgentCount ζ n)→ℚ :=
  fun i g=>(expandedChoresIntegerEntry
    (k:=ComputedFixedRecovery.copies ζ n) (T:=expandedRationalInterpolation ζ)
    (d:=expandedRationalDimension ζ) (expandedRationalInterpolation_pos ζ) u i g:ℚ)

noncomputable def sourceValue (ζ:ℚ) {n:ℕ} (u:Fin n→Fin n→ℚ) :=
  expandedSquareValueExplicit (k:=ComputedFixedRecovery.copies ζ n)
    (T:=expandedRationalInterpolation ζ) (d:=expandedRationalDimension ζ) (fun i g=>(u i g:ℝ))

noncomputable def envyError (ζ:ℚ) : ℝ := expandedRecoveryEnvyTolerance
  (144*(expandedRationalDimension ζ:ℝ)) (min ((ζ:ℝ)/100) (1/100)) (expandedRationalInterpolation ζ)

noncomputable def fairnessError (ζ:ℚ) : ℝ := envyError ζ/2

theorem fairnessError_pos {ζ:ℚ} (hζ:0<ζ) : 0<fairnessError ζ := by
  have hd:= (expandedRationalScales_real_spec hζ).1
  have hρ:= (expandedRationalScales_real_spec hζ).2.2.1
  have hT:= (expandedRationalScales_real_spec hζ).2.1
  unfold fairnessError envyError expandedRecoveryEnvyTolerance
  apply div_pos _ (by norm_num)
  exact lt_min (by norm_num) (div_pos hρ (by positivity))

theorem goodsTable_real (ζ:ℚ) {n:ℕ} (u:Fin n→Fin n→ℚ)
    (hu:∀i g,u i g=0∨u i g=1/2∨u i g=1) :
    (fun i g=>(goodsTable ζ u i g:ℝ))=
      (fun i g=>((2*expandedRationalInterpolation ζ:ℕ):ℝ)*goodsShift (sourceValue ζ u) i g) := by
  funext i g
  simpa [goodsTable,sourceValue] using expandedGoodsIntegerEntry_correct
    (k:=ComputedFixedRecovery.copies ζ n) (d:=expandedRationalDimension ζ)
    (expandedRationalInterpolation_pos ζ) u hu i g

theorem choresTable_real (ζ:ℚ) {n:ℕ} (u:Fin n→Fin n→ℚ)
    (hu:∀i g,u i g=0∨u i g=1/2∨u i g=1) :
    (fun i g=>(choresTable ζ u i g:ℝ))=
      (fun i g=>((2*expandedRationalInterpolation ζ:ℕ):ℝ)*choresUtility (sourceValue ζ u) i g) := by
  funext i g
  simpa [choresTable,sourceValue] using expandedChoresIntegerEntry_correct
    (k:=ComputedFixedRecovery.copies ζ n) (d:=expandedRationalDimension ζ)
    (expandedRationalInterpolation_pos ζ) u hu i g

/-- Either direct fractional fair/PO output has the exact robust allocation
property already consumed by the actual three-call recovery theorem. -/
theorem accepted_robust {ζ:ℚ} (hζ:0<ζ) {n:ℕ} (hn:0<n)
    (u:Fin n→Fin n→ℚ) (hu:∀i g,u i g=0∨u i g=1/2∨u i g=1)
    (chores:Bool) (x:Fin (expandedFixedAgentCount ζ n)→Fin (expandedFixedAgentCount ζ n)→ℚ)
    (hPO:IsMatchingPO (fun i g=>((if chores then choresTable ζ u else goodsTable ζ u) i g:ℝ))
      (fun i g=>(x i g:ℝ)))
    (hFair:fair chores (fairnessError ζ)
      (fun i g=>((if chores then choresTable ζ u else goodsTable ζ u) i g:ℝ)) (fun i g=>(x i g:ℝ))) :
    IsPolynomialExpandedRobustAllocation (expandedRationalDimension ζ) (expandedRationalInterpolation ζ)
      (expandedRationalCopyCoefficient ζ) n (fun i g=>(u i g:ℝ)) (ζ:ℝ) (fun i g=>(x i g:ℝ)) := by
  let w:=sourceValue ζ u
  let xr:=fun i g=>(x i g:ℝ)
  have hw:∀i g,0≤w i g∧w i g≤1:=by
    intro i g
    exact expandedValue_unitBounds
      (k:=ComputedFixedRecovery.copies ζ n) (T:=expandedRationalInterpolation ζ)
      (d:=expandedRationalDimension ζ) (fun i g=>(u i g:ℝ))
      (ComputedFixedRecovery.sourceValues_cast u hu)
      ((expandedAgentCode n (ComputedFixedRecovery.copies ζ n)
        (expandedRationalInterpolation ζ)).symm i)
      ((expandedGoodCode n (ComputedFixedRecovery.copies ζ n)
        (expandedRationalInterpolation ζ) (expandedRationalDimension ζ)).symm g)
  have hScale:0<((2*expandedRationalInterpolation ζ:ℕ):ℝ):=by
    exact_mod_cast Nat.mul_pos (by decide : 0<2) (expandedRationalInterpolation_pos ζ)
  have hError:0≤fairnessError ζ:=(fairnessError_pos hζ).le
  have hDouble : 2 * fairnessError ζ = envyError ζ := by unfold fairnessError; ring
  have hTransfer : IsMatchingFractional xr ∧ AdditiveEF (envyError ζ) w xr ∧ commonGainSup w xr=0:=by
    cases chores
    · simp only [Bool.false_eq_true, ite_false] at hPO hFair
      rw [goodsTable_real ζ u hu] at hPO hFair
      have hp:=(matchingPO_mul_const_iff _ _ _ hScale).mp hPO
      have hf:GoodsApproxEF (fairnessError ζ) w xr:=by
        simpa [fair, GoodsApproxEF, w, xr] using (fair_mul_const_iff _ _ false _ _ hScale).mp hFair
      simpa only [hDouble] using divisibleGoods_transfer
        (expandedFixedAgentCount_pos ζ hn) w xr hw _ hError hp hf
    · simp only [ite_true] at hPO hFair
      rw [choresTable_real ζ u hu] at hPO hFair
      have hp:=(matchingPO_mul_const_iff _ _ _ hScale).mp hPO
      have hf:ChoresApproxEF (fairnessError ζ) w xr:=by
        have h := (fair_mul_const_iff _ _ true _ _ hScale).mp hFair
        change ∀ i j, crossValue (fun a g => -(choresUtility w a g)) xr i i ≤
          (1 + fairnessError ζ) * crossValue (fun a g => -(choresUtility w a g)) xr i j at h
        have hCost : (fun a g => -(choresUtility w a g)) = choresCost w := by
          funext a g
          unfold choresUtility choresCost
          ring
        rw [hCost] at h
        exact h
      simpa only [hDouble] using divisibleChores_transfer
        (expandedFixedAgentCount_pos ζ hn) w xr hw _ hError hp hf
  refine ⟨hTransfer.1,hTransfer.2.1,?_⟩
  change commonGainSup w xr ≤ _
  rw [hTransfer.2.2]
  unfold expandedRecoveryRobustTolerance
  positivity

end FairDivision.FE.Hardness.DivisiblePublicRelations
