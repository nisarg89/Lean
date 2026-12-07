import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowUniqueOptimum
import Mathlib.Data.Nat.Digits.Lemmas

/-! A positional tie objective separates all feasible integral flows of bounded capacity. -/
set_option autoImplicit false
namespace FairDivision.FE.BoundedFlowRadix
open FairDivision.Optimization BoundedFlowUniqueOptimum
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

def tie (b : ℕ) (e : Fin k) : ℚ := (b : ℚ)^e.val

theorem separates (tail head : Fin k → V) (supply : V → ℤ) (cap : Fin k → ℕ)
    (b : ℕ) (hb : 1 < b) (hc : ∀ e, cap e < b) :
    Set.InjOn (boundedFlowObjective (tie b)) (atoms tail head supply cap : Set (Fin k → ℚ)) := by
  classical
  let d (z : (e : Fin k) → Fin (cap e+1)) : Fin k → ℚ := fun e => (z e).val
  have digits (z : (e : Fin k) → Fin (cap e+1)) :
      boundedFlowObjective (tie b) (d z) = (Nat.ofDigits b (List.ofFn (fun e => (z e).val)) : ℕ) := by
    rw [Nat.ofDigits_eq_sum_mapIdx,List.mapIdx_eq_ofFn]
    simp only [List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,List.sum_ofFn,
      Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,boundedFlowObjective,tie,d]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  have bound (z : (e : Fin k) → Fin (cap e+1)) : ∀ a ∈ List.ofFn (fun e => (z e).val), a < b := by
    intro a ha
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha
    exact lt_of_le_of_lt (Nat.le_of_lt_succ (z e).isLt) (hc e)
  intro x hx y hy eq
  change x ∈ (Finset.univ.image d).filter _ at hx
  change y ∈ (Finset.univ.image d).filter _ at hy
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
  rw [digits,digits] at eq
  have eqN : Nat.ofDigits b (List.ofFn (fun e => (u e).val)) = Nat.ofDigits b (List.ofFn (fun e => (v e).val)) := by exact_mod_cast eq
  have same := List.ofFn_inj.mp (Nat.ofDigits_inj_of_len_eq hb (by simp) (bound u) (bound v) eqN)
  funext e
  dsimp only [d]
  exact_mod_cast congrFun same e

theorem integral (tail head : Fin k → V) (supply : V → ℤ) (cap : Fin k → ℕ)
    (b : ℕ) (hb : 1 < b) (hc : ∀ e, cap e < b) (x c : Fin k → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap x)
    (first : ∀ y, BoundedRationalFlowFeasible tail head supply cap y →
      boundedFlowObjective c y ≤ boundedFlowObjective c x)
    (second : ∀ y, BoundedRationalFlowFeasible tail head supply cap y → boundedFlowObjective c y=boundedFlowObjective c x →
      boundedFlowObjective (tie b) y ≤ boundedFlowObjective (tie b) x) : IntegralFlow x := by
  apply lex_optimum tail head supply cap x c (tie b) hf first second
  intro y hy z hz _ _ eq
  exact separates tail head supply cap b hb hc hy hz eq
end FairDivision.FE.BoundedFlowRadix
