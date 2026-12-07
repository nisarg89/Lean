import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentOrdinaryBalanceOuterRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Full physical ordinary FE balance checker

The fixed initializer loads `m`, `m/n`, and the correct ceiling quota
from the ordinary dimensions, using division and a product/subtraction
remainder because IMP+ has no direct modulo instruction. The counted
owner scan then sets a zero bad flag exactly for balanced allocations.
This command is independent of the LP and fairness arithmetic.

-/

set_option autoImplicit false

namespace FairDivision.FE.OrdinaryBalanceFullRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open OrdinaryBalanceOuterRAM

def initializeQuotas : Com :=
  .seq (.assign "balance.limit" (.var "fe.m"))
    (.seq (.assign "balance.lower"
      (.div (.var "fe.m") (.var "fe.n")))
      (.seq (.assign "balance.remainder"
        (.sub (.var "fe.m")
          (.mul (.var "balance.lower") (.var "fe.n"))))
        (.ite (.eq (.var "balance.remainder") (.lit 0))
          (.assign "balance.upper" (.var "balance.lower"))
          (.assign "balance.upper"
            (.add (.var "balance.lower") (.lit 1))))))

/-- Correct floor and ceiling quota words in at most 20 instructions. -/
theorem initializeQuotas_spec
    (n m B : ℕ) (hn : 0 < n)
    (hnB : n < B) (hmB : m + 1 < B)
    (hOne : 1 < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      initializeQuotas
      (fun _ τ =>
        τ.vars "balance.limit" = m ∧
        τ.vars "balance.lower" = m / n ∧
        τ.vars "balance.upper" = upperSize n m ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      20 := by
  have hmB' : m < B := by omega
  have hquot : m / n ≤ m := Nat.div_le_self _ _
  have hquotB : m / n < B :=
    (Nat.div_le_self _ _).trans_lt hmB'
  have hprod : (m / n) * n ≤ m :=
    Nat.div_mul_le_self _ _
  have hprodB : (m / n) * n < B :=
    hprod.trans_lt hmB'
  have hmod : m % n + (m / n) * n = m := by
    simpa [Nat.mul_comm] using Nat.mod_add_div m n
  have hRemainder : m - (m / n) * n = m % n := by omega
  have hmodB : m % n < B :=
    (Nat.mod_lt m hn).trans hnB
  have hupperB : upperSize n m < B := by
    dsimp [upperSize]
    split_ifs <;> omega
  intro σ ⟨hnσ, hmσ⟩
  run_vcg
  all_goals simp_all [initializeQuotas, upperSize,
    Bop.apply_div, Bop.apply_mul, Bop.apply_sub,
    Bop.apply_add, hRemainder]
  all_goals omega

def checkOrdinaryBalance : Com :=
  .seq initializeQuotas checkBalanced

/-- The exact physical balance bit from an ordinary allocation's owner
array and dimension registers. -/
theorem checkOrdinaryBalance_spec
    {n m : ℕ} (A : Allocation n m)
    (B : ℕ) (hn : 0 < n)
    (hnB : n < B) (hmB : m + 1 < B)
    (hOne : 1 < B) :
    Spec B
      (fun σ =>
        σ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      checkOrdinaryBalance
      (fun _ τ =>
        τ.vars "balance.bad" ≤ 1 ∧
        (τ.vars "balance.bad" = 0 ↔ IsBalanced A))
      (20 + ((17 * m + 26) * n + 8)) := by
  have hInitialize := initializeQuotas_spec
    n m B hn hnB hmB hOne
  have hScan := checkBalanced_spec
    A B hnB hmB hOne
  intro σ ⟨hOwner, hN, hM⟩
  obtain ⟨υ, hrInit, hLimit, hLower,
    hUpper, hNυ, _⟩ :=
    hInitialize σ ⟨hN, hM⟩
  have hOwnerυ : υ.arrs "fe.owner" =
      rationalParetoOwnerWords A :=
    (hrInit.frame_arr _ (by decide)).trans hOwner
  obtain ⟨τ, hrScan, hBad, hBalanced⟩ :=
    hScan υ ⟨hOwnerυ, hNυ,
      hLimit, hLower, hUpper⟩
  exact ⟨τ, by simpa [checkOrdinaryBalance] using
      hrInit.seq hrScan, hBad, hBalanced⟩

end FairDivision.FE.OrdinaryBalanceFullRAM
