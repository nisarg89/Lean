import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentOrdinaryBalanceCounts
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Counted physical owner scan for one FE agent

The IMP+ command visits every ordinary item owner and increments one
register on a match with the selected agent. Its loop invariant is the
exact `List.take` prefix count, so its result is the corresponding
bundle cardinality. The program uses no dynamically indexed count
array.
-/

set_option autoImplicit false

namespace FairDivision.FE.OrdinaryBalanceInnerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE

def Invariant {n m : ℕ}
    (A : Allocation n m) (i : Fin n) (σ : Env) : Prop :=
  σ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
  σ.vars "balance.agent" = i.val ∧
  σ.vars "balance.limit" = m ∧
  σ.vars "balance.count" =
    ordinaryOwnerPrefixCount A i (σ.vars "balance.item") ∧
  σ.vars "balance.item" ≤ m

def scanStep : Com :=
  .seq
    (.ite
      (.eq (.get "fe.owner" (.var "balance.item"))
        (.var "balance.agent"))
      (.assign "balance.count"
        (.add (.var "balance.count") (.lit 1)))
      .skip)
    (.assign "balance.item"
      (.add (.var "balance.item") (.lit 1)))

/-- One physical step advances the exact prefix count. -/
theorem scanStep_spec
    {n m : ℕ} (A : Allocation n m) (i : Fin n)
    (B : ℕ) (hnB : n < B) (hmB : m + 1 < B) :
    Spec B
      (fun σ => Invariant A i σ ∧
        σ.vars "balance.item" < m)
      scanStep
      (fun σ τ => Invariant A i τ ∧
        τ.vars "balance.item" =
          σ.vars "balance.item" + 1)
      13 := by
  intro σ ⟨hInv, hk⟩
  rcases hInv with ⟨hOwner, hAgent, hLimit, hCount, hItem⟩
  let k := σ.vars "balance.item"
  let g : Fin m := ⟨k, hk⟩
  have hkB : k < B := hk.trans (by omega)
  have hkNextB : k + 1 < B := by omega
  have hAgentB : i.val < B := i.isLt.trans hnB
  have hCurrentB : σ.vars "balance.count" < B := by
    rw [hCount]
    have hc := ordinaryOwnerPrefixCount_le A i (σ.vars "balance.item")
    omega
  have hIncrementB : σ.vars "balance.count" + 1 < B := by
    rw [hCount]
    have hc := ordinaryOwnerPrefixCount_le A i (σ.vars "balance.item")
    omega
  have hk' : k < m := hk
  have hOwnerLength : (σ.arrs "fe.owner").length = m := by
    rw [hOwner, rationalParetoOwnerWords_length]
  have hOwnerEntry :
      (σ.arrs "fe.owner")[k]? = some (A g).val := by
    rw [hOwner]
    rw [List.getElem?_eq_getElem (by
      simpa only [rationalParetoOwnerWords_length] using hk')]
    exact congrArg some (rationalParetoOwnerWords_get A g)
  have hOwnerWordB : (A g).val < B :=
    (A g).isLt.trans hnB
  have hGet :
      (Expr.get "fe.owner" (.var "balance.item")).evalB B σ = some (A g).val := by
    exact evalB_get
      (evalB_var (B := B) (σ := σ)
        (x := "balance.item") hkB)
      hOwnerEntry hOwnerWordB
  have hEq : (A g).val = i.val ↔ A g = i := by
    exact Fin.val_inj
  have hNext := ordinaryOwnerPrefixCount_step A i k hk
  run_vcg
  all_goals simp_all [Invariant, scanStep,
    Bop.apply_add, hNext, hEq, g, k,
    rationalParetoOwnerWords_length, Env.setVar]
  all_goals omega

def scanLoop : Com :=
  .seq (.assign "balance.item" (.lit 0))
    (.while (.lt (.var "balance.item")
      (.var "balance.limit")) scanStep)

def scanAgent : Com :=
  .seq (.assign "balance.count" (.lit 0)) scanLoop

/-- One selected agent's exact bundle size in `17m+8` RAM steps. -/
theorem scanAgent_spec
    {n m : ℕ} (A : Allocation n m)
    (i : Fin n) (B : ℕ)
    (hnB : n < B) (hmB : m + 1 < B) :
    Spec B
      (fun σ =>
        σ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
        σ.vars "balance.agent" = i.val ∧
        σ.vars "balance.limit" = m)
      scanAgent
      (fun _ τ =>
        τ.vars "balance.count" = (bundle A i).card ∧
        τ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
        τ.vars "balance.agent" = i.val ∧
        τ.vars "balance.limit" = m)
      (17 * m + 8) := by
  have hmB' : m < B := by omega
  have hLoop := Spec.forRangeZero
    "balance.item" "balance.limit" (Invariant A i)
    m 13 hmB'
    (fun _ h => h.2.2.2.2)
    (fun _ h => h.2.2.1)
    (scanStep_spec A i B hnB hmB)
  have hScanLoop : Spec B
      (fun σ =>
        σ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
        σ.vars "balance.agent" = i.val ∧
        σ.vars "balance.limit" = m ∧
        σ.vars "balance.count" = 0)
      scanLoop
      (fun _ τ =>
        τ.vars "balance.count" = (bundle A i).card ∧
        τ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
        τ.vars "balance.agent" = i.val ∧
        τ.vars "balance.limit" = m)
      (17 * m + 6) := by
    refine (hLoop.pre ?_).post ?_
    · intro σ ⟨hOwner, hAgent, hLimit, hCount⟩
      refine ⟨hOwner, hAgent, hLimit, ?_, by simp⟩
      simp [hCount, ordinaryOwnerPrefixCount_zero]
    · intro σ τ _ ⟨hInv, hCursor⟩
      rcases hInv with ⟨hOwner, hAgent, hLimit,
        hCount, _⟩
      refine ⟨?_, hOwner, hAgent, hLimit⟩
      rw [hCursor, ordinaryOwnerPrefixCount_full_eq_bundle_card]
        at hCount
      exact hCount
  intro σ ⟨hOwner, hAgent, hLimit⟩
  run_vcg [hScanLoop]
  all_goals clear hScanLoop hLoop
  all_goals simp_all [scanAgent, Invariant]

end FairDivision.FE.OrdinaryBalanceInnerRAM
