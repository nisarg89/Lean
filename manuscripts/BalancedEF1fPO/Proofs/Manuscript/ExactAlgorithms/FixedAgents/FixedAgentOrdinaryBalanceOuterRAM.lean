import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentOrdinaryBalanceInnerRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Counted physical balance decision over all FE agents

For each agent the inner owner-word scan returns its exact bundle size.
The outer loop compares that size with floor/ceiling quota and remembers
whether any row failed. Its zero flag is exactly `IsBalanced`. The quota
registers are expected to be loaded by the caller; that fixed arithmetic
initializer is separated below.
-/

set_option autoImplicit false

namespace FairDivision.FE.OrdinaryBalanceOuterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open OrdinaryBalanceInnerRAM

/-- The first `k` agents have valid bundle counts. -/
def Passed {n m : ℕ}
    (A : Allocation n m) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val < k →
    (bundle A i).card = m / n ∨
      (bundle A i).card = upperSize n m

theorem passed_zero {n m : ℕ}
    (A : Allocation n m) : Passed A 0 := by
  intro i hi
  omega

theorem passed_succ {n m : ℕ}
    (A : Allocation n m) (k : ℕ) (hk : k < n) :
    Passed A (k + 1) ↔
      Passed A k ∧
        ((bundle A ⟨k, hk⟩).card = m / n ∨
          (bundle A ⟨k, hk⟩).card = upperSize n m) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      exact h i (by omega)
    · exact h ⟨k, hk⟩ (by change k < k + 1; omega)
  · rintro ⟨hprev, hcurrent⟩ i hi
    by_cases hlt : i.val < k
    · exact hprev i hlt
    · have heq : i = ⟨k, hk⟩ := Fin.ext (by change i.val = k; omega)
      exact heq ▸ hcurrent

theorem passed_full_iff_balanced
    {n m : ℕ} (A : Allocation n m) :
    Passed A n ↔ IsBalanced A := by
  simp [Passed, IsBalanced]

/-- Compare one computed bundle count against the two quota words. -/
def checkCount : Com :=
  .ite (.eq (.var "balance.count")
      (.var "balance.lower"))
    .skip
    (.ite (.eq (.var "balance.count")
        (.var "balance.upper"))
      .skip
      (.assign "balance.bad" (.lit 1)))

/-- A zero bad flag survives precisely when this row has an allowed
count. Every branch has at most ten instructions. -/
theorem checkCount_spec
    (B c lower upper : ℕ)
    (hcB : c < B) (hLowerB : lower < B)
    (hUpperB : upper < B) (hOne : 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "balance.count" = c ∧
        σ.vars "balance.lower" = lower ∧
        σ.vars "balance.upper" = upper ∧
        σ.vars "balance.bad" ≤ 1)
      checkCount
      (fun σ τ =>
        τ.vars "balance.bad" ≤ 1 ∧
        (τ.vars "balance.bad" = 0 ↔
          σ.vars "balance.bad" = 0 ∧
            (c = lower ∨ c = upper)))
      10 := by
  intro σ ⟨hc, hlower, hupper, hbad⟩
  by_cases hfirst : c = lower
  · run_vcg
    all_goals simp_all [checkCount, hfirst, hbad]
  · by_cases hsecond : c = upper
    · run_vcg
      all_goals simp_all [checkCount, hfirst, hsecond, hbad]
    · run_vcg
      all_goals simp_all [checkCount, hfirst, hsecond, hbad]

/-- Outer-loop state with its exact prefix acceptance invariant. -/
def Invariant {n m : ℕ}
    (A : Allocation n m) (σ : Env) : Prop :=
  σ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
  σ.vars "fe.n" = n ∧
  σ.vars "balance.limit" = m ∧
  σ.vars "balance.agent" ≤ n ∧
  σ.vars "balance.bad" ≤ 1 ∧
  (σ.vars "balance.bad" = 0 ↔
    Passed A (σ.vars "balance.agent")) ∧
  σ.vars "balance.lower" = m / n ∧
  σ.vars "balance.upper" = upperSize n m

def agentStep : Com :=
  .seq scanAgent
    (.seq checkCount
      (.assign "balance.agent"
        (.add (.var "balance.agent") (.lit 1))))

/-- One agent scan/check/advance costs at most `17m+22` instructions. -/
theorem agentStep_spec
    {n m : ℕ} (A : Allocation n m)
    (B : ℕ) (hnB : n < B) (hmB : m + 1 < B)
    (hOne : 1 < B) :
    Spec B
      (fun σ => Invariant A σ ∧
        σ.vars "balance.agent" < n)
      agentStep
      (fun σ τ => Invariant A τ ∧
        τ.vars "balance.agent" =
          σ.vars "balance.agent" + 1)
      (17 * m + 22) := by
  intro σ ⟨hInv, hk⟩
  rcases hInv with ⟨hOwner, hN, hLimit, hAgentLe,
    hBad, hPassed, hLower, hUpper⟩
  let i : Fin n := ⟨σ.vars "balance.agent", hk⟩
  obtain ⟨υ, hrScan, hCount, hOwnerΥ,
    hAgentΥ, hLimitΥ⟩ :=
    (scanAgent_spec A i B hnB hmB) σ
      ⟨hOwner, rfl, hLimit⟩
  have hBadΥ : υ.vars "balance.bad" =
      σ.vars "balance.bad" :=
    hrScan.frame_var _ (by decide)
  have hLowerΥ : υ.vars "balance.lower" = m / n :=
    (hrScan.frame_var _ (by decide)).trans hLower
  have hUpperΥ : υ.vars "balance.upper" = upperSize n m :=
    (hrScan.frame_var _ (by decide)).trans hUpper
  have hCountB : (bundle A i).card < B := by
    have hcard : (bundle A i).card ≤ m := by
      calc
        (bundle A i).card ≤
            (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    omega
  have hLowerB : m / n < B :=
    (Nat.div_le_self _ _).trans_lt (by omega)
  have hUpperB : upperSize n m < B := by
    have hDiv : m / n ≤ m := Nat.div_le_self _ _
    dsimp [upperSize]
    split_ifs <;> omega
  obtain ⟨θ, hrCheck, hBadθ, hGoodθ⟩ :=
    (checkCount_spec B (bundle A i).card
      (m / n) (upperSize n m)
      hCountB hLowerB hUpperB hOne)
      υ ⟨hCount, hLowerΥ, hUpperΥ,
        by simpa [hBadΥ] using hBad⟩
  have hAgentθ : θ.vars "balance.agent" = i.val :=
    (hrCheck.frame_var _ (by decide)).trans hAgentΥ
  have hAgentNextB : i.val + 1 < B :=
    lt_of_le_of_lt i.isLt hnB
  let τ := θ.setVar "balance.agent" (i.val + 1)
  have hrNext : Run B
      (.assign "balance.agent"
        (.add (.var "balance.agent") (.lit 1)))
      θ τ 4 := by
    exact Run.assign (by
      simpa [hAgentθ, Bop.apply_add] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := θ)
            (x := "balance.agent")
            (hAgentθ ▸ i.isLt.trans hnB))
          (evalB_lit hOne)
          (by simpa [hAgentθ, Bop.apply_add]
            using hAgentNextB)))
  have hOwnerτ : τ.arrs "fe.owner" =
      rationalParetoOwnerWords A := by
    rw [show τ.arrs "fe.owner" = θ.arrs "fe.owner" by rfl,
      hrCheck.frame_arr _ (by decide)]
    exact hOwnerΥ
  have hLimitτ : τ.vars "balance.limit" = m := by
    simpa [τ] using
      (hrCheck.frame_var _ (by decide)).trans hLimitΥ
  have hLowerτ : τ.vars "balance.lower" = m / n := by
    simpa [τ] using
      (hrCheck.frame_var _ (by decide)).trans hLowerΥ
  have hUpperτ : τ.vars "balance.upper" = upperSize n m := by
    simpa [τ] using
      (hrCheck.frame_var _ (by decide)).trans hUpperΥ
  have hBadτ : τ.vars "balance.bad" =
      θ.vars "balance.bad" := by simp [τ]
  have hNτ : τ.vars "fe.n" = n := by
    simp only [τ, vars_setVar, if_neg (by decide :
      "fe.n" ≠ "balance.agent")]
    rw [hrCheck.frame_var _ (by decide),
      hrScan.frame_var _ (by decide)]
    exact hN
  have hPassedτ :
      (τ.vars "balance.bad" = 0 ↔
        Passed A (τ.vars "balance.agent")) := by
    have hOld : υ.vars "balance.bad" = 0 ↔
        Passed A i.val := by
      rw [hBadΥ]
      simpa [i] using hPassed
    have hNext := passed_succ A i.val i.isLt
    have hFlag : θ.vars "balance.bad" = 0 ↔
        Passed A (i.val + 1) := by
      rw [hGoodθ, hOld]
      exact hNext.symm
    simpa [τ] using hFlag
  refine ⟨τ, ?_, ?_, by simp [τ, i]⟩
  · simpa [agentStep, Nat.add_assoc] using
      hrScan.seq (hrCheck.seq hrNext)
  · exact ⟨hOwnerτ, hNτ, hLimitτ,
      by simp [τ, i]; omega,
      by simpa [hBadτ] using hBadθ,
      hPassedτ, hLowerτ, hUpperτ⟩

def scanAgents : Com :=
  .seq (.assign "balance.agent" (.lit 0))
    (.while (.lt (.var "balance.agent")
      (.var "fe.n")) agentStep)

def checkBalanced : Com :=
  .seq (.assign "balance.bad" (.lit 0)) scanAgents

/-- After loaded quota words, the physical zero flag is exactly the
manuscript balanced-allocation predicate. -/
theorem checkBalanced_spec
    {n m : ℕ} (A : Allocation n m)
    (B : ℕ) (hnB : n < B) (hmB : m + 1 < B)
    (hOne : 1 < B) :
    Spec B
      (fun σ =>
        σ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
        σ.vars "fe.n" = n ∧
        σ.vars "balance.limit" = m ∧
        σ.vars "balance.lower" = m / n ∧
        σ.vars "balance.upper" = upperSize n m)
      checkBalanced
      (fun _ τ =>
        τ.vars "balance.bad" ≤ 1 ∧
        (τ.vars "balance.bad" = 0 ↔ IsBalanced A))
      ((17 * m + 26) * n + 8) := by
  have hLoop := Spec.forRangeZero
    "balance.agent" "fe.n" (Invariant A)
    n (17 * m + 22) hnB
    (fun _ h => by
      rcases h with ⟨_, _, _, hAgentLe, _, _, _, _⟩
      exact hAgentLe)
    (fun _ h => by
      rcases h with ⟨_, hN, _, _, _, _, _, _⟩
      exact hN)
    (agentStep_spec A B hnB hmB hOne)
  have hScan : Spec B
      (fun σ =>
        σ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
        σ.vars "fe.n" = n ∧
        σ.vars "balance.limit" = m ∧
        σ.vars "balance.lower" = m / n ∧
        σ.vars "balance.upper" = upperSize n m ∧
        σ.vars "balance.bad" = 0)
      scanAgents
      (fun _ τ =>
        τ.vars "balance.bad" ≤ 1 ∧
        (τ.vars "balance.bad" = 0 ↔ IsBalanced A))
      ((17 * m + 26) * n + 6) := by
    refine (hLoop.pre ?_).post ?_
    · intro σ ⟨hOwner, hN, hLimit, hLower, hUpper, hBad⟩
      refine ⟨hOwner, hN, hLimit, by simp, by simp [hBad], ?_,
        hLower, hUpper⟩
      simp [hBad, passed_zero]
    · intro σ τ _ ⟨hInv, hCursor⟩
      rcases hInv with ⟨_, _, _, _, hBad, hFlag, _, _⟩
      rw [hCursor, passed_full_iff_balanced] at hFlag
      exact ⟨hBad, hFlag⟩
  intro σ ⟨hOwner, hN, hLimit, hLower, hUpper⟩
  run_vcg [hScan]
  all_goals clear hScan hLoop
  all_goals simp_all [checkBalanced, Invariant]

end FairDivision.FE.OrdinaryBalanceOuterRAM
