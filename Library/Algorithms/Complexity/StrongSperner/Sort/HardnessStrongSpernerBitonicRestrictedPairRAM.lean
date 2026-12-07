import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackPopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# Physical filtering and storage of one comparator pair

The checked network restricts both comparator endpoints to the public
copy count. This is the exact bounded RAM step that implements that
filter and appends an accepted pair to the two schedule arrays. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicRestrictedPairRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackRAM
open MarketTagArrayPrefix

def storedPairState
    (σ : Env) (K cursor low high : ℕ) : Env :=
  if low < K ∧ high < K then
    ((σ.setArr "sorter.schedule.low"
        cursor low).setArr
        "sorter.schedule.high"
        cursor high).setVar
          "schedule.out" (cursor + 1)
  else σ

theorem storeRestrictedPair_run
    (B K cursor low high : ℕ)
    (σ : Env)
    (hK : σ.vars "sorter.copy.limit" = K)
    (hCursor : σ.vars "schedule.out" = cursor)
    (hLow : σ.vars "schedule.low" = low)
    (hHigh : σ.vars "schedule.high" = high)
    (hKB : K < B)
    (hCursorNextB : cursor + 1 < B)
    (hLowB : low < B)
    (hHighB : high < B)
    (hLowLength : low < K → high < K →
      cursor <
        (σ.arrs "sorter.schedule.low").length)
    (hHighLength : low < K → high < K →
      cursor <
        (σ.arrs "sorter.schedule.high").length) :
    Run B storeRestrictedPair σ
      (storedPairState σ K cursor low high) 18 := by
  have hcommand : storeRestrictedPair =
      .ite (.lt (.var "schedule.low")
          (.var "sorter.copy.limit"))
        (.ite (.lt (.var "schedule.high")
            (.var "sorter.copy.limit"))
          (.seq (.store "sorter.schedule.low"
              (.var "schedule.out") (.var "schedule.low"))
            (.seq (.store "sorter.schedule.high"
                (.var "schedule.out") (.var "schedule.high"))
              (.assign "schedule.out"
                (.add (.var "schedule.out") (.lit 1)))))
          .skip)
        .skip := by rfl
  have eK :
      (Expr.var "sorter.copy.limit").evalB B σ =
        some K := by
    simpa [hK] using
      (evalB_var (B := B) (σ := σ)
        (x := "sorter.copy.limit")
        (by simpa [hK] using hKB))
  have eLow :
      (Expr.var "schedule.low").evalB B σ =
        some low := by
    simpa [hLow] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.low")
        (by simpa [hLow] using hLowB))
  have eHigh :
      (Expr.var "schedule.high").evalB B σ =
        some high := by
    simpa [hHigh] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.high")
        (by simpa [hHigh] using hHighB))
  have eCursor :
      (Expr.var "schedule.out").evalB B σ =
        some cursor := by
    simpa [hCursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.out")
        (by simpa [hCursor] using
          (lt_trans
            (Nat.lt_succ_self cursor)
            hCursorNextB)))
  have cLow :
      (Cond.lt (.var "schedule.low")
        (.var "sorter.copy.limit")).evalB B σ =
          some (decide (low < K)) :=
    evalB_condLt eLow eK
  by_cases hLowKeep : low < K
  · have cLowTrue :
        (Cond.lt (.var "schedule.low")
          (.var "sorter.copy.limit")).evalB B σ =
            some true := by
      simpa [hLowKeep] using cLow
    have cHigh :
        (Cond.lt (.var "schedule.high")
          (.var "sorter.copy.limit")).evalB B σ =
            some (decide (high < K)) :=
      evalB_condLt eHigh eK
    by_cases hHighKeep : high < K
    · have cHighTrue :
          (Cond.lt (.var "schedule.high")
            (.var "sorter.copy.limit")).evalB B σ =
              some true := by
        simpa [hHighKeep] using cHigh
      let σ₁ := σ.setArr
        "sorter.schedule.low" cursor low
      have rLow : Run B
          (.store "sorter.schedule.low"
            (.var "schedule.out")
            (.var "schedule.low"))
          σ σ₁ 3 := by
        simpa [σ₁, Expr.size] using
          (Run.store eCursor eLow
            (hLowLength hLowKeep hHighKeep))
      have eCursor₁ :
          (Expr.var "schedule.out").evalB B σ₁ =
            some cursor := by
        simpa [σ₁] using eCursor
      have eHigh₁ :
          (Expr.var "schedule.high").evalB B σ₁ =
            some high := by
        simpa [σ₁] using eHigh
      let σ₂ := σ₁.setArr
        "sorter.schedule.high" cursor high
      have rHigh : Run B
          (.store "sorter.schedule.high"
            (.var "schedule.out")
            (.var "schedule.high"))
          σ₁ σ₂ 3 := by
        have hlen :
            cursor <
              (σ₁.arrs
                "sorter.schedule.high").length := by
          simpa [σ₁, Env.setArr] using
            (hHighLength hLowKeep hHighKeep)
        simpa [σ₂, Expr.size] using
          (Run.store eCursor₁ eHigh₁ hlen)
      have eCursor₂ :
          (Expr.var "schedule.out").evalB B σ₂ =
            some cursor := by
        simpa [σ₂, σ₁] using eCursor
      have eOne :
          (Expr.lit 1).evalB B σ₂ =
            some 1 := evalB_lit (by omega)
      have eNext :
          (Expr.add (.var "schedule.out")
            (.lit 1)).evalB B σ₂ =
              some (cursor + 1) := by
        simpa only [Bop.apply_add] using
          (evalB_bin (op := .add) eCursor₂ eOne
            hCursorNextB)
      let τ := σ₂.setVar
        "schedule.out" (cursor + 1)
      have rInc : Run B
          (.assign "schedule.out"
            (.add (.var "schedule.out")
              (.lit 1)))
          σ₂ τ 4 := by
        simpa [τ, Expr.size] using
          (Run.assign eNext)
      have rInner : Run B
          (.ite
            (.lt (.var "schedule.high")
              (.var "sorter.copy.limit"))
            (.seq
              (.store "sorter.schedule.low"
                (.var "schedule.out")
                (.var "schedule.low"))
              (.seq
                (.store "sorter.schedule.high"
                  (.var "schedule.out")
                  (.var "schedule.high"))
                (.assign "schedule.out"
                  (.add (.var "schedule.out")
                    (.lit 1)))))
            .skip) σ τ 14 := by
        simpa [Cond.size, Expr.size] using
          Run.ite_true cHighTrue
            (rLow.seq (rHigh.seq rInc))
      have rAll : Run B storeRestrictedPair
          σ τ 18 := by
        rw [hcommand]
        simpa only [Cond.size, Expr.size] using
          Run.ite_true cLowTrue rInner
      simpa [storedPairState, hLowKeep,
        hHighKeep, τ, σ₁, σ₂] using
          rAll
    · have cHighFalse :
          (Cond.lt (.var "schedule.high")
            (.var "sorter.copy.limit")).evalB B σ =
              some false := by
        simpa [hHighKeep] using cHigh
      have rInner : Run B
          (.ite
            (.lt (.var "schedule.high")
              (.var "sorter.copy.limit"))
            (.seq
              (.store "sorter.schedule.low"
                (.var "schedule.out")
                (.var "schedule.low"))
              (.seq
                (.store "sorter.schedule.high"
                  (.var "schedule.out")
                  (.var "schedule.high"))
                (.assign "schedule.out"
                  (.add (.var "schedule.out")
                    (.lit 1)))))
            .skip) σ σ 5 := by
        simpa [Cond.size, Expr.size] using
          Run.ite_false cHighFalse Run.skip
      have rAll : Run B storeRestrictedPair
          σ σ 9 := by
        rw [hcommand]
        simpa only [Cond.size, Expr.size] using
          Run.ite_true cLowTrue rInner
      simpa [storedPairState, hHighKeep] using
        rAll.mono (K' := 18) (by omega)
  · have cLowFalse :
        (Cond.lt (.var "schedule.low")
          (.var "sorter.copy.limit")).evalB B σ =
            some false := by
      simpa [hLowKeep] using cLow
    have rAll : Run B storeRestrictedPair
        σ σ 5 := by
      rw [hcommand]
      simpa only [Cond.size, Expr.size] using
        Run.ite_false cLowFalse Run.skip
    simpa [storedPairState, hLowKeep]
      using rAll.mono (K' := 18) (by omega)

/-- In the accepted branch, the two physical stores extend the
completed schedule prefixes in lockstep. -/
theorem storedPairState_prefix_accept
    (σ : Env) (K cursor low high : ℕ)
    (targetLow targetHigh : List ℕ)
    (hAccept : low < K ∧ high < K)
    (hLowPrefix : PrefixFilled targetLow
      (σ.arrs "sorter.schedule.low") cursor)
    (hHighPrefix : PrefixFilled targetHigh
      (σ.arrs "sorter.schedule.high") cursor)
    (hLowIndex : cursor < targetLow.length)
    (hHighIndex : cursor < targetHigh.length)
    (hLowAt : targetLow[cursor] = low)
    (hHighAt : targetHigh[cursor] = high) :
    PrefixFilled targetLow
        ((storedPairState σ K cursor low high).arrs
          "sorter.schedule.low") (cursor + 1) ∧
      PrefixFilled targetHigh
        ((storedPairState σ K cursor low high).arrs
          "sorter.schedule.high") (cursor + 1) := by
  have hLowStep := PrefixFilled.step
    targetLow (σ.arrs "sorter.schedule.low")
    cursor hLowPrefix hLowIndex
  have hHighStep := PrefixFilled.step
    targetHigh (σ.arrs "sorter.schedule.high")
    cursor hHighPrefix hHighIndex
  constructor
  · simpa [storedPairState, hAccept,
      Env.setArr, Env.setVar, hLowAt]
      using hLowStep
  · simpa [storedPairState, hAccept,
      Env.setArr, Env.setVar, hHighAt]
      using hHighStep

/-- A discarded pair changes neither schedule column nor cursor. -/
theorem storedPairState_reject
    (σ : Env) (K cursor low high : ℕ)
    (hReject : ¬ (low < K ∧ high < K)) :
    storedPairState σ K cursor low high = σ := by
  simp [storedPairState, hReject]

end StrongSpernerBitonicRestrictedPairRAM
end FairDivision.FE.Hardness
