import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackRAM
import Mathlib.Tactic

/-!
# Physical computation of the bitonic schedule level

Repeated doubling computes `clog 2 K` in one fixed RAM loop. The
bound `B` is explicit, so every intermediate power and counter value
is checked rather than silently using unbounded arithmetic. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicLevelRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackRAM

def LevelInvariant
    (K k : ℕ) (σ : Env) : Prop :=
  ∃ j, j ≤ k ∧
    σ.vars "schedule.level" = j ∧
    σ.vars "schedule.power" = 2 ^ j ∧
    σ.vars "sorter.copy.limit" = K

theorem findScheduleLevel_spec
    (B K : ℕ) (σ : Env)
    (hK : σ.vars "sorter.copy.limit" = K)
    (hKB : K < B)
    (hLevelB : Nat.clog 2 K < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B) :
    ∃ τ, Run B findScheduleLevel σ τ
        (12 * Nat.clog 2 K + 8) ∧
      τ.vars "schedule.level" =
        Nat.clog 2 K ∧
      τ.vars "schedule.power" =
        2 ^ Nat.clog 2 K ∧
      τ.vars "sorter.copy.limit" = K := by
  let k := Nat.clog 2 K
  let I := LevelInvariant K k
  let V : Env → ℕ := fun ρ =>
    k - ρ.vars "schedule.level"
  let condition : Cond :=
    .lt (.var "schedule.power")
      (.var "sorter.copy.limit")
  let body : Com :=
    .seq (.assign "schedule.power"
        (.mul (.var "schedule.power")
          (.lit 2)))
      (.assign "schedule.level"
        (.add (.var "schedule.level")
          (.lit 1)))
  have hdef : ∀ ρ, I ρ →
      ∃ value, condition.evalB B ρ =
        some value := by
    intro ρ ⟨j, hj, hlevel,
      hpower, hlimit⟩
    have hpowBound : 2 ^ j < B :=
      (Nat.pow_le_pow_right (by decide)
        hj).trans_lt
          (by simpa [k] using hPowerB)
    have ePower :
        (Expr.var "schedule.power").evalB B ρ =
          some (2 ^ j) := by
      simpa [hpower] using
        (evalB_var (B := B) (σ := ρ)
          (x := "schedule.power")
          (by simpa [hpower] using
            hpowBound))
    have eK :
        (Expr.var "sorter.copy.limit").evalB B ρ =
          some K := by
      simpa [hlimit] using
        (evalB_var (B := B) (σ := ρ)
          (x := "sorter.copy.limit")
          (by simpa [hlimit] using hKB))
    exact ⟨decide (2 ^ j < K),
      by simpa [condition] using
        evalB_condLt ePower eK⟩
  have hstep : ∀ ρ, I ρ →
      condition.evalB B ρ = some true →
      ∃ θ, Run B body ρ θ 8 ∧
        I θ ∧ V θ < V ρ := by
    intro ρ ⟨j, hj, hlevel,
      hpower, hlimit⟩ htrue
    have hpowBound : 2 ^ j < B :=
      (Nat.pow_le_pow_right (by decide)
        hj).trans_lt
          (by simpa [k] using hPowerB)
    have ePower :
        (Expr.var "schedule.power").evalB B ρ =
          some (2 ^ j) := by
      simpa [hpower] using
        (evalB_var (B := B) (σ := ρ)
          (x := "schedule.power")
          (by simpa [hpower] using
            hpowBound))
    have eK :
        (Expr.var "sorter.copy.limit").evalB B ρ =
          some K := by
      simpa [hlimit] using
        (evalB_var (B := B) (σ := ρ)
          (x := "sorter.copy.limit")
          (by simpa [hlimit] using hKB))
    have hlt : 2 ^ j < K := by
      have hc :
          condition.evalB B ρ =
            some (decide (2 ^ j < K)) := by
        simpa [condition] using
          evalB_condLt ePower eK
      rw [htrue] at hc
      simpa using
        (Option.some.inj hc).symm
    have hjlt : j < k :=
      (Nat.lt_clog_iff_pow_lt
        (by decide : 1 < 2)).2 hlt
    have hNextPowerB : 2 ^ (j + 1) < B :=
      (Nat.pow_le_pow_right (by decide)
        (by omega : j + 1 ≤ k)).trans_lt
          (by simpa [k] using hPowerB)
    have hTwoB : 2 < B := by
      have hpowOne : 1 ≤ 2 ^ j :=
        Nat.one_le_pow j 2 (by decide)
      have hdoubleBound : 2 ^ j * 2 < B := by
        simpa only [Nat.pow_succ] using hNextPowerB
      omega
    have eTwo :
        (Expr.lit 2).evalB B ρ =
          some 2 := evalB_lit hTwoB
    have eDouble :
        (Expr.mul (.var "schedule.power")
          (.lit 2)).evalB B ρ =
            some (2 ^ (j + 1)) := by
      have hEval := evalB_bin (op := .mul) ePower eTwo
        (by simpa only [Bop.apply_mul, Nat.pow_succ]
          using hNextPowerB)
      simpa only [Bop.apply_mul,
        Nat.pow_succ] using hEval
    let υ := ρ.setVar
      "schedule.power" (2 ^ (j + 1))
    have rPower : Run B
        (.assign "schedule.power"
          (.mul (.var "schedule.power")
            (.lit 2)))
        ρ υ 4 := by
      simpa [υ, Expr.size] using
        (Run.assign eDouble)
    have hJNextB : j + 1 < B := by
      have hkB : k < B := by
        simpa [k] using hLevelB
      omega
    have eJ :
        (Expr.var "schedule.level").evalB B υ =
          some j := by
      simpa [υ, hlevel] using
        (evalB_var (B := B) (σ := υ)
          (x := "schedule.level")
          (by simpa [υ, hlevel] using
            (show j < B by omega)))
    have eOne :
        (Expr.lit 1).evalB B υ =
          some 1 := evalB_lit (by omega)
    have eJNext :
        (Expr.add (.var "schedule.level")
          (.lit 1)).evalB B υ =
            some (j + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eJ eOne hJNextB)
    let θ := υ.setVar
      "schedule.level" (j + 1)
    have rLevel : Run B
        (.assign "schedule.level"
          (.add (.var "schedule.level")
            (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        (Run.assign eJNext)
    refine ⟨θ,
      by simpa [body] using
        rPower.seq rLevel,
      ?_, ?_⟩
    · refine ⟨j + 1, by omega,
        by simp [θ], ?_, ?_⟩
      · simp [θ, υ]
      · simpa [θ, υ] using hlimit
    · simp [V, θ, υ, hlevel]
      omega
  let σ₀ := σ.setVar "schedule.level" 0
  have rZero : Run B
      (.assign "schedule.level" (.lit 0))
      σ σ₀ 2 := by
    simpa [σ₀, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  let σ₁ := σ₀.setVar "schedule.power" 1
  have hOneB : 1 < B := by
    have hpowOne : 1 ≤ 2 ^ k :=
      Nat.one_le_pow k 2 (by decide)
    have hpowB : 2 ^ k < B := by
      simpa [k] using hPowerB
    omega
  have rOne : Run B
      (.assign "schedule.power" (.lit 1))
      σ₀ σ₁ 2 := by
    simpa [σ₁, Expr.size] using
      (Run.assign
        (evalB_lit hOneB))
  have hI₁ : I σ₁ := by
    refine ⟨0, by omega, ?_, ?_, ?_⟩
    · simp [σ₁, σ₀]
    · simp [σ₁]
    · simpa [σ₁, σ₀] using hK
  obtain ⟨τ, rLoop,
    ⟨j, hj, hlevel, hpower, hlimit⟩,
    hfalse⟩ :=
    Run.while_count I V 8 hdef hstep hI₁
  have hpowBound : 2 ^ j < B :=
    (Nat.pow_le_pow_right (by decide)
      hj).trans_lt
        (by simpa [k] using hPowerB)
  have ePower :
      (Expr.var "schedule.power").evalB B τ =
        some (2 ^ j) := by
    simpa [hpower] using
      (evalB_var (B := B) (σ := τ)
        (x := "schedule.power")
        (by simpa [hpower] using
          hpowBound))
  have eK :
      (Expr.var "sorter.copy.limit").evalB B τ =
        some K := by
    simpa [hlimit] using
      (evalB_var (B := B) (σ := τ)
        (x := "sorter.copy.limit")
        (by simpa [hlimit] using hKB))
  have hnot : ¬ 2 ^ j < K := by
    intro hlt
    have hc :
        condition.evalB B τ = some true := by
      simpa [condition, hlt] using
        evalB_condLt ePower eK
    rw [hfalse] at hc
    cases hc
  have hjEq : j = k := by
    have hkLe : k ≤ j := by
      exact Nat.clog_le_of_le_pow
        (by omega : K ≤ 2 ^ j)
    omega
  have rAll : Run B findScheduleLevel
      σ τ (12 * k + 8) := by
    have r := rZero.seq (rOne.seq rLoop)
    simpa only [findScheduleLevel, condition, body] using
      r.mono (K' := 12 * k + 8) (by
        simp [V, σ₁, σ₀, condition, Cond.size, Expr.size] <;> omega)
  exact ⟨τ,
    by simpa [k] using rAll,
    by simpa [k, hjEq] using hlevel,
    by simpa [k, hjEq] using hpower,
    hlimit⟩

end StrongSpernerBitonicLevelRAM
end FairDivision.FE.Hardness
