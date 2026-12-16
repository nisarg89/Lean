import SantaClaus.Algorithm.RootConservation
import SantaClaus.Algorithm.TerminalReindex

/-! Cycle rounding fixes the initial terminals without increasing the estimator.
The number of numerator updates is bounded by the support size. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput}

structure RoundedRoot (T : History s → ExchangeTree.Flow s) (x : RootEdge s → ℚ) : Prop where
  binary : ∀ e, x e = 0 ∨ x e = 1
  balance : ∀ v, (rootNetwork s).netRat x v = (rootDemand s v : ℚ)
  keep : ∀ e, rootRat (T []) e = 0 → x e = 0

theorem round_root {T : History s → ExchangeTree.Flow s} {A : Parts s}
    (h : Feasible T) (a : ExchangeTree.Partition T A) :
    let D := arcDen (rootRat (T []))
    let x := arcNum (rootRat (T []))
    ∃ y k, k ≤ (fractionalArcs D x).card ∧
      CycleTrace (rootNetwork s) D (rootDemand s) (networkMark T A D) x y k ∧
      RoundedRoot T (fun e => (y e : ℚ) / D) ∧
      selectionMark T A (fun i => (y (rootExit s i) : ℝ) / D) (meanSchedule T) < 1 := by
  intro D x
  obtain ⟨y,k,hk,ht,hy,hint,hkeep,hscore⟩ :=
    integral_rounding (root_feasible h) (networkMark_concave h a D)
  have hd : (0 : ℚ) < D := by exact_mod_cast hy.1
  refine ⟨y,k,hk,ht,⟨?_,(rootNetwork s).netRat_of_scaled hy,?_⟩,?_⟩
  · intro e
    rcases hint e with he|he
    · exact Or.inl (by rw [he,Int.cast_zero,zero_div])
    · exact Or.inr (by rw [he]; exact div_self hd.ne')
  · intro e he
    have hx : x e = 0 := by
      have hh := arcNum_eq (rootRat (T [])) e
      rw [he,mul_zero] at hh
      exact_mod_cast hh
    have hz : ¬UnitNetwork.fractional D x e := by
      simp [UnitNetwork.fractional,hx]
    rw [(hkeep e hz).trans hx, Int.cast_zero, zero_div]
  · rw [networkMark_eq, networkMark_eq] at hscore
    have hp : (fun i => (x (rootExit s i) : ℝ) / D) =
        fun i => (transition T [] i : ℝ) := funext (root_terminal_prob h)
    change selectionMark T A _ _ ≤ selectionMark T A (fun i => (x (rootExit s i) : ℝ) / D)
      (meanSchedule T) at hscore
    rw [hp] at hscore
    exact lt_of_le_of_lt hscore (selectionMark_small h a)

end SantaClaus
