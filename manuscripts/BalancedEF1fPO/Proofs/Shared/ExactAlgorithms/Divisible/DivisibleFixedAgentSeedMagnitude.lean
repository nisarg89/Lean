import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Divisible.DivisibleFixedAgentSeedData
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! Bounding the potential-box radius using the original signed valuation numerators. -/

set_option autoImplicit false
namespace FairDivision.FE.DivisibleFixedAgentSeedTM2

def valuesList {n : ℕ} (a : Input n) := List.ofFn fun c : Fin (n * a.m) =>
  a.values (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

def magnitude {n : ℕ} (a : Input n) := ((valuesList a).map fun q => q.num.natAbs).foldl max 1

def radius {n : ℕ} (a : Input n) : ℚ := 2 * ((magnitude a + 1 : ℕ) : ℚ)


theorem magnitude_ge_one {n : ℕ} (a : Input n) : 1 ≤ magnitude a := by
  have h : ∀ (xs : List ℕ) (b : ℕ), b ≤ xs.foldl max b := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => intro b; exact (le_max_left b x).trans (ih (max b x))
  exact h _ _

theorem magnitude_entry {n : ℕ} (a : Input n) (i : Fin n) (g : Fin a.m) :
    (a.values i g).num.natAbs ≤ magnitude a := by
  have h : ∀ (xs : List ℕ) (b q : ℕ), q ∈ xs → q ≤ xs.foldl max b := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        intro b q hq
        rcases List.mem_cons.mp hq with heq | hq
        · subst q
          exact (le_max_right b x).trans (by
            have hSeed : ∀ ys : List ℕ, ∀ z, z ≤ ys.foldl max z := by
              intro ys; induction ys with
              | nil => simp
              | cons y ys hy => intro z; exact (le_max_left z y).trans (hy (max z y))
            exact hSeed xs (max b x))
        · exact ih (max b x) q hq
  apply h
  apply List.mem_map.mpr
  refine ⟨a.values i g,?_,rfl⟩
  apply List.mem_ofFn.mpr
  exact ⟨finProdFinEquiv (i,g),by simp⟩

theorem abs_le_magnitude {n : ℕ} (a : Input n) (i : Fin n) (g : Fin a.m) :
    |(a.values i g : ℝ)| ≤ (magnitude a : ℝ) := by
  let q := a.values i g
  have hD : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hN : (q.num.natAbs : ℝ) ≤ (magnitude a : ℝ) := by exact_mod_cast magnitude_entry a i g
  have hQ : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q.den)]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hQ]
  exact (div_le_self (by positivity) hD).trans hN

end FairDivision.FE.DivisibleFixedAgentSeedTM2
