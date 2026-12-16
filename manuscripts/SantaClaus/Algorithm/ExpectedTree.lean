import SantaClaus.Algorithm.Normalize
import SantaClaus.Algorithm.TreeConditional

/-! Conditional expectations for a selected node. The deeper coins can be
fixed individually without changing the evaluation procedure. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)

abbrev CoinPlan (s : ExchangeInput) := History s → Agent s → ℝ

def meanSchedule : CoinPlan s := fun u i => (transition T u i : ℝ) / 4

def coinValue (p : CoinPlan s) (u : History s) : Agent s ⊕ Good s → ℝ
  | .inl i => p u i * childValue T A u i
  | .inr g => (charge T A u g : ℝ) / 4

def localValue (p : CoinPlan s) (u : History s) : ℝ :=
  (ownMass T u : ℝ) * valueMark (lossSC s.I.n s.h) Finset.univ (coinValue T A p u)

def valueTree (p : CoinPlan s) (u : History s) : ℕ → ℝ
  | 0 => localValue T A p u
  | k+1 => localValue T A p u + ∑ i, p u i * valueTree p (i :: u) k

def costTree (g : Good s) (u : History s) : ℕ → ℝ
  | 0 => (charge T A u g : ℝ) / 4
  | k+1 => (charge T A u g : ℝ) / 4 +
      ∑ i, meanSchedule T u i * costTree g (i :: u) k

def loadTree (p : CoinPlan s) (g : Good s) (u : History s) : ℕ → DualNumber ℝ
  | 0 => nodeMoment (d T A u g : ℝ) ((charge T A u g : ℝ) / 4)
  | k+1 => nodeMoment (d T A u g : ℝ) ((charge T A u g : ℝ) / 4) *
      ∏ i, keepMoment (p u i) (loadTree p g (i :: u) k)

theorem coinValue_mean (u : History s) (e : Agent s ⊕ Good s) :
    coinValue T A (meanSchedule T) u e = (z T A u e : ℝ) := by
  cases e <;> simp [coinValue, z, meanSchedule]

variable {T A}

theorem localValue_bound (h : Feasible T) (a : ExchangeTree.Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) :
    localValue T A (meanSchedule T) u ≤
      (ownMass T u : ℝ) * (2 * Real.exp (-(lossSC s.I.n s.h : ℝ) / 320)) := by
  unfold localValue
  rcases (h.localFlow u hu).mass.eq_or_lt with hz | hp
  · simp [ownMass, hz.symm]
  have ho : ownMass T u = 1 := by simp [ownMass, hne, hp.ne']
  rw [ho, Rat.cast_one, one_mul, one_mul]
  apply valueMark_bound
  · intro e _
    rw [coinValue_mean]
    have hh := (z_bounds h a u hu hne e).2
    unfold loss at hh
    exact_mod_cast hh
  · simp_rw [coinValue_mean]
    have hh := (Rat.cast_le (K := ℝ)).mpr (z_mean h a u hu hne hp)
    push_cast at hh
    exact hh

end SantaClaus
