import SantaClaus.Algorithm.NodeLists

/-! A valid schedule cannot select any zero-mass child. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput}

def SupportedSchedule (T : History s → ExchangeTree.Flow s) (p : CoinPlan s) : Prop :=
  ∀ u : History s, u.length ≤ s.h → ∀ i,
    0 ≤ p u i ∧ p u i ≤ 1 ∧ (transition T u i = 0 → p u i = 0)

def BinarySchedule (p : CoinPlan s) : Prop :=
  ∀ u : History s, u.length ≤ s.h → ∀ i, p u i = 0 ∨ p u i = 1

variable {T : History s → ExchangeTree.Flow s} {p : CoinPlan s}

theorem supported_mean (h : Feasible T) : SupportedSchedule T (meanSchedule T) := by
  intro u hu i
  have h₀ : 0 ≤ (transition T u i : ℝ) := by exact_mod_cast (h.transition_bounds u hu i).1
  have h₁ : (transition T u i : ℝ) ≤ 1 := by exact_mod_cast (h.transition_bounds u hu i).2
  unfold meanSchedule
  exact ⟨by positivity,by linarith,fun he => by simp [he]⟩

theorem SupportedSchedule.child (hs : SupportedSchedule T p) (h : Feasible T)
    (u : History s) (hu : u.length < s.h) (hp : 0 < (T u).mass)
    (i : Agent s) (hi : p u i = 1) : 0 < (T (i :: u)).mass := by
  rw [h.child_mass u hu i]
  refine mul_pos hp (lt_of_le_of_ne (h.transition_bounds u hu.le i).1 ?_)
  intro he
  exact zero_ne_one (((hs u hu.le i).2.2 he.symm).symm.trans hi)

theorem SupportedSchedule.bottom (hs : SupportedSchedule T p) (h : Feasible T)
    (u : History s) (hu : u.length = s.h) (i : Agent s) : p u i = 0 := by
  apply (hs u hu.le i).2.2
  rw [transition,(h.localFlow u hu.le).bottom hu i,zero_div]

end SantaClaus
