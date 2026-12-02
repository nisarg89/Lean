import FairDivision.Cake.Model

/-! Positive weights with a common minimum and a factor-two spread. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

abbrev Weights (k : ℕ) := Agent k → ℝ

def Balanced {k : ℕ} (w : Weights k) (a : ℝ) : Prop :=
  0 < k ∧ 0 < a ∧ (∃ i, w i = a) ∧ (∑ i, w i) = 1 ∧ ∀ i, a ≤ w i ∧ w i ≤ 2 * a

end FairDivision.Cake
