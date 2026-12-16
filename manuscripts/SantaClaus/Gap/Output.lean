import SantaClaus.Gap.Charges

/-! The allocation output guarantee, independent of its generating machine. -/
noncomputable section
namespace SantaClaus

def GapOutput (x : GapSource) (I : Inst) (A : ℕ) (c C : ℝ) : Prop :=
  Restricted I ∧ I.n ≤ I.m ∧ I.m ≤ 2 * I.n ∧
  (2 : ℝ) ^ (c * x.H) ≤ I.n ∧ (I.n : ℝ) ≤ (2 : ℝ) ^ (C * x.H) ∧
  (2 : ℝ) ^ (c * x.H / (x.K : ℝ) ^ x.d) ≤ A ∧ A ≤ I.n ∧
  (gapYes x → opt I = 1) ∧ (¬ gapYes x → opt I < 1 / (A : ℚ))

end SantaClaus
