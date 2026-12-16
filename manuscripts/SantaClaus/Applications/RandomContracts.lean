import Algorithms.SC.Classes
import FairDivision.SC.Model

/-! Randomized decision and approximation guarantees. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

def OneSidedSC (M : RandomMachine) (w : Word) (yes : Prop) : Prop :=
  (yes → 2 / 3 ≤ Mass M w (· = [true])) ∧ (¬yes → Mass M w (· = [false]) = 1)

/-- Zero δ specifies expectation of the realized minimum. Positive δ specifies success probability. -/
def RandomScore (M : RandomMachine) (w : Word) (I : Inst) (f δ : ℝ) : Prop :=
  Mass M w (fun z => ∃ a, z = out I a) = 1 ∧
  ((δ = 0 ∧ (opt I : ℝ) ≤ f * ∑ a : Alloc I, Mass M w (· = out I a) * (score I a : ℝ)) ∨
   (0 < δ ∧ δ ≤ Mass M w (fun z => ∃ a, z = out I a ∧ (opt I : ℝ) ≤ f * (score I a : ℝ))))

def RandomApprox (u : SizeMode) (α : ℕ → ℝ) : Prop :=
  Factor α ∧ ∃ (M : RandomMachine) (δ : ℝ) (C d : ℕ), ∀ I, Restricted I →
    MeanTime M (encode I) ≤ (C : ℝ≥0∞) * (bits I + 1 : ℝ≥0∞)^d ∧
    RandomScore M (encode I) I (α (sizeOfSC u I)) δ

def RandomCliqueFPT : Prop :=
  ∃ (M : RandomMachine) (f : ℕ → ℕ) (d : ℕ), Computable f ∧ ∀ G : CliqueInput,
    HaltsBy M (cliqueBits G) ((f G.k : ℝ) * (G.V + 1 : ℝ)^d) ∧
    OneSidedSC M (cliqueBits G) (IsCliqueYes G)

end SantaClaus
