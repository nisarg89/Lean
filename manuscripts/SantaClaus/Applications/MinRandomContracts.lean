import Algorithms.SC.Sources
import SantaClaus.Applications.RandomContracts
import Algorithms.SC.Scheduling
import Algorithms.SC.Steiner

/-! Clock and approximation conventions for the minimization consequences. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

def RandomSATTime (f : ℕ → ℝ) : Prop :=
  ∃ (M : RandomMachine) (C d : ℕ), ∀ s : SATInput,
    HaltsBy M (satBits s) (C * f (satSize s)^d) ∧ OneSidedSC M (satBits s) (satYes s)

/-- Every run returns a feasible solution almost surely. A single global δ selects
expected cost or a positive constant success probability against every benchmark. -/
def RandomMin {X : Type} (Y : X → Type) [∀ x, Fintype (Y x)]
    (enc : X → Word) (emit : ∀ x, Y x → Word) (domain : X → Prop)
    (valid : ∀ x, Y x → Prop) (cost : ∀ x, Y x → ℝ) (factor : X → ℝ) : Prop :=
  ∃ (M : RandomMachine) (δ : ℝ) (C d : ℕ), ∀ x, domain x →
    MeanTime M (enc x) ≤ (C : ℝ≥0∞) * ((enc x).length + 1 : ℝ≥0∞)^d ∧
    Mass M (enc x) (fun w => ∃ a, valid x a ∧ w = emit x a) = 1 ∧
    ∀ b, valid x b →
      (δ = 0 ∧ (∑ a : Y x, Mass M (enc x) (· = emit x a) * cost x a) ≤ factor x * cost x b) ∨
      (0 < δ ∧ δ ≤ Mass M (enc x) (fun w => ∃ a, valid x a ∧ w = emit x a ∧
        cost x a ≤ factor x * cost x b))

def RandomDST (u : DSTSize) (α : ℕ → ℝ) : Prop :=
  RandomMin ArcSet dstBits arcBits (fun _ => True) spans
    (fun _ a => (a.card : ℝ)) (fun x => α (dstSize u x))

end SantaClaus
