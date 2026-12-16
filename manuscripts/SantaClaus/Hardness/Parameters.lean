import Algorithms.SC.Sources
import FairDivision.SC.Model

/-! Interpreting definitions for the uniform accuracy and promise results. -/
noncomputable section
namespace SantaClaus
open Filter

abbrev PromiseInput := Inst × ℕ+
def promiseBits (p : PromiseInput) := request p.1 p.2.val
def promiseParam (p : PromiseInput) := p.2.val
def promiseNo (p : PromiseInput) : Prop :=
  (opt p.1 : ℝ) < (p.1.n : ℝ) ^ (-(1 / (p.2.val : ℝ)))

/-- The algorithm takes the reciprocal accuracy as input. Only c must be computable. -/
def AccuracyScheme (u v : SizeMode) (c g : ℕ → ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ (M : Machine) (d : ℕ), ∀ b : ℕ, 0 < b → 0 < c b ∧ 0 < g b ∧ 0 ≤ p b ∧
    ∀ I : Inst, Restricted I → ∃ a : Alloc I,
      Runs M (request I b) (out I a)
        ((g b : ℝ) * (sizeOfSC v I : ℝ) ^ p b * ((bits I : ℝ) + 1) ^ d) ∧
      (opt I : ℝ) ≤ c b * (sizeOfSC u I : ℝ) ^ (1 / (b : ℝ)) * (score I a : ℝ)

def GridFast : Prop :=
  ∃ (M : Machine) (f : ℕ → ℝ),
    Tendsto (fun k : ℕ => f k / (k * lg k)) atTop (nhds 0) ∧
    ∀ k e, Decision M (Source.grid k e).bits (Source.grid k e).yes ((2 : ℝ) ^ f k)

end SantaClaus
