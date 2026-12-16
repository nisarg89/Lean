import SantaClaus.Hardness.SparseBudget
import Algorithms.SC.Sources
import Algorithms.SC.Frame

/-! A complete packet lists the sparse instances, with a leading bit marking success. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity

def Traversal : Prop :=
  ∃ K : ℕ, ∀ q : ℕ, ∃ B : Word → ℕ → Word,
    (∀ {x : Word → Word} {j : Word → ℕ}, x ∈ FP → UnaryFn j →
      (fun z => B (x z) (j z)) ∈ FP) ∧
    ∀ (v : ℕ) (cs : List (List (Fin v × Bool))), (∀ c ∈ cs, c.length ≤ 3) →
      ∀ j : ℕ, let s := budget q v; let src := SATInput.cnf v cs;
        (B (satBits src) j ≠ [] → ∃ leaves : List SATInput,
          B (satBits src) j = true :: pack (leaves.map satBits) ∧
          (satYes src ↔ ∃ u ∈ leaves, satYes u) ∧
          ∀ u ∈ leaves, satSize u ≤ v + 8*K^2*s^4*v + 1) ∧
        (v ≤ j → ((24*K*s^2*v+1 : ℕ) : ℝ)^2 * (2:ℝ)^((v:ℝ)/s) ≤ (j:ℝ) →
          B (satBits src) j ≠ [])

end SantaClaus.Sparse
