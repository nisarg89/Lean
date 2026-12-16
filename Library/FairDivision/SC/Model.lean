import Algorithms.SC.Bit
import FairDivision.Finite.ExactFairness.PositiveGoodsModel

/-! Partial allocations, exact welfare and approximation on the restricted input class. -/
noncomputable section
namespace SantaClaus

abbrev Inst := EF1FPO.Instance
abbrev Alloc (I : Inst) := Fin I.m → Option (Fin I.n)

def util (I : Inst) (a : Alloc I) (i : Fin I.n) : ℚ :=
  ∑ g, if a g = some i then I.v i g else 0

def score (I : Inst) (a : Alloc I) : ℚ :=
  Finset.univ.inf' ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ (util I a)

def opt (I : Inst) : ℚ :=
  Finset.univ.sup' ⟨fun _ => none, Finset.mem_univ _⟩ (score I)

def encode (I : Inst) : Word :=
  pack [natBits I.n, natBits I.m, tab fun i : Fin I.n => tab fun g : Fin I.m => ratBits (I.v i g)]

def out (I : Inst) (a : Alloc I) : Word :=
  tab fun g : Fin I.m => natBits ((a g).elim 0 fun i => i.val + 1)

def bits (I : Inst) : ℕ := (encode I).length
def request (I : Inst) (b : ℕ) : Word := pack [encode I, natBits b]

def Restricted (I : Inst) : Prop :=
  I.m ≤ 2 * I.n ∧ ∃ D e : ℕ, D = 2 ^ e ∧ D ≤ I.n ∧
    ∀ i g, I.v i g = 0 ∨ I.v i g = 1 / (D : ℚ) ∨ I.v i g = 1

inductive SizeMode where
  | agents
  | goods
  | length
  deriving DecidableEq

def sizeOfSC (u : SizeMode) (I : Inst) : ℕ :=
  match u with
  | .agents => I.n
  | .goods => max 1 I.m
  | .length => bits I

def Factor (α : ℕ → ℝ) : Prop := ∀ n : ℕ, 0 < n → 1 ≤ α n

def Approx (u : SizeMode) (α : ℕ → ℝ) : Prop :=
  Factor α ∧ Poly (fun I : {I : Inst // Restricted I} => encode I.val)
    (fun I w => ∃ a : Alloc I.val, out I.val a = w ∧
      (opt I.val : ℝ) ≤ α (sizeOfSC u I.val) * (score I.val a : ℝ))

def Effective (α : ℕ → ℝ) : Prop :=
  Factor α ∧ ∃ τ : ℕ → ℕ, Computable τ ∧ ∀ b : ℕ, 0 < b →
    0 < τ b ∧ ∀ n : ℕ, τ b ≤ n → α n ≤ (n : ℝ) ^ (1 / (b : ℝ))

def Polylog (α : ℕ → ℝ) : Prop :=
  Factor α ∧ ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ n : ℕ, 2 ≤ n → α n ≤ C * lg n ^ d

end SantaClaus
