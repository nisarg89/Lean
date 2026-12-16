import Algorithms.SC.Bit

/-! Unweighted directed Steiner instances with explicit vertex and terminal counts. -/
noncomputable section
namespace SantaClaus

structure DSTInput where
  M : ℕ
  root : Fin M
  terminals : Finset (Fin M)
  arcs : Finset (Fin M × Fin M)
  dag : ∀ v, ¬ Relation.TransGen (fun i j => (i,j) ∈ arcs) v v
  positive : terminals.Nonempty
  reachable : ∀ t ∈ terminals, Relation.ReflTransGen (fun i j => (i,j) ∈ arcs) root t

abbrev ArcSet (x : DSTInput) := Finset (Fin x.M × Fin x.M)

def spans (x : DSTInput) (a : ArcSet x) : Prop :=
  a ⊆ x.arcs ∧ ∀ t ∈ x.terminals, Relation.ReflTransGen (fun i j => (i,j) ∈ a) x.root t

inductive DSTSize where
  | vertices
  | terminals

def dstSize (u : DSTSize) (x : DSTInput) : ℕ :=
  match u with
  | .vertices => x.M
  | .terminals => x.terminals.card

def arcBits (x : DSTInput) (a : ArcSet x) : Word :=
  tab fun i : Fin x.M => tab fun j : Fin x.M => [decide ((i,j) ∈ a)]

def dstBits (x : DSTInput) : Word :=
  pack [natBits x.M, natBits x.root.val, tab (fun i : Fin x.M => [decide (i ∈ x.terminals)]),
    arcBits x x.arcs]

def DSTApprox (u : DSTSize) (α : ℕ → ℝ) : Prop :=
  Poly dstBits fun x w => ∃ a : ArcSet x, w = arcBits x a ∧ spans x a ∧
    ∀ b : ArcSet x, spans x b → (a.card : ℝ) ≤ α (dstSize u x) * b.card

end SantaClaus
