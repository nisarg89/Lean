import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic

/-! Structural expansion of the clipped min–max spending test. Infinite sentinels are
simplified before constructing a finite expression; the outer upper clip remains. -/

set_option autoImplicit false

namespace EF1FPO.V5Trial

variable {ι κ α : Type*}

/-- `none` is a terminal; `cost` names a primitive, not its trial value. -/
structure Leaf (ι κ : Type*) where
  target : Option ι
  cost : κ

def Leaf.eval [Add α] (c : κ → α) (x : ι → α) (l : Leaf ι κ) : α :=
  l.target.elim (c l.cost) (fun j => x j + c l.cost)

inductive Expr (ι κ : Type*) where
  | leaf (l : Leaf ι κ)
  | min (a b : Expr ι κ)
  | max (a b : Expr ι κ)

def Expr.eval [LinearOrder α] [Add α] (c : κ → α) (x : ι → α) : Expr ι κ → α
  | .leaf l => l.eval c x
  | .min a b => Min.min (a.eval c x) (b.eval c x)
  | .max a b => Max.max (a.eval c x) (b.eval c x)

/-- At a minimum keep both children; at a maximum keep a child attaining the
value at the trial point (the left child wins ties). -/
def Expr.select [LinearOrder α] [Add α] (c : κ → α) (x : ι → α) :
    Expr ι κ → List (Leaf ι κ)
  | .leaf l => [l]
  | .min a b => a.select c x ++ b.select c x
  | .max a b => if b.eval c x ≤ a.eval c x then a.select c x else b.select c x

structure System (ι κ : Type*) where
  lower : ι → κ
  upper : ι → κ
  body : ι → Expr ι κ

def System.expr (G : System ι κ) (i : ι) : Expr ι κ :=
  .min (.leaf ⟨none, G.upper i⟩) (.max (.leaf ⟨none, G.lower i⟩) (G.body i))

def System.eval [LinearOrder α] [Add α] (c : κ → α) (x : ι → α)
    (G : System ι κ) (i : ι) : α := (G.expr i).eval c x

def System.Feasible (G : System ι κ) (c : κ → ℝ) (x : ι → ℝ) : Prop :=
  x ≤ G.eval c x

def System.Greatest (G : System ι κ) (c : κ → ℝ) (y : ι → ℝ) : Prop :=
  G.Feasible c y ∧ ∀ x, G.Feasible c x → x ≤ y

abbrev Policy (ι κ : Type*) := ι → List (Leaf ι κ)

noncomputable def System.policy (G : System ι κ) (c : κ → ℝ) (z : ι → ℝ) : Policy ι κ :=
  fun i => (G.expr i).select c z

def Policy.Arrow (P : Policy ι κ) : Option ι → Option ι → Type _
  | none, _ => PEmpty
  | some i, j => {l : Leaf ι κ // l ∈ P i ∧ l.target = j}

abbrev Policy.quiver (P : Policy ι κ) : Quiver (Option ι) := ⟨P.Arrow⟩

abbrev Policy.Path (P : Policy ι κ) (a b : Option ι) := @Quiver.Path _ P.quiver a b

def Policy.name (P : Policy ι κ) : ∀ {a b}, P.Arrow a b → κ
  | none, _, e => PEmpty.elim e
  | some _, _, e => e.val.cost

def Policy.weight (P : Policy ι κ) (c : κ → α) {a b} (e : P.Arrow a b) : α :=
  c (P.name e)

def Policy.pathCosts (P : Policy ι κ) : ∀ {a b}, P.Path a b → List κ := by
  letI := P.quiver
  intro a b p
  induction p with
  | nil => exact []
  | cons q e ih => exact ih ++ [P.name e]

def Policy.IsShortest (P : Policy ι κ) [Fintype ι] (c : κ → ℝ) (i : ι) (t : ℝ) : Prop :=
  letI := P.quiver
  (∃ p : P.Path (some i) none, p.vertices.Nodup ∧ p.length ≤ Fintype.card ι ∧
    p.addWeight (P.weight c) = t) ∧
  ∀ p : P.Path (some i) none, t ≤ p.addWeight (P.weight c)

end EF1FPO.V5Trial
