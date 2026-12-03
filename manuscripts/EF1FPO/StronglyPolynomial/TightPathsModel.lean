import EF1FPO.StronglyPolynomial.TrialModel

/-! Primitive-roster reverse reachability, independent of expression evaluation. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPaths

open V5Trial

variable {n : ℕ} {κ α : Type*}

/-- A row gives the outgoing primitive leaves for its source coordinate.
`Leaf.target = none` points to the terminal. -/
abbrev Roster (n : ℕ) (κ : Type*) := Fin n → List (Leaf (Fin n) κ)
abbrev Edge (n : ℕ) (κ : Type*) := Fin n × Leaf (Fin n) κ
abbrev Table (n : ℕ) (κ : Type*) := Vector (Option (List (Edge n κ))) n

/-- Coverage is checked per output, without requiring any bundle enumeration
by the extractor. A roster may contain extra primitive leaves. -/
def Covered (ls : List (Leaf (Fin n) κ)) : Expr (Fin n) κ → Prop
  | .leaf l => l ∈ ls
  | .min a b | .max a b => Covered ls a ∧ Covered ls b

def Covers (R : Roster n κ) (G : System (Fin n) κ) : Prop :=
  ∀ i, Covered (R i) (G.expr i)

inductive Walk [Add α] (R : Roster n κ) (c : κ → α) (y : Fin n → α) :
    Option (Fin n) → List (Edge n κ) → Option (Fin n) → Prop
  | nil (i) : Walk R c y i [] i
  | cons {i l es b} : l ∈ R i → l.eval c y = y i →
      Walk R c y l.target es b → Walk R c y (some i) ((i, l) :: es) b

def tailAt (t : Table n κ) : Option (Fin n) → Option (List (Edge n κ))
  | none => some []
  | some j => t.get j

def candidate [Add α] [DecidableEq α] (c : κ → α) (y : Fin n → α)
    (t : Table n κ) (i : Fin n) (l : Leaf (Fin n) κ) : Option (List (Edge n κ)) :=
  if l.eval c y = y i then (tailAt t l.target).map ((i, l) :: ·) else none

/-- Return the first success and count inspected roster entries. -/
def scan {β γ : Type*} (f : β → Option γ) : List β → Option γ × ℕ
  | [] => (none, 0)
  | a :: as => match f a with
    | some v => (some v, 1)
    | none => let r := scan f as; (r.1, r.2 + 1)

def advance [Add α] [DecidableEq α] (R : Roster n κ) (c : κ → α) (y : Fin n → α)
    (t : Table n κ) (i : Fin n) : Option (List (Edge n κ)) × ℕ :=
  match t.get i with
  | some es => (some es, 0)
  | none => scan (candidate c y t i) (R i)

/-- Each round reads the preceding materialized table, not the table under
construction. An already reached coordinate keeps its first witness. -/
def rounds [Add α] [DecidableEq α] (R : Roster n κ) (c : κ → α) (y : Fin n → α) :
    ℕ → Table n κ × ℕ
  | 0 => (Vector.replicate n none, 0)
  | k + 1 =>
      let prev := rounds R c y k
      let updates := Vector.ofFn (advance R c y prev.1)
      (updates.map Prod.fst, prev.2 + (updates.toList.map Prod.snd).sum)

def extract [Add α] [DecidableEq α] (R : Roster n κ) (c : κ → α) (y : Fin n → α)
    (i : Fin n) : Option (List (Edge n κ)) := (rounds R c y n).1.get i

def names [Add α] [DecidableEq α] (R : Roster n κ) (c : κ → α) (y : Fin n → α) :
    Fin n → List κ :=
  let t := (rounds R c y n).1
  fun i => ((t.get i).getD []).map (fun e => e.2.cost)

end EF1FPO.V5TightPaths
