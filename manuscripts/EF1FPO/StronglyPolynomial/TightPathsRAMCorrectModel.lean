import EF1FPO.StronglyPolynomial.TightPathsRAMModel
import EF1FPO.StronglyPolynomial.TightPathsModel

/-! Representation and layout for the native tight-path code. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM

open OAI.Optimization.LinearProgramming RAM

namespace Correct

def Scratch (R : Ports) (j : ℕ) : Prop := R.scratch ≤ j ∧ j ≤ R.scratch+26

def ForestCell (R : Ports) (m : Mem) (n j : ℕ) : Prop :=
  row R m 0 ≤ j ∧ j < row R m (n+1)

def DiscoverWrite (R : Ports) (m : Mem) (n j : ℕ) : Prop :=
  Scratch R j ∨ ForestCell R m n j

structure DiscoverFrame (R : Ports) (m t : Mem) (n : ℕ) : Prop where
  idx : ∀ j, ¬ DiscoverWrite R m n j → t.index j = m.index j
  val : ∀ j, ¬ ScalarWrite R j → t.data j = m.data j

structure DiscoverLayout (R : Ports) (m : Mem) (n E : ℕ) : Prop where
  dim : m.index 76 = n
  rowsHigh : R.scratch+26 < m.index R.forest
  sizeFree : ¬ DiscoverWrite R m n 76
  forestFree : ¬ DiscoverWrite R m n R.forest
  edgesFree : ¬ DiscoverWrite R m n R.edges
  countFree : ¬ DiscoverWrite R m n R.edgeCount
  valueFree : ¬ DiscoverWrite R m n 74
  leftFree : ¬ DiscoverWrite R m n R.left
  rightFree : ¬ DiscoverWrite R m n R.right
  wireFree : ∀ j < 6*E, ¬ DiscoverWrite R m n (m.index R.edges+j)

abbrev PointerForest (n D : ℕ) := Fin n → Option (ℕ × V5Trial.Leaf (Fin n) (Fin D))

def pureRoster {n D : ℕ} (xs : List (WireEdge n D)) : V5TightPaths.Roster n (Fin D) :=
  fun i => (xs.filter (fun e => e.source = i)).map (fun e => ⟨e.target,e.name⟩)

def rank {n D : ℕ} (f : PointerForest n D) (a : Option (Fin n)) : ℕ :=
  a.elim 1 (fun i => ((f i).map Prod.fst).getD 0)

def chooseEdge {n D : ℕ} (c : Fin D → ℤ) (y : Fin n → ℤ) (epoch : ℕ)
    (f : PointerForest n D) (e : WireEdge n D) : PointerForest n D :=
  if rank f (some e.source) = 0 ∧ 0 < rank f e.target ∧ rank f e.target < epoch ∧
      y e.source = e.target.elim 0 y + c e.name then
    Function.update f e.source (some (epoch, ⟨e.target,e.name⟩))
  else f

def forestAfter {n D : ℕ} (xs : List (WireEdge n D)) (c : Fin D → ℤ) (y : Fin n → ℤ) :
    ℕ → PointerForest n D
  | 0 => fun _ => none
  | k+1 => xs.foldl (chooseEdge c y (k+2)) (forestAfter xs c y k)

structure SetupOut (R : Ports) (m t : Mem) (n : ℕ) : Prop where
  frame : DiscoverFrame R m t n
  zero : t.index R.scratch = 0
  one : t.index (R.scratch+1) = 1
  terminal : t.index (R.scratch+2) = row R m 0
  epoch : t.index (R.scratch+5) = 2
  scalar : t.data R.scalar = 0
  root : t.index (row R m 0) = 1
  empty : ∀ i : Fin n, t.index (row R m (i.val+1)) = 0

structure ForestOut {n D : ℕ} (R : Ports) (m t : Mem) (enc : Fin D → ℕ)
    (f : PointerForest n D) : Prop where
  frame : DiscoverFrame R m t n
  zero : t.index R.scratch = 0
  one : t.index (R.scratch+1) = 1
  terminal : t.index (R.scratch+2) = row R m 0
  scalar : t.data R.scalar = 0
  ranks : ∀ a, t.index (vertex R m a) = rank f a
  parent : ∀ (i : Fin n) k l, f i = some (k,l) →
    t.index (vertex R m (some i)+1) = vertex R m l.target ∧
    t.index (vertex R m (some i)+2) = enc l.cost

/-- Writable output tape cells, excluding the reserved heads and directories. -/
def EmitCell (R : Ports) (m : Mem) (n j : ℕ) : Prop :=
  ∃ (b : Bool) (i : Fin n), j = header R m b i.val+1 ∨
    head R m b i.val < j ∧ j ≤ head R m b i.val+n

structure EmitLayout (R : Ports) (m : Mem) (n : ℕ) : Prop where
  sizeFree : ¬ EmitCell R m n 76
  leftFree : ¬ EmitCell R m n R.left
  rightFree : ¬ EmitCell R m n R.right
  directoryFree : ∀ b (i : Fin n),
    ¬ DiscoverWrite R m n (directory R m b+i.val) ∧ ¬ EmitCell R m n (directory R m b+i.val)
  headPtrFree : ∀ b (i : Fin n),
    ¬ DiscoverWrite R m n (header R m b i.val) ∧ ¬ EmitCell R m n (header R m b i.val)
  lengthFree : ∀ b (i : Fin n), ¬ DiscoverWrite R m n (header R m b i.val+1)
  nameFree : ∀ b (i : Fin n) (j : Fin n), ¬ DiscoverWrite R m n (head R m b i.val+1+j.val)
  lengthsApart : Function.Injective (fun x : Bool × Fin n => header R m x.1 x.2.val+1)
  namesApart : Function.Injective (fun x : (Bool × Fin n) × Fin n =>
    head R m x.1.1 x.1.2.val+1+x.2.val)
  crossApart : ∀ b d (i k j : Fin n), header R m b i.val+1 ≠ head R m d k.val+1+j.val

end Correct
end EF1FPO.V5TightPathsRAM
