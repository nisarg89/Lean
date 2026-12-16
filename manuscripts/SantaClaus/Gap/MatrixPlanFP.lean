import SantaClaus.Gap.MatrixPlan
import Algorithms.SC.CodeReader

/-! Uniform access to a natural-indexed matrix plan. -/
noncomputable section
namespace SantaClaus.MatrixPlan
open Complexity FFE

def AxisFP (u : Word → ℕ → ℕ → ℕ) : Prop :=
  ∀ {z : Word → Word} {i j : Word → ℕ}, z ∈ FP → UnaryFn i → UnaryFn j →
    UnaryFn (fun w => u (z w) (i w) (j w))

structure Computable (e : Alphabet) (A : Word → MatrixPlan) : Prop where
  stages : UnaryFn (fun w => (A w).J)
  localSize : UnaryFn (fun w => (A w).d)
  count : ∀ {z : Word → Word} {i : Word → ℕ}, z ∈ FP → UnaryFn i →
    UnaryFn (fun w => (A (z w)).count (i w))
  row : AxisFP (fun w => (A w).row)
  col : AxisFP (fun w => (A w).col)
  cell : ∀ {z : Word → Word} {i a x y t : Word → ℕ}, z ∈ FP →
    UnaryFn i → UnaryFn a → UnaryFn x → UnaryFn y → UnaryFn t →
    ScalarFP e (fun w => (A (z w)).cell (i w) (a w) (x w) (y w) (t w))

theorem Computable.branch {e : Alphabet} {A B : Word → MatrixPlan}
    {H : Word → Prop} [DecidablePred H] (h : FPPred H)
    (ha : Computable e A) (hb : Computable e B) :
    Computable e (fun w => if H w then A w else B w) := by
  constructor
  · apply (UnaryFn.ite h ha.stages hb.stages).of_eq
    intro w
    split <;> rfl
  · apply (UnaryFn.ite h ha.localSize hb.localSize).of_eq
    intro w
    split <;> rfl
  · intro z i hz hi
    apply (UnaryFn.ite (h.comp hz) (ha.count hz hi) (hb.count hz hi)).of_eq
    intro w
    split <;> rfl
  · intro z i j hz hi hj
    apply (UnaryFn.ite (h.comp hz) (ha.row hz hi hj) (hb.row hz hi hj)).of_eq
    intro w
    dsimp only
    split <;> rfl
  · intro z i j hz hi hj
    apply (UnaryFn.ite (h.comp hz) (ha.col hz hi hj) (hb.col hz hi hj)).of_eq
    intro w
    dsimp only
    split <;> rfl
  · intro z i a x y t hz hi ha' hx hy ht
    have hc := ScalarFP.ite (h.comp hz) (ha.cell hz hi ha' hx hy ht) (hb.cell hz hi ha' hx hy ht)
    unfold ScalarFP at hc ⊢
    apply hc.of_eq
    intro w
    dsimp only
    split <;> rfl

end SantaClaus.MatrixPlan
