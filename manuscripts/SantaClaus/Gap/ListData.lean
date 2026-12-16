import SantaClaus.Gap.Charges
import Algorithms.SC.Frame

/-! Unbounded natural indices for the fields of the finite input lists. -/
noncomputable section
namespace SantaClaus
open Complexity

structure ListData where
  K : ℕ
  H : ℕ
  d : ℕ
  width : ℕ → ℕ
  count : ℕ → ℕ
  bit : ℕ → ℕ → ℕ → Bool
  otherList : ℕ → ℕ → ℕ
  otherPort : ℕ → ℕ → ℕ

namespace ListData

structure Fits (r : ListData) (x : GapSource) : Prop where
  lists : r.K = x.K
  budget : r.H = x.H
  mode : r.d = x.d
  width : ∀ i : Fin x.K, r.width i = x.width i
  count : ∀ i : Fin x.K, r.count i = x.count i
  bit : ∀ (i : Fin x.K) (j : Fin (x.count i)) (a : Fin (x.width i)),
    r.bit i j a = x.entry i j a
  otherList : ∀ (i : Fin x.K) (a : Fin (x.width i)),
    r.otherList i a = (x.mate ⟨i,a⟩).1.val
  otherPort : ∀ (i : Fin x.K) (a : Fin (x.width i)),
    r.otherPort i a = (x.mate ⟨i,a⟩).2.val

structure Computable (r : Word → ListData) : Prop where
  lists : UnaryFn (fun w => (r w).K)
  budget : UnaryFn (fun w => (r w).H)
  mode : UnaryFn (fun w => (r w).d)
  width : ∀ {z : Word → Word} {i : Word → ℕ}, z ∈ FP → UnaryFn i →
    UnaryFn (fun w => (r (z w)).width (i w))
  count : ∀ {z : Word → Word} {i : Word → ℕ}, z ∈ FP → UnaryFn i →
    UnaryFn (fun w => (r (z w)).count (i w))
  bit : ∀ {z : Word → Word} {i j a : Word → ℕ}, z ∈ FP → UnaryFn i → UnaryFn j → UnaryFn a →
    FPPred (fun w => (r (z w)).bit (i w) (j w) (a w) = true)
  otherList : ∀ {z : Word → Word} {i a : Word → ℕ}, z ∈ FP → UnaryFn i → UnaryFn a →
    UnaryFn (fun w => (r (z w)).otherList (i w) (a w))
  otherPort : ∀ {z : Word → Word} {i a : Word → ℕ}, z ∈ FP → UnaryFn i → UnaryFn a →
    UnaryFn (fun w => (r (z w)).otherPort (i w) (a w))

end ListData
end SantaClaus
