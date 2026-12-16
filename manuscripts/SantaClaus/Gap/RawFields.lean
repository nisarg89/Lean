import SantaClaus.Gap.Numbering

/-! Interface between the packed equality or XOR source and the scalar
arithmetic of the query network. -/
noncomputable section
namespace SantaClaus.QueryNetwork
open Complexity

structure RawFields where
  stages : ℕ
  width : ℕ
  length : ℕ
  rows : ℕ
  cap : ℕ
  count : ℕ → ℕ
  localX : ℕ → ℕ → ℕ → ℕ → ℕ → CodeField
  u : ℕ → ℕ → ℕ → ℕ → CodeField
  v : ℕ → ℕ → ℕ → ℕ → CodeField
  right : ℕ → ℕ → CodeField

namespace RawFields
variable {p : CodePair} {J s L : ℕ}

structure Fits (r : RawFields) (G : QueryNetwork p J s L)
    (e : CodeField ≃ Fin 16384) (a : CodeFieldˣ ≃ Fin 16383) : Prop where
  stages : r.stages = J
  width : r.width = s+1
  length : r.length = p.r
  rows : r.rows = p.l
  cap : G.D^(4*J) ≤ r.cap
  basisCap : 16384^p.l ≤ r.cap
  count : ∀ i : Fin J, r.count i = G.count i
  localX : ∀ (i : Fin J) (k : Fin (G.count i)) (t : Fin p.r) (j l : Fin (s+1)),
    r.localX i k t j l = G.localX i k t j l
  u : ∀ (d : G.Digits) (i : Fin J) (t : Fin p.r) (j : Fin (s+1)),
    r.u (G.digitNumbers e a d) i t j = G.u (G.tag d) i t j
  v : ∀ (d : G.Digits) (i : Fin J) (t : Fin p.r) (j : Fin (s+1)),
    r.v (G.digitNumbers e a d) i t j = G.v (G.tag d) i t j
  right : ∀ (i : Fin p.l) (t : Fin p.r), r.right i t = p.right i t

structure Computable (e : CodeField ≃ Fin 16384) (r : Word → RawFields) : Prop where
  stages : UnaryFn (fun w => (r w).stages)
  width : UnaryFn (fun w => (r w).width)
  length : UnaryFn (fun w => (r w).length)
  rows : UnaryFn (fun w => (r w).rows)
  cap : UnaryFn (fun w => (r w).cap)
  count : ∀ {z : Word → Word} {i : Word → ℕ}, z ∈ FP → UnaryFn i →
    UnaryFn (fun w => (r (z w)).count (i w))
  localX : ∀ {z : Word → Word} {i k t j l : Word → ℕ}, z ∈ FP →
    UnaryFn i → UnaryFn k → UnaryFn t → UnaryFn j → UnaryFn l →
    UnaryFn (fun w => (e ((r (z w)).localX (i w) (k w) (t w) (j w) (l w))).val)
  u : ∀ {z : Word → Word} {d i t j : Word → ℕ}, z ∈ FP →
    UnaryFn d → UnaryFn i → UnaryFn t → UnaryFn j →
    UnaryFn (fun w => (e ((r (z w)).u (d w) (i w) (t w) (j w))).val)
  v : ∀ {z : Word → Word} {d i t j : Word → ℕ}, z ∈ FP →
    UnaryFn d → UnaryFn i → UnaryFn t → UnaryFn j →
    UnaryFn (fun w => (e ((r (z w)).v (d w) (i w) (t w) (j w))).val)
  right : ∀ {z : Word → Word} {k t : Word → ℕ}, z ∈ FP → UnaryFn k → UnaryFn t →
    UnaryFn (fun w => (e ((r (z w)).right (k w) (t w))).val)

end RawFields
end SantaClaus.QueryNetwork
