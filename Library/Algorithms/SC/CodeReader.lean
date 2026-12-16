import Algorithms.SC.CodeLinear
import Algorithms.SC.SeriesFP

/-! Random access to both generator matrices, with capped binary headers. -/
noncomputable section
namespace SantaClaus
open Complexity FFE

structure CodeData where
  r : ℕ
  k : ℕ
  l : ℕ
  left : ℕ → ℕ → CodeField
  right : ℕ → ℕ → CodeField

namespace CodeData

structure Fits (a : CodeData) (p : CodePair) : Prop where
  length : a.r = p.r
  leftRows : a.k = p.k
  rightRows : a.l = p.l
  left : ∀ (i : Fin p.k) (j : Fin p.r), a.left i j = p.left i j
  right : ∀ (i : Fin p.l) (j : Fin p.r), a.right i j = p.right i j

structure Computable (e : Alphabet) (a : Word → CodeData) : Prop where
  length : UnaryFn (fun w => (a w).r)
  leftRows : UnaryFn (fun w => (a w).k)
  rightRows : UnaryFn (fun w => (a w).l)
  left : TableFP e (fun w => (a w).left)
  right : TableFP e (fun w => (a w).right)

def read (e : Alphabet) (b : ℕ) (w : Word) : CodeData where
  r := cappedNat (fieldAt w 0) b
  k := cappedNat (fieldAt w 1) b
  l := cappedNat (fieldAt w 2) b
  left := cell e (fieldAt w 3)
  right := cell e (fieldAt w 4)

def encode (a : CodeData) (f : ℕ → CodeField) (t : ℕ) :=
  ∑ i ∈ Finset.range a.k, f i * a.left i t

theorem read_fits (e : Alphabet) {p : CodePair} (hp : p.Good) {b : ℕ} (hb : p.r ≤ b) :
    Fits (read e b (codeBits e p)) p := by
  obtain ⟨hk,hl⟩ := p.rankBounds hp
  constructor
  · simp only [read, codeBits]
    rw [fieldAt_pack _ 0 (by simp)]
    exact cappedNat_bits hb
  · simp only [read, codeBits]
    rw [fieldAt_pack _ 1 (by simp)]
    exact cappedNat_bits (hk.trans hb)
  · simp only [read, codeBits]
    rw [fieldAt_pack _ 2 (by simp)]
    exact cappedNat_bits (hl.trans hb)
  · intro i t
    simp only [read, codeBits, cell]
    rw [fieldAt_pack _ 3 (by simp)]
    change decode e (fieldAt (fieldAt (tab fun j => tab fun k => symbol e (p.left j k)) i.val)
      t.val) = _
    rw [fieldAt_tab,fieldAt_tab,decode_symbol]
  · intro i t
    simp only [read, codeBits, cell]
    rw [fieldAt_pack _ 4 (by simp)]
    change decode e (fieldAt (fieldAt (tab fun j => tab fun k => symbol e (p.right j k)) i.val)
      t.val) = _
    rw [fieldAt_tab,fieldAt_tab,decode_symbol]

theorem read_fp (e : Alphabet) {b : Word → ℕ} {w : Word → Word}
    (hb : UnaryFn b) (hw : w ∈ FP) :
    Computable e (fun z => read e (b z) (w z)) := by
  refine ⟨cappedNat_fp (fieldAt_fp hw (UnaryFn.const 0)) hb,
    cappedNat_fp (fieldAt_fp hw (UnaryFn.const 1)) hb,
    cappedNat_fp (fieldAt_fp hw (UnaryFn.const 2)) hb,?_,?_⟩
  · intro z i j hz hi hj
    exact cell_fp e (fieldAt_fp (mem_FP_comp hz hw) (UnaryFn.const 3)) hi hj
  · intro z i j hz hi hj
    exact cell_fp e (fieldAt_fp (mem_FP_comp hz hw) (UnaryFn.const 4)) hi hj

theorem Fits.encode_eq {a : CodeData} {p : CodePair} (ha : a.Fits p)
    (t : Fin p.r) (f : ℕ → CodeField) (g : Symbols p.k) (hg : ∀ i : Fin p.k, f i = g i) :
    a.encode f t = p.encodeLinear g t := by
  rw [encode,ha.leftRows,← Fin.sum_univ_eq_sum_range,CodePair.encodeLinear_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [hg i,ha.left i t])

theorem Computable.encode_fp {a : Word → CodeData} {e : Alphabet} (ha : Computable e a)
    {z : Word → Word} {t : Word → ℕ} {f : Word → ℕ → CodeField}
    (hz : z ∈ FP) (ht : UnaryFn t)
    (hf : ScalarFP e (fun w => f (pairFst w) (pairSnd w).length)) :
    ScalarFP e (fun w => (a (z w)).encode (f w) (t w)) := by
  apply ScalarFP.sum (f := fun w i => f w i * (a (z w)).left i (t w)) (ha.leftRows.comp hz)
  exact ScalarFP.binary (· * ·) hf
    (ha.left (mem_FP_comp Cobham.fstBlock_mem_FP hz) UnaryFn.index ht.lift)

end CodeData
end SantaClaus
