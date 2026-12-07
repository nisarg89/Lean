import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordWidth
import ArithmeticPrograms.Rational.RationalWordOpsFP
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP
import Complexitylib.Classes.P.StringAccess

/-! Word parameters for the shared variable-dimensional Sperner graph, retaining the original source. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnMeshFrame
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization RationalWordOpsFP UniformLaxProgramFP
open Lax759944.BinaryWordEncoding
abbrev W := List Bool
def pack (x : W) (d q : ℕ) := pair x (pair (List.replicate d true) (block [q]))
def dim (z : W) := (pairFst (pairSnd z)).length
def mesh (z : W) := pairSnd (pairSnd z)
def dBits (z : W) := (dim z).bits.length
def qBits (z : W) := (mesh z).length/2-1
def width (z : W) := 1+dBits z+((dim z+1)*qBits z+dim z*dBits z)
theorem dim_unary : UnaryFn dim := by
  exact UnaryFn.length (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP)
theorem mesh_fp : mesh∈FP := by
  exact mem_FP_comp Cobham.sndBlock_mem_FP Cobham.sndBlock_mem_FP
theorem sizes : UnaryFn dBits ∧ UnaryFn qBits ∧ UnaryFn width := by
  have d : UnaryFn dBits:=UnaryFn.length (bits_mem_FP dim_unary)
  have q : UnaryFn qBits:=((UnaryFn.length mesh_fp).div (UnaryFn.const 2)).sub (UnaryFn.const 1)
  exact ⟨d,q,((UnaryFn.const 1).add d).add (((dim_unary.add (UnaryFn.const 1)).mul q).add (dim_unary.mul d))⟩
@[simp] theorem dim_pack (x : W) (d q : ℕ) : dim (pack x d q)=d := by
  simp [dim,pack]
@[simp] theorem mesh_pack (x : W) (d q : ℕ) : mesh (pack x d q)=block [q] := by
  simp [mesh,pack]
@[simp] theorem dBits_pack (x : W) (d q : ℕ) : dBits (pack x d q)=d.size := by
  simp [dBits,Nat.size_eq_bits_len]
@[simp] theorem qBits_pack (x : W) (d q : ℕ) : qBits (pack x d q)=q.size := by
  simp [qBits,block,BooleanWordCodecsTM2.encodeSymbols_length,encode,encodeNat,Nat.size_eq_bits_len]
@[simp] theorem width_pack (x : W) (d q : ℕ) : width (pack x d q)=kuhnNestedWordBits d q := by
  simp [width,kuhnNestedWordBits]
theorem pack_fp {x q : W→W} {d : W→ℕ} (hx : x∈FP) (hd : UnaryFn d) (hq : q∈FP) :
    (fun z=>pair (x z) (pair (List.replicate (d z) true) (q z)))∈FP := by
  exact mem_FP_pair hx (mem_FP_pair hd.mem_FP hq)
end FairDivision.FE.MixedManna.KuhnMeshFrame
