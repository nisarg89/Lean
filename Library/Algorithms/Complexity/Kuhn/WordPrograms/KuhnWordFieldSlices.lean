import Algorithms.Complexity.Kuhn.WordPrograms.KuhnMeshFrame
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnCoordinateField
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnFieldArrayReadRAM
import Complexitylib.Classes.P.StringAccess

/-! Slices of the literal padded source/tag/base/permutation/end-padding cell word. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnWordFieldSlices
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open SpernerKuhnFixedWidthBitsRAM SpernerKuhnFieldArrayReadRAM
abbrev W := List Bool
def ctx (frame raw : W) (d : ℕ) := pair frame (pair raw (List.replicate d true))
def dim (z : W) := (pairSnd (pairSnd z)).length
def qbits (z : W) := KuhnMeshFrame.qBits (pairFst z)
def dbits (z : W) := (dim z).bits.length
def payload (z : W) := (pairFst (pairSnd z)).drop (1+KuhnMeshFrame.dBits (pairFst z))
def baseLength (z : W) := (dim z+1)*qbits z
def base (z : W) := (payload z).take (baseLength z)
def perm (z : W) := ((payload z).drop (baseLength z)).take (dim z*dbits z)
def slice (width : W→ℕ) (body : W→W) (u : W) := let z:=pairFst u
  ((body z).drop (width z*(pairSnd u).length)).take (width z)
theorem slices_fp : slice qbits base∈FP ∧ slice dbits perm∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have s:=Cobham.sndBlock_mem_FP
  have d : UnaryFn dim:=UnaryFn.length (mem_FP_comp s s)
  have q : UnaryFn qbits:=KuhnMeshFrame.sizes.2.1.comp f
  have b : UnaryFn dbits:=UnaryFn.length (bits_mem_FP d)
  have len : UnaryFn baseLength:=(d.add (UnaryFn.const 1)).mul q
  have pl : payload∈FP:=drop_mem_FP (mem_FP_comp s f) ((UnaryFn.const 1).add (KuhnMeshFrame.sizes.1.comp f))
  have go {width : W→ℕ} {body : W→W} (hb : body∈FP) (hw : UnaryFn width) : slice width body∈FP :=
    take_mem_FP (drop_mem_FP (mem_FP_comp f hb) ((hw.comp f).mul UnaryFn.index)) (hw.comp f)
  exact ⟨go (take_mem_FP pl len) q, go (take_mem_FP (drop_mem_FP pl len) (d.mul b)) b⟩
theorem slices_exact {n q d : ℕ} (x : W) (tag : ℕ) (bases : Fin (d+1)→ℕ) (permutation : Fin d→ℕ) (tail : W) :
    let raw:=false::(bits tag n.size++fields q.size (List.ofFn bases)++fields d.size (List.ofFn permutation)++tail)
    let z:=ctx (KuhnMeshFrame.pack x n q) raw d
    (∀ i : Fin (d+1),slice qbits base (child z i)=bits (bases i) q.size) ∧
    (∀ i : Fin d,slice dbits perm (child z i)=bits (permutation i) d.size) := by
  let head:=bits tag n.size
  let a:=fields q.size (List.ofFn bases)
  let b:=fields d.size (List.ofFn permutation)
  let raw:=false::(head++a++b++tail)
  let z:=ctx (KuhnMeshFrame.pack x n q) raw d
  have dz : dim z=d:=by simp [dim,z,ctx]
  have qz : qbits z=q.size:=by simp [qbits,z,ctx]
  have bz : dbits z=d.size:=by simp [dbits,dz,Nat.size_eq_bits_len]
  have hl : head.length=n.size:=by simp [head]
  have al : a.length=(d+1)*q.size:=by rw [fields_length];simp only [List.length_ofFn]
  have bl : b.length=d*d.size:=by simp [b]
  have pay : payload z=a++b++tail := by
    simp only [payload,z,ctx,pairSnd_pair,pairFst_pair,KuhnMeshFrame.dBits_pack]
    change (false::(head++a++b++tail)).drop (1+n.size)=_
    rw [Nat.add_comm 1]
    change (head++a++b++tail).drop n.size=_
    rw [←hl]
    simp only [List.append_assoc,List.drop_left]
  have baseEq : base z=a:=by
    simp only [base,baseLength,dz,qz,pay,←al,List.append_assoc,List.take_left]
  have permEq : perm z=b:=by
    simp only [perm,baseLength,dz,qz,bz,pay,←al,←bl,List.append_assoc,List.drop_left,List.take_left]
  have pick {j : ℕ} (f : Fin j→ℕ) (size : ℕ) (i : Fin j) :
      ((fields size (List.ofFn f)).drop (size*i.val)).take size=bits (f i) size := by
    have h:=FixedBlockWordSlices.flatMap_slice (List.ofFn f) (fun v=>bits v size) size (by simp) (Fin.cast (by simp) i)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,fields] using h
  constructor
  · intro i; change slice qbits base (child z i)=_
    simpa only [slice,child,pairFst_pair,pairSnd_pair,List.length_replicate,baseEq,qz] using pick bases q.size i
  · intro i; change slice dbits perm (child z i)=_
    simpa only [slice,child,pairFst_pair,pairSnd_pair,List.length_replicate,permEq,bz] using pick permutation d.size i
end FairDivision.FE.MixedManna.KuhnWordFieldSlices
