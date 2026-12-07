import Algorithms.Complexity.Kuhn.WordPrograms.KuhnBoundedField
import Algorithms.Complexity.Kuhn.Combinatorics.KuhnCellColumns

/-! Read the actual nested dimension from the finite graph word, and install it in the coordinate reader. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnVertexPacket
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN SpernerKuhnFixedWidthBitsRAM
abbrev W := List Bool
def bound (z : W) := KuhnMeshFrame.dim (pairFst z)
def tag (z : W) := ((pairSnd z).drop 1).take (KuhnMeshFrame.dBits (pairFst z))
def level (z : W) := KuhnBoundedField.read bound tag z+1
def install (z : W) := KuhnWordFieldSlices.ctx (pairFst z) (pairSnd z) (level z)
theorem install_fp : install∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have s:=Cobham.sndBlock_mem_FP
  have bt : UnaryFn bound:=KuhnMeshFrame.dim_unary.comp f
  have tg : tag∈FP:=take_mem_FP (drop_mem_FP s (UnaryFn.const 1)) (KuhnMeshFrame.sizes.1.comp f)
  have lv : UnaryFn level:=(KuhnBoundedField.read_unary bt tg).add (UnaryFn.const 1)
  exact mem_FP_pair f (mem_FP_pair s lv.mem_FP)
theorem installed {n q : ℕ} (x : W) (j : Fin n) (c : Cell (j.val+1) q) :
    install (pair (KuhnMeshFrame.pack x n q) (kuhnRecursiveStateToList (some ⟨j,c⟩)))=KuhnCellColumns.state x j c := by
  let z:=pair (KuhnMeshFrame.pack x n q) (kuhnRecursiveStateToList (some ⟨j,c⟩))
  have bt : bound z=n :=by simp [bound,z]
  have tg : tag z=bits j.val n.size := by
    simp only [tag,z,pairSnd_pair,pairFst_pair,KuhnMeshFrame.dBits_pack,KuhnBareCell.word,List.drop_succ_cons,List.drop_zero]
    simp only [List.append_assoc]
    conv_lhs => arg 1; rw [←show (bits j.val n.size).length=n.size by simp]
    exact List.take_left
  have cap : j.val≤bound z:=by rw [bt];exact j.isLt.le
  have lv : level z=j.val+1:=congrArg (·+1) (KuhnBoundedField.exact_padded z _ _ (j.isLt.trans_le (Nat.lt_size_self _).le) cap tg)
  change KuhnWordFieldSlices.ctx (pairFst z) (pairSnd z) (level z)=_
  rw [lv];simp [z,KuhnCellColumns.state]
end FairDivision.FE.MixedManna.KuhnVertexPacket
