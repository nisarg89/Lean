import Algorithms.Complexity.Kuhn.WordPrograms.KuhnWordFieldSlices
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnCoordinateShift
import Algorithms.Complexity.Kuhn.Combinatorics.KuhnPrefixDirection

/-! The actual binary coordinate of a nested Kuhn vertex, with erased higher directions set to zero. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCellCoordinateMachine
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open KuhnWordFieldSlices
abbrev W := List Bool
def root (z : W) := pairFst (pairFst z)
def rank (z : W) := (pairSnd (pairFst z)).length
def index (z : W) := (pairSnd z).length
def permutation (u : W) := KuhnCoordinateField.minimal (slice dbits perm u)
def baseWord (z : W) := KuhnCoordinateField.field (slice qbits base (pair (root z) (pairSnd z)))
def plus (z : W) := KuhnPrefixDirection.hit permutation root rank index z
def minus (z : W) := 0 < index z ∧ KuhnPrefixDirection.hit permutation root rank (fun z=>index z-1) z
noncomputable def flag (P : W→Prop) (z : W) : W := by classical exact if P z then rat 1 else rat 0
noncomputable def entry (z : W) :=
  if index z < dim (root z)+1 then KuhnCoordinateShift.word baseWord (flag plus) (flag minus) z else block [0]
theorem entry_fp : entry∈FP := by
  classical
  have f:=Cobham.fstBlock_mem_FP
  have s:=Cobham.sndBlock_mem_FP
  have rt : root∈FP:=mem_FP_comp f f
  have rk : UnaryFn rank:=UnaryFn.index.comp f
  have ix : UnaryFn index:=UnaryFn.index
  have pm : permutation∈FP:=mem_FP_comp slices_fp.2 KuhnCoordinateField.minimal_fp
  have bv : baseWord∈FP:=mem_FP_comp (mem_FP_comp (mem_FP_pair rt s) slices_fp.1) KuhnCoordinateField.field_fp
  have hp : FPPred plus:=KuhnPrefixDirection.hit_pred pm rt rk ix
  have hn : FPPred minus:=(FPPred.lt (UnaryFn.const 0) ix).and
    (KuhnPrefixDirection.hit_pred pm rt rk (ix.sub (UnaryFn.const 1)))
  have fg {P : W→Prop} (h : FPPred P) : flag P∈FP:=h.ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)
  have ds : UnaryFn dim:=UnaryFn.length (mem_FP_comp s s)
  exact (FPPred.lt ix ((ds.comp rt).add (UnaryFn.const 1))).ite_mem_FP
    (KuhnCoordinateShift.word_fp bv (fg hp) (fg hn)) (constFn_mem_FP _)
end FairDivision.FE.MixedManna.KuhnCellCoordinateMachine
