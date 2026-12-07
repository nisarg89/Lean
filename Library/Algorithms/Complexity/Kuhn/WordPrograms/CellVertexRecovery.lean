import Algorithms.Complexity.Kuhn.WordPrograms.KuhnMeshFrame
import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP

/-! Scan the vertices of the retained cell and return an allocation accepted by the original relation. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.CellVertexRecovery
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP
abbrev W := List Bool
def count (z:W) := KuhnMeshFrame.dim (pairFst z)+1
def original (z:W) := pairFst (pairFst z)
def candidate (atVertex owners:W→W) (u:W) := owners (pair (original (pairFst u)) (atVertex u))
def pass (atVertex owners:W→W) (test:W→Prop) (u:W) := test (pair (original (pairFst u)) (candidate atVertex owners u))
noncomputable def recover (atVertex owners:W→W) (test:W→Prop) (z:W) : W := by
  classical exact if ∃ i<count z,pass atVertex owners test (child z i) then
    BoundedCandidateSearchFP.output count (pass atVertex owners test) (candidate atVertex owners) z else []
theorem recover_fp {atVertex owners:W→W} {test:W→Prop} (hg:atVertex∈FP) (ho:owners∈FP) (ht:FPPred test) :
    recover atVertex owners test∈FP := by
  classical
  have f:=Cobham.fstBlock_mem_FP
  have n : UnaryFn count:=(KuhnMeshFrame.dim_unary.comp f).add (UnaryFn.const 1)
  have src : (fun u:W=>original (pairFst u))∈FP:=mem_FP_comp (mem_FP_comp f f) f
  have cand : candidate atVertex owners∈FP:=mem_FP_comp (mem_FP_pair src hg) ho
  have p : FPPred (pass atVertex owners test):=ht.comp (mem_FP_pair src cand)
  exact (FPPred.exists_lt n p).ite_mem_FP (BoundedCandidateSearchFP.output_fp n p cand) (constFn_mem_FP _)
theorem retained {d N:ℕ} (source cell:W) (verts:Fin (d+1)→W) (atVertex owners:W→W) (test:W→Prop)
    (read : ∀i:Fin (d+1),atVertex (child (pair (KuhnMeshFrame.pack source d N) cell) i)=verts i)
    (success : ∃ i:Fin (d+1),test (pair source (owners (pair source (verts i))))) :
    ∃ i:Fin (d+1), let out:=recover atVertex owners test (pair (KuhnMeshFrame.pack source d N) cell)
      out = owners (pair source (verts i)) ∧ test (pair source out) := by
  classical
  let z:=pair (KuhnMeshFrame.pack source d N) cell
  have n:count z=d+1:=by simp [count,z]
  have src:original z=source:=by simp [original,z,KuhnMeshFrame.pack]
  have ret (i:Fin (d+1)) : candidate atVertex owners (child z i) = owners (pair source (verts i)):=by
    simp only [candidate,child,pairFst_pair,src,show atVertex (pair z (List.replicate i.val true))=_ from read i]
  have ok (i:Fin (d+1)) : pass atVertex owners test (child z i) ↔ test (pair source (owners (pair source (verts i)))):=by
    simp only [pass,show original (pairFst (child z i))=source by simp [child,src],ret]
  obtain ⟨i,hi⟩:=success
  have found : ∃ j<count z,pass atVertex owners test (child z j):=⟨i,by rw [n]; exact i.isLt,(ok i).2 hi⟩
  have hit:=BoundedCandidateSearchFP.correct count (pass atVertex owners test) (candidate atVertex owners)
    (fun w=>∃ i:Fin (d+1),w = owners (pair source (verts i)) ∧ test (pair source w)) z found (by
      intro j hj hs
      let i:Fin (d+1):=⟨j,by simpa only [n] using hj⟩
      exact ⟨i,ret i,by rw [ret i]; exact (ok i).1 hs⟩)
  change ∃ i:Fin (d+1), recover atVertex owners test z = owners (pair source (verts i)) ∧ test (pair source (recover atVertex owners test z))
  simpa only [recover,if_pos found] using hit
end FairDivision.FE.MixedManna.CellVertexRecovery
