import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexOwnerRead

/-! The signed label input at one vertex, including its actual owner reply. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.LabelSource
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open Lax109476.RationalEncoding Lax109476.RationalCertificates VertexProgram VertexAssignment
abbrev W := List Bool
def q (z : W) := pairFst (pairFst z)
def N (z : W) := VertexInputs.N (q z)
def M (z : W) := VertexInputs.M (q z)
def delta := pairSnd
noncomputable def wt (z : W) (i : ℕ) := VertexInputs.weight (q z) i
noncomputable def val (z : W) (i g : ℕ) := VertexInputs.val (q z) i g
noncomputable def owner (z : W) (g : ℕ) := VertexOwnerRead.count (child (pairFst z) g)
structure Spells {n m : ℕ} (z : W) (v : Fin n → Fin m → ℚ) (A : Allocation n m) (w : Fin n → ℚ) (d : ℚ) : Prop where
  hn : N z=n
  hm : M z=m
  hd : delta z=rat d
  ha : ∀ g : Fin m, owner z g=(A g).val
  hw : ∀ i : Fin n, wt z i=rat (w i)
  hv : ∀ (i : Fin n) (g : Fin m), val z i g=rat (v i g)
theorem fields : UnaryFn N ∧ UnaryFn M ∧ delta∈FP := by
  have hq : q∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  exact ⟨VertexInputs.dimensions.1.comp hq,VertexInputs.dimensions.2.1.comp hq,Cobham.sndBlock_mem_FP⟩
theorem reads {ctx : W→W} {i g : W→ℕ} (hctx : ctx∈FP) (hi : UnaryFn i) (hg : UnaryFn g) :
    UnaryFn (fun z=>owner (ctx z) (g z)) ∧ (fun z=>wt (ctx z) (i z))∈FP ∧ (fun z=>val (ctx z) (i z) (g z))∈FP := by
  have h:=mem_FP_comp hctx Cobham.fstBlock_mem_FP
  have hq:=mem_FP_comp h Cobham.fstBlock_mem_FP
  have old:=VertexInputs.reads hq hi hg
  exact ⟨VertexOwnerRead.count_unary.comp (mem_FP_pair h hg.mem_FP),old.1,old.2.1⟩
theorem spells {n m d : ℕ} (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta delta : ℚ)
    (y : Fin (edges n m (r+1)+2) → ℚ) (f : Fin d → ℚ) (A : Chosen n m (r+1))
    (h : marked (decode (BoundedFlowProgram.flow (BoundedFlowQueries.named y))) A) :
    Spells (pair (pair (VertexInputs.input L (r+1) v w p eta) (block (encodeCertificate (.optimal y f)))) (rat delta))
      v (VertexAssignment.owner A) w delta := by
  let raw:=VertexInputs.input L (r+1) v w p eta
  let rep:=block (encodeCertificate (.optimal y f))
  obtain ⟨hn,hm,hh,_,_,hw,hv,_⟩:=VertexInputs.on_input L (r+1) v w p eta
  refine ⟨by simpa only [N,q,pairFst_pair] using hn,by simpa only [M,q,pairFst_pair] using hm,pairSnd_pair ..,?_,?_,?_⟩
  · intro g
    simpa only [owner,pairFst_pair,VertexAssignment.owner] using VertexOwnerRead.count_exact raw hn hh y f A h g
  · intro i
    simpa only [wt,q,pairFst_pair] using hw i
  · intro i g
    simpa only [val,q,pairFst_pair] using hv i g
end FairDivision.FE.MixedManna.Interval.LabelSource
