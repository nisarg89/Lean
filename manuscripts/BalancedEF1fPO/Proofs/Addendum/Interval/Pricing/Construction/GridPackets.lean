import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.BarycentricWords
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.NormalizedSeed
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnMeshFrame

/-! Prepare the physical Sperner frame and per-point query from the normalized source. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace FairDivision.FE.MixedManna.Interval.GridPackets
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open CRNT.Analysis.SpernerN
abbrev W := List Bool
def params (z:W) := pairFst z
def lo (z:W) := pairFst (pairSnd z)
def val (z:W) := pairSnd (pairSnd z)
def dims (z:W) := pairFst (params z)
def high (z:W) := pairFst (pairSnd (params z))
def bound (z:W) := pairSnd (pairSnd (params z))
noncomputable def mesh (z:W) := readField 1 (ParameterFormula.mesh (params z))
noncomputable def frame (z:W) := pair z (pair (List.replicate ((pairFst (dims z)).length-1) true) (mesh z))
noncomputable def packet (t:W) :=
  let z:=pairFst t
  let P:=params z
  let ro:=ParameterFormula.compute ParameterFormula.rho P
  let la:=ParameterFormula.compute ParameterFormula.lam P
  let et:=ParameterFormula.compute ParameterFormula.eta P
  let de:=ParameterFormula.compute ParameterFormula.delta P
  let vtx:=pair (pair (pairFst (dims z)) (pair ro (ParameterFormula.mesh P))) (pairSnd t)
  let base:=pair (pairFst (dims z)) (pair (pairSnd (dims z)) (pair (high z)
    (pair (pair et (rat 0)) (pair (BarycentricWords.output vtx) (val z)))))
  pair base (pair (lo z) (pair (bound z) (pair la de)))
theorem physical : frame∈FP ∧ packet∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have s:=Cobham.sndBlock_mem_FP
  have param : params∈FP:=f
  have dim : dims∈FP:=mem_FP_comp param f
  have hi : high∈FP:=mem_FP_comp (mem_FP_comp param s) f
  have ve : val∈FP:=mem_FP_comp s s
  have low : lo∈FP:=mem_FP_comp s f
  have big : bound∈FP:=mem_FP_comp (mem_FP_comp param s) s
  have meshP:=mem_FP_comp param ParameterFormula.mesh_fp
  have inset : mesh∈FP:=mem_FP_comp meshP (NaturalWordFrame.source_mem_FP _)
  have nn:=mem_FP_comp dim f
  have mm:=mem_FP_comp dim s
  refine ⟨KuhnMeshFrame.pack_fp id_mem_FP ((UnaryFn.length nn).sub (UnaryFn.const 1)) inset,?_⟩
  have P:=mem_FP_comp f param
  have scalar (a:ParameterFormula.F):=(mem_FP_comp P (ParameterFormula.poly a))
  have vtx:=mem_FP_pair (mem_FP_pair (mem_FP_comp f nn) (mem_FP_pair (scalar ParameterFormula.rho)
      (mem_FP_comp f meshP))) s
  have base:=mem_FP_pair (mem_FP_comp f nn) (mem_FP_pair (mem_FP_comp f mm) (mem_FP_pair (mem_FP_comp f hi)
    (mem_FP_pair (mem_FP_pair (scalar ParameterFormula.eta) (constFn_mem_FP (rat 0)))
    (mem_FP_pair (mem_FP_comp vtx BarycentricWords.output_fp) (mem_FP_comp f ve)))))
  exact mem_FP_pair base (mem_FP_pair (mem_FP_comp (g:=lo) f low) (mem_FP_pair (mem_FP_comp (g:=bound) f big)
    (mem_FP_pair (scalar ParameterFormula.lam) (scalar ParameterFormula.delta))))
theorem spells {d m:ℕ} (L H V:ℕ) (v:Fin (d+1)→Fin m→ℚ) :
    let n:=d+1
    let N:=exactMesh n m H V
    let X:=NormalizedSeed.X L H V v
    frame X=KuhnMeshFrame.pack X d N ∧ ∀ p : Pt d N,
      packet (pair X (block (List.ofFn p.1)))=VertexPacket.input L H V (lambdaRat n m V) (etaRat n m H V) (deltaRat n m V)
        (BarycentricWords.weights (floorRat n m V) p) v := by
  let n:=d+1
  let N:=exactMesh n m H V
  let X:=NormalizedSeed.X L H V v
  let P:=ParameterInputs.source n m H V
  have pp:params X=P:=by simp [X,P,params,NormalizedSeed.X,n]
  have dim:dims X=pair (List.replicate n true) (List.replicate m true):=by simp [dims,pp,P,ParameterInputs.source]
  have h:high X=List.replicate H true:=by simp [high,pp,P,ParameterInputs.source]
  have b:bound X=rat V:=by simp [bound,pp,P,ParameterInputs.source]
  have l:lo X=List.replicate L true:=by simp [lo,X,NormalizedSeed.X]
  have vx:val X=block (Lax109476Proofs.WordDecoding.encodeRows v):=by simp [val,X,NormalizedSeed.X]
  obtain ⟨ro,de,la,et,me⟩:=ParameterFormula.correct n m H V
  change ParameterFormula.mesh P=rat (N:ℚ) at me
  have fld : readField 1 (rat (N:ℚ))=block [N]:=by
    let xs:=Lax109476.RationalEncoding.encodeRational (N:ℚ)
    apply (NaturalWordFrame.source_on_words [.emitWord (.cell 1)] xs (by simp [NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid])).trans
    apply congrArg block
    simp [NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,xs,Lax109476.RationalEncoding.encodeRational]
  change frame X=KuhnMeshFrame.pack X d N ∧ ∀p:Pt d N,packet (pair X (block (List.ofFn p.1)))=
     VertexPacket.input L H V (lambdaRat n m V) (etaRat n m H V) (deltaRat n m V) (BarycentricWords.weights (floorRat n m V) p) v
  refine ⟨by simp [frame,dim,mesh,pp,me,fld,KuhnMeshFrame.pack,n],?_⟩
  intro p
  have w:=BarycentricWords.spells (show 0<N from Rat.pos _) (floorRat n m V) p
  change BarycentricWords.output (pair (pair (List.replicate n true) (pair (rat (floorRat n m V)) (rat N))) (block (List.ofFn p.1)))=_ at w
  change ParameterFormula.compute ParameterFormula.rho P=_ at ro
  change ParameterFormula.compute ParameterFormula.delta P=_ at de
  change ParameterFormula.compute ParameterFormula.lam P=_ at la
  change ParameterFormula.compute ParameterFormula.eta P=_ at et
  simp only [packet,pairFst_pair,pairSnd_pair,pp,dim,h,b,l,vx,ro,de,la,et,me,w,VertexPacket.input,FoldedNativeInput.source]
  rfl

end FairDivision.FE.MixedManna.Interval.GridPackets
