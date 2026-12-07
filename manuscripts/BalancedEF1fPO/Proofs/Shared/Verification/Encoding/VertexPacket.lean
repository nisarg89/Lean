import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.SignedPriceInput
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexInputs

/-! Prepare both original solver queries at the same shifted lattice weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.Interval.VertexPacket
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open FoldedNativeInput Lax109476.RationalEncoding
abbrev W := List Bool
def input {n m : ℕ} (L H : ℕ) (V lam eta delta : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :=
  pair (FoldedNativeInput.source H eta 0 w v) (pair (List.replicate L true) (pair (rat V) (pair (rat lam) (rat delta))))
def base := pairFst
def low (z : W) := pairFst (pairSnd z)
def value (z : W) := pairFst (pairSnd (pairSnd z))
def lam (z : W) := pairFst (pairSnd (pairSnd (pairSnd z)))
def delta (z : W) := pairSnd (pairSnd (pairSnd (pairSnd z)))
noncomputable def qp (z : W) :=
  let b:=base z
  let cap:=run .add (run .mul (rat 4) (value z)) (rat 1)
  let q:=pair (pairFst b) (pair (pairFst (tail b)) (pair [] (pair (pair cap (lam z)) (pairSnd (payload b)))))
  pair (pair q (rat 0)) (pair (FoldedWordLinear.natRat (low z).length) (FoldedWordLinear.natRat (depth b)))
private def start : NaturalWordFrame.Expr := .add (.literal 1) (.mul (.literal 3) (.cell 0))
private def dropPlan : NaturalWordFrame.Plan := [.emitSlice start (.sub .length start)]
noncomputable def prices (z rep : W) := NaturalWordFrame.source dropPlan (field (agents (base z)) ++ rep)
noncomputable def ranked (z rep : W) := pair (base z) (pair (low z) (prices z rep))
theorem poly : qp∈FP ∧ delta∈FP ∧ ∀ {z rep : W→W}, z∈FP → rep∈FP → (fun t=>ranked (z t) (rep t))∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have s:=Cobham.sndBlock_mem_FP
  have ss:=mem_FP_comp s s
  have sss:=mem_FP_comp ss s
  have hv : value∈FP:=mem_FP_comp ss f
  have hl : lam∈FP:=mem_FP_comp sss f
  have low_fp : low∈FP:=mem_FP_comp s f
  have cap:=run_mem_FP .add (run_mem_FP .mul (constFn_mem_FP (rat 4)) hv) (constFn_mem_FP (rat 1))
  have pay : (fun z:W=>pairSnd (payload (base z)))∈FP:=mem_FP_comp (mem_FP_comp (mem_FP_comp (mem_FP_comp f s) s) s) s
  have b:=mem_FP_pair (mem_FP_comp f f) (mem_FP_pair (mem_FP_comp (mem_FP_comp f s) f)
    (mem_FP_pair (constFn_mem_FP []) (mem_FP_pair (mem_FP_pair cap hl) pay)))
  refine ⟨mem_FP_pair (mem_FP_pair b (constFn_mem_FP _)) (mem_FP_pair (FoldedWordLinear.nat_fp (UnaryFn.length low_fp))
    (FoldedWordLinear.nat_fp (FoldedNativeInput.dimensions.2.2.comp f))),mem_FP_comp sss s,?_⟩
  intro q r hq hr
  have base_fp:=mem_FP_comp hq f
  have inp:=Cobham.appendFn_mem_FP (field_fp (FoldedNativeInput.dimensions.1.comp base_fp)) hr
  exact mem_FP_pair base_fp (mem_FP_pair (mem_FP_comp (g:=low) hq low_fp) (mem_FP_comp inp (NaturalWordFrame.source_mem_FP dropPlan)))
theorem exact_queries {n m : ℕ} (L H : ℕ) (V lam eta delta : ℚ) (w ξ : Fin n → ℚ) (v : Fin n → Fin m → ℚ) (p : Fin m → ℚ) :
    let z:=input L H V lam eta delta w v
    qp z=SignedPriceInput.input L H (4*V+1) lam 0 w v ∧ VertexPacket.delta z=rat delta ∧
    ranked z (block (encodeVector ξ ++ encodeVector p))=VertexInputs.input L H v w p eta := by
  let z:=input L H V lam eta delta w v
  have size : agents (base z)=n:=by simp [z,input,base,agents,FoldedNativeInput.source]
  have tail' : prices z (block (encodeVector ξ ++ encodeVector p))=block (encodeVector p) := by
    let seq:=[n] ++ encodeVector ξ ++ encodeVector p
    have eq : field n ++ block (encodeVector ξ ++ encodeVector p)=block seq:=by
      simp [seq,field,block,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append,List.append_assoc]
    have off : start.eval seq=([n]++encodeVector ξ).length := by simp [seq,start,NaturalWordFrame.Expr.eval,Lax109476Proofs.WordDecoding.encodeVector_length,Nat.add_comm]
    have len : seq.length=([n]++encodeVector ξ).length+(encodeVector p).length:=List.length_append
    have frame:=NaturalWordFrame.source_on_words dropPlan seq (by simp [dropPlan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval,off,len])
    rw [prices,size,eq]
    refine frame.trans (congrArg block ?_)
    change (seq.drop (start.eval seq)).take (seq.length - start.eval seq) ++ [] = _
    rw [off,len,Nat.add_sub_cancel_left,List.append_nil]
    change (([n] ++ encodeVector ξ ++ encodeVector p).drop _).take _ = _
    rw [List.drop_left,List.take_length]
  change qp z=_ ∧ VertexPacket.delta z=_ ∧ ranked z _=_
  refine ⟨?_,by simp [z,input,VertexPacket.delta],?_⟩
  · simp [qp,z,input,base,value,VertexPacket.lam,low,run_rat,Op.eval,FoldedWordLinear.nat_word,SignedPriceInput.input,
      SignedQueryWords.input,FoldedQueryWords.input,FoldedNativeInput.source,tail,payload,depth,items,agents]
  · rw [ranked,tail']
    simp [z,base,low,input,VertexInputs.input]
end FairDivision.FE.MixedManna.Interval.VertexPacket
