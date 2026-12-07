import Algorithms.Complexity.Kuhn.CircuitWitnesses.GameTheoryPointerConjugateFP
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnZeroOriginRecovery
import GameTheoryComplexity.Backend.RawEndOfLineSemantics

/-! Compile uniform local Kuhn pointers to the standard asymmetric End-of-Line relation and retain the returned cell code. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCircuitWitness
open Complexity CRNT.Analysis.SpernerN SpernerND GameTheory.Complexity.Backend
abbrev W := List Bool
noncomputable def circuit (P : FPWordPointerPair) := P.sourceConjugate.compile.choose
theorem circuit_fp (P : FPWordPointerPair) : circuit P∈FP := by
  exact P.sourceConjugate.compile.choose_spec.1
theorem retained {d q : ℕ} (C : KuhnNestedColoring d q) (hd : 0<d) (hq : 0<q)
    (P : FPWordPointerPair) (x : W) (hw : (P.ruler x).length=kuhnNestedWordBits d q)
    (hp : ∀v : W,v.length=kuhnNestedWordBits d q → P.predecessor x v=C.predecessorListSpec v)
    (hs : ∀v : W,v.length=kuhnNestedWordBits d q → P.successor x v=C.successorListSpec v) :
    rawEndOfLineSourceValid (circuit P x) ∧ ∀v : W,rawEndOfLineRelation (circuit P x) v →
      ∃ (j : Fin d) (c : Cell (j.val+1) q),kuhnRecursiveStateToList (some ⟨j,c⟩)=kuhnFlipSourceBit v ∧
        j.val+1=d ∧ isPanchromatic (C.color j).color c.simplexVerts := by
  let inst:=circuit P x
  let k:=kuhnNestedWordBits d q
  let a:=kuhnConjugateSourceBit C.predecessorListSpec
  let b:=kuhnConjugateSourceBit C.successorListSpec
  obtain ⟨length,ports⟩:=P.sourceConjugate.compile.choose_spec.2 x (show 0<(P.sourceConjugate.ruler x).length by
    change 0<(P.ruler x).length;rw [hw];exact kuhnNestedWordBits_pos _ _)
  have width : endOfLineWidth inst=k:=length.trans hw
  have eval (v : W) (hv : v.length=k) : endOfLinePredecessor inst v=a v ∧ endOfLineSuccessor inst v=b v := by
    obtain ⟨pre,suc⟩:=ports v (hv.trans hw.symm)
    have t : (kuhnFlipSourceBit v).length=kuhnNestedWordBits d q:=by simpa using hv
    exact ⟨pre.trans (congrArg kuhnFlipSourceBit (hp _ t)),suc.trans (congrArg kuhnFlipSourceBit (hs _ t))⟩
  have alen (v : W) : (a v).length=v.length:=kuhnConjugateSourceBit_length _ C.predecessorListSpec_length _
  have blen (v : W) : (b v).length=v.length:=kuhnConjugateSourceBit_length _ C.successorListSpec_length _
  let zero:=endOfLineOrigin inst
  have oz : zero=List.replicate k false:=by simp only [zero,endOfLineOrigin,width]
  have zl : zero.length=k:=by rw [oz,List.length_replicate]
  obtain ⟨pz,sz⟩:=eval zero zl
  have s0 : a zero=zero:=by rw [oz];exact C.zeroOriginPredecessor_source
  have s1 : b zero≠zero:=by rw [oz];exact C.zeroOriginSuccessor_moves hd hq
  have good : rawEndOfLineSourceValid inst:=⟨pz.trans s0,fun e=>s1 (sz.symm.trans e)⟩
  have first : endOfLinePredecessor inst (endOfLineSuccessor inst zero)=zero:=by
    rw [sz,(eval (b zero) ((blen _).trans zl)).1,oz]
    exact C.zeroOriginFirstEdge_valid hd hq
  refine ⟨good,?_⟩
  intro v solution
  change rawEndOfLineRelation inst v at solution
  rcases solution with ⟨_,len,raw⟩|⟨bad,_⟩
  · have vl:=len.trans width
    have nonzero : v≠zero:=by
      intro same
      subst v
      rcases raw with broken|⟨ne,_⟩
      · exact broken first
      · exact ne rfl
    obtain ⟨pv,sv⟩:=eval v vl
    have mismatch : a (b v)≠v ∨ b (a v)≠v:=by
      rcases raw with h|⟨_,h⟩
      · exact Or.inl (by simpa only [sv,(eval (b v) ((blen _).trans vl)).1] using h)
      · exact Or.inr (by simpa only [pv,(eval (a v) ((alen _).trans vl)).2] using h)
    apply C.listEOLSolution_retained_top_rainbow hd hq (kuhnFlipSourceBit v) (by simpa using vl)
    · intro e
      apply nonzero
      have eq:=congrArg kuhnFlipSourceBit e
      simpa only [kuhnFlipSourceBit_flip,kuhnFlipSourceBit_source,oz,k] using eq
    · exact (kuhnConjugateSourceBit_raw_mismatch _ _ _).mp mismatch
  · exact False.elim (bad good)
end FairDivision.FE.MixedManna.KuhnCircuitWitness
