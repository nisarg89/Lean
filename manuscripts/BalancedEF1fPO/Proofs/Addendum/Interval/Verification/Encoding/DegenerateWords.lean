import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SourceProfile
import BalancedEF1fPO.Proofs.Addendum.Interval.Existence
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.SearchRelation

/-! Direct original-word solutions for empty item sets and the single integral agent. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.DegenerateWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
abbrev W := List Bool
noncomputable def zeroOwners (z:W) := List.replicate (IntegralSourceFields.items z) false
noncomputable def small (z:W) : Prop := IntegralSourceFields.items z=0 ∨ BoundedLaxFieldsFP.get 0 (SourceProfile.raw z)≤1
theorem physical : zeroOwners∈FP ∧ FPPred small := by
  have m:=(BoundedLaxFieldsFP.get_unary 1).comp InputReader.read_mem_FP
  have n:=(BoundedLaxFieldsFP.get_unary 0).comp SourceProfile.raw_fp
  exact ⟨m.replicate_mem_FP false,(FPPred.eq m (UnaryFn.const 0)).or (FPPred.le n (UnaryFn.const 1))⟩
theorem on_input (I:IntegralInput) : small I.word ↔ I.m=0 ∨ I.n=1 := by
  have m:=SourceProfile.m_exact I.positive I.values (I.lo:ℚ) (I.hi:ℚ)
  change IntegralSourceFields.items I.word=0 ∨ _ ↔ _
  rw [show IntegralSourceFields.items I.word=I.m from m]
  by_cases hm:I.m=0
  · simp [hm]
  · have r:=SourceProfile.raw_exact I.positive I.values (I.lo:ℚ) (I.hi:ℚ)
    have hd:=ComparisonRawInput.dims (SourceProfile.input I.positive I.values) (Nat.pos_of_ne_zero hm)
    rw [show SourceProfile.raw I.word=_ from r,hd.1]
    change I.m=0 ∨ I.n≤1 ↔ _
    have := I.positive; omega
theorem integral (I:IntegralInput) (h:I.m=0 ∨ I.n=1) : ∃ A : Allocation I.n I.m,
    zeroOwners I.word=allocationBits A ∧ IntegralSolution I.lo I.hi (toReal I.values) A := by
  obtain ⟨A,hit⟩:=commonBounds_exists I.positive I.lo I.hi I.admissible (toReal I.values)
  refine ⟨A,?_,hit⟩
  have m:=SourceProfile.m_exact I.positive I.values (I.lo:ℚ) (I.hi:ℚ)
  rw [zeroOwners,show IntegralSourceFields.items I.word=I.m from m]
  have own (g:Fin I.m) : ownerBits (A g)=[false] := by
    have ha:=(A g).isLt
    have hg:=g.isLt
    rw [ownerBits,show (A g).val=0 by omega]; rfl
  simp only [allocationBits,own,List.ofFn_const,List.flatten_replicate_singleton]
theorem fractional (I:FractionalInput) (h:I.m=0) : ∃ x : Fin I.n→Fin I.m→ℚ,
    []=fractionalOutput x ∧ DivisibleSolution I.lo I.hi (toReal I.values) (toReal x) := by
  obtain ⟨_,all⟩:=divisible_supported_exists.2
  obtain ⟨x,⟨hf,he,wt,hs⟩,_⟩:=all I
  refine ⟨x,List.length_eq_zero_iff.mp ?_ |>.symm,hf,he,supported_paretoOptimal hs⟩
  simp [fractionalOutput,rationalTableBits_length,tableEntryCost,h]
end FairDivision.FE.MixedManna.Interval.DegenerateWords
