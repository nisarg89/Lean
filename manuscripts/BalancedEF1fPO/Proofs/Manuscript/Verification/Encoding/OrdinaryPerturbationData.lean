import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.OrdinaryProductWords
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.CoarseDyadicPerturbation
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentNearbyFaceWitness
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScalingEquivalences
import Lax109476Proofs.WordSolverSize

/-! The product preprocessor's original integer center and margin admit a generic coarse dyadic perturbation. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.OrdinaryPerturbationData
open FairDivision.Optimization RationalWordOpsFP OrdinaryProductWords Lax759944.BinaryWordEncoding
abbrev Input := UniformProductPreprocessorRAM.Input
def s (a : Input) := 2+2*(block (UniformProductPreprocessorRAM.inputWords a)).length+
  (block (UniformProductPreprocessorRAM.outputWords a)).length
def perturbed (a : Input) := KroneckerPerturbation.values (fixedAgentProductIntegerValues a.values) (4^(CoarseDyadicPerturbation.precision (s a)))
theorem regular (a : Input) (anchor : Fin a.n) :
    RealizesGenericComparisonMinorPattern anchor (perturbed a) ∧ ∀i g,
      |perturbed a i g-(rationalTableNum (scaled a) i g:ℚ)|≤radius a := by
  let V := rationalTableValueBound (scaled a)
  let S := s a
  let old := UniformProductPreprocessorRAM.inputWords a
  let prepared := UniformProductPreprocessorRAM.outputWords a
  have width (xs : List ℕ) : bitSize xs≤(block xs).length := by
    rw [block,BooleanWordCodecsTM2.encodeSymbols_length]; change bitSize xs≤2*bitSize xs; omega
  have pars := UniformProductPreprocessorTM2.parameters a
  change a.n≤bitSize old ∧ a.m≤bitSize old ∧ a.n*a.m≤bitSize old ∧ rationalTableInputBits a.values≤bitSize old at pars
  have nlen : a.n≤S := by have h:=width old; change _≤2+2*(block old).length+_; omega
  have vsize := fixedAgentProductValueBound_bits_le_inputBits a.values
  have hV : V.size≤S := by
    change (rationalTableValueBound (fixedAgentProductScaledValues a.values)).size≤2+2*(block old).length+_
    have h := width old
    omega
  have mem : (radius a).den ∈ prepared := by
    simp [prepared,radius,scaled,UniformProductPreprocessorRAM.outputWords,fixedAgentProductPreprocessorOutputWords,
      sparseFESection5OrdinaryInputWords,fixedAgentProductOrdinaryCase,UniformProductPreprocessorRAM.fixedInput,
      sparseFEOrdinaryWordTape,Lax109476.RationalEncoding.encodeRational]
  have hd := Lax109476Proofs.WordSolverSize.member_size_le mem
  have hs : (radius a).den.size≤S := by
    have h:=width prepared
    change _≤2+2*(block old).length+(block prepared).length
    omega
  have b (i : Fin a.n) (g : Fin a.m) : (fixedAgentProductIntegerValues a.values i g).natAbs≤V := by
    have h := rationalTableNum_abs_le_bound (scaled a) i g
    rw [show rationalTableNum (scaled a)=fixedAgentProductIntegerValues a.values from fixedAgentProductScaledValues_num_eq _] at h
    exact_mod_cast (show ((fixedAgentProductIntegerValues a.values i g).natAbs:ℤ)≤(V:ℤ) from by rw [Int.natCast_natAbs]; exact h)
  have h := CoarseDyadicPerturbation.data (a.positive.trans_le a.enough) (fixedAgentProductIntegerValues a.values) b anchor (radius a) (fixedAgentEtaQ_pos a.positive) S nlen hV hs
  refine ⟨h.1,?_⟩
  intro i g
  rw [show rationalTableNum (scaled a)=fixedAgentProductIntegerValues a.values from fixedAgentProductScaledValues_num_eq _]
  have strict : 0<perturbed a i g-(fixedAgentProductIntegerValues a.values i g:ℚ) := (h.2 i g).1
  rw [abs_of_pos strict]
  exact (h.2 i g).2.le

end FairDivision.FE.MixedManna.OrdinaryPerturbationData
