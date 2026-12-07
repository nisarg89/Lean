import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairCoreFP
import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBitsBridge
import Complexitylib.Classes.P.NatCodes

/-! Exact ordinary natural-header writer proof, separated unchanged from
the source/answer facade's unrelated threshold-machine imports. -/
set_option autoImplicit false
namespace FairDivision.FE.Hardness.PublicAnswerPairFP
open Complexity

theorem lengthHeader_mem_FP {n : Word → ℕ} (hn : UnaryFn n) :
    (fun z => FairDivision.FE.lengthPrefixedNatBits (n z)) ∈ FP := by
  have hPrefix := hn.size.mem_FP
  have hBody := bits_mem_FP hn
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP hPrefix (constFn_mem_FP [false])) hBody)
  intro z
  exact (lengthPrefixedNatBits_eq_bits (n z)).symm

end FairDivision.FE.Hardness.PublicAnswerPairFP
