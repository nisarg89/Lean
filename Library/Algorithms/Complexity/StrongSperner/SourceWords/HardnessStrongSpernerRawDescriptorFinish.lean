import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateTableRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawOutputTableRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix

/-!
# Closing the four physical raw source columns

The two counted readers establish prefix invariants. At their declared
counts, the physical arrays are exactly the four typed source columns.
This theorem is the bridge from the public word parser to the finite
feedback-gadget constructor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawDescriptorFinish

open StrongSpernerRawGateArraysRAM
open StrongSpernerRawOutputRAM
open MarketTagArrayPrefix

def RawSourceDescriptorArrays {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (σ : Lax808846Proofs.Imp.Env) : Prop :=
  σ.arrs "raw.kind" = kindWords C ∧
  σ.arrs "raw.arg0" = firstOperandWords C ∧
  σ.arrs "raw.arg1" = secondOperandWords C ∧
  σ.arrs "raw.output" = outputAddressWords C

theorem rawSourceDescriptorArrays_of_finished_prefixes
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (σ : Lax808846Proofs.Imp.Env)
    (hgate : RawGatePrefixes C gates σ)
    (houtput : RawOutputPrefix C N σ) :
    RawSourceDescriptorArrays C σ := by
  rcases hgate with ⟨hk, ha0, ha1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact PrefixFilled.finish _ _
      (by simpa [kindWords] using hk)
  · exact PrefixFilled.finish _ _
      (by simpa [firstOperandWords] using ha0)
  · exact PrefixFilled.finish _ _
      (by simpa [secondOperandWords] using ha1)
  · exact PrefixFilled.finish _ _
      (by simpa only [outputAddressWords_length] using (show PrefixFilled (outputAddressWords C) (σ.arrs "raw.output") N from houtput))

end StrongSpernerRawDescriptorFinish
end FairDivision.FE.Hardness
