import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitSource
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefixCore
import Lax808846Proofs.Imp

/-! Pure output-address words and their prefix predicate, moved once from
the physical parser. The parser retains its original command and proofs. -/
set_option autoImplicit false
namespace FairDivision.FE.Hardness
namespace StrongSpernerRawOutputRAM
open Lax808846Proofs.Imp MarketTagArrayPrefix

def outputAddressWords {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : List ℕ :=
  List.ofFn fun i : Fin N => (C.circuit.output i).val

theorem outputAddressWords_length {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    (outputAddressWords C).length = N := by
  simp [outputAddressWords]

def RawOutputPrefix {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (k : ℕ) (σ : Env) : Prop :=
  PrefixFilled (outputAddressWords C)
    (σ.arrs "raw.output") k

end StrongSpernerRawOutputRAM
end FairDivision.FE.Hardness
