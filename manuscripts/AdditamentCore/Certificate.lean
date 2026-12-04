import AdditamentCore.Theorems
import AdditamentCore.Proofs.Prices.Simultaneous
import AdditamentCore.Proofs.Ordinal.CopyReduction
import Voting.Ordinal.Budget34Witness
import AdditamentCore.Proofs.Entropy.Bounds
import AdditamentCore.Proofs.Entropy.Sharpness
import AdditamentCore.Proofs.Computation.FinalSearchRAM

/-! The numbered manuscript results with the exact types in `AdditamentCore.Theorems`. -/

set_option autoImplicit false

namespace AdditamentPB

theorem theorem1 : Spec.theorem1 := @exists_simultaneous_droop

theorem theorem2 : Spec.theorem2 := @exists_four_lindahl

theorem theorem3 : Spec.theorem3 :=
  fun h₁ h₂ => Ordinal.lower_bound_of_budget34_obstruction h₁ h₂
    Ordinal.exists_budget34_obstruction

theorem theorem4 : Spec.theorem4 := @Ordinal.exists_four_over_k_undominated

theorem theorem5 : Spec.theorem5 :=
  ⟨rfl, entropyConstant_lt_decimal, @exists_harmonicWinner,
    fun E W h => harmonicWinner_guarantees (E := E) (W := W) h, @harmonicWinner_sharp⟩

theorem theorem6 : Spec.theorem6 := computes_simultaneous_quotas

end AdditamentPB
