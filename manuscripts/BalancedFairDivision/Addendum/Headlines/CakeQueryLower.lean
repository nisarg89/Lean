import BalancedFairDivision.Addendum.CakeLowerRejectionAssembly

/-! Contract: `thm:cake-query-lower`. For n = 16 and 0 < ε < 1/16, no
deterministic Robertson–Webb protocol that terminates on every profile of
nonatomic additive cake valuations can guarantee a complete ε-balanced
2-connected EF division. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision.BF.Addendum.CakeQueryLowerHeadline
open FairDivision.BF.Addendum.CakeQueryModel

theorem cake_query_lower (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 16) :
    ¬ ∃ protocol : Protocol (Fin 16) (Division 16), protocol.Terminates ∧
      ∀ profile oracle, oracle.Valid profile →
        ∀ steps output, protocol.HaltsAt oracle steps output → Acceptable ε profile output :=
  FairDivision.BF.Addendum.CakeLowerRejectionAssembly.cake_query_lower ε hε0 hε1

end FairDivision.BF.Headlines
