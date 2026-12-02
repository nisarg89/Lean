import FairDivision.Cake.RobertsonWebb

/-! Compatibility names for the addendum proofs. -/

namespace FairDivision.BF.Addendum.CakeQueryModel

open Set

export FairDivision.Cake (Point length Valuation Profile
  Valuation.value Valuation.value_nonneg Valuation.value_self Valuation.value_cake Valuation.value_mono
  Valuation.value_add Valuation.continuousOn_cumulative Valuation.continuousOn_reverse
  Valuation.cut_exists Valuation.reverse_cut_exists)
export FairDivision.Cake.RobertsonWebb (Query IsCut History Protocol Oracle exists_valid_oracle
  Query.Reply Query.Valid Query.cut_feasible_iff Query.exists_valid
  Query.eval Query.cut Oracle.Valid Protocol.advance Protocol.run Protocol.HaltsAt Protocol.Terminates)

/-- A connected four-agent finish: five ordered endpoints cut four intervals,
and the permutation assigns one interval to each agent. -/
structure FourPieceOutput where
  cuts : Fin 5 → Point
  assignment : Equiv.Perm (Fin 4)
  monotone_cuts : Monotone cuts
  starts_at_zero : (cuts 0 : ℝ) = 0
  ends_at_one : (cuts 4 : ℝ) = 1

namespace FourPieceOutput

def pieceSet (output : FourPieceOutput) (piece : Fin 4) : Set ℝ :=
  Icc (output.cuts piece.castSucc : ℝ) (output.cuts piece.succ : ℝ)

/-- The value matrix induced by a profile and a concrete finished partition. -/
noncomputable def pieceValue (profile : Profile (Fin 4))
    (output : FourPieceOutput) (agent piece : Fin 4) : ℝ :=
  (profile agent).value (output.cuts piece.castSucc) (output.cuts piece.succ)

/-- Exact envy-freeness for the intervals assigned by `output.assignment`. -/
def EnvyFree (profile : Profile (Fin 4)) (output : FourPieceOutput) : Prop :=
  ∀ agent piece,
    pieceValue profile output agent piece ≤
      pieceValue profile output agent (output.assignment agent)

end FourPieceOutput

abbrev FourPieceProtocol := Protocol (Fin 4) FourPieceOutput

end FairDivision.BF.Addendum.CakeQueryModel
