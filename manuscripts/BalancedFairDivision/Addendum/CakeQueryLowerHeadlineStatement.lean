import BalancedFairDivision.Addendum.CakeAdversaryAssembly

/-!
# Sixteen-agent output contract for the cake query lower bound

A division of the cake among `n` agents is a family of sets `d i`. It is
complete when the pieces cover `[0,1]` and are pairwise disjoint up to null
sets. It is 2-connected when each piece is, up to null sets, a union of at most
two intervals. It is `ε`-balanced when all piece lengths differ by at most `ε`,
and envy-free for a profile when no agent strictly prefers another piece to her
own. Null-set equivalence is used throughout, as in the manuscript.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeQueryLowerHeadline

open MeasureTheory Set CakeQueryModel CakeAdversaryAssembly

/-- Agent `i` receives the cake set `d i`. -/
abbrev Division (n : ℕ) := Fin n → Set ℝ

/-- A set is, up to null sets, a union of at most two intervals in `[0,1]`. -/
def IsTwoIntervalUnion (S : Set ℝ) : Prop :=
  ∃ I : Finset (ℝ × ℝ), I.card ≤ 2 ∧
    (∀ ab ∈ I, ab.1 ≤ ab.2 ∧ Icc ab.1 ab.2 ⊆ Icc 0 1) ∧
    S =ᵐ[volume] ⋃ ab ∈ I, Icc ab.1 ab.2

/-- The pieces cover the cake and are pairwise disjoint up to null sets. -/
def IsComplete {n : ℕ} (d : Division n) : Prop :=
  (⋃ i, d i) =ᵐ[volume] Icc (0 : ℝ) 1 ∧ Pairwise fun i j => AEDisjoint volume (d i) (d j)

/-- Lengths of all pieces differ by at most `ε`. -/
def IsBalanced {n : ℕ} (ε : ℝ) (d : Division n) : Prop :=
  ∀ i j, volume.real (d i) - volume.real (d j) ≤ ε

/-- Each agent weakly prefers her own piece to every other piece. -/
def IsEnvyFree {n : ℕ} (profile : Profile (Fin n)) (d : Division n) : Prop :=
  ∀ i j, (profile i).measure.real (d j) ≤ (profile i).measure.real (d i)

/-- A complete `ε`-balanced 2-connected envy-free division for sixteen agents. -/
def Acceptable (ε : ℝ) (profile : Profile (Fin 16)) (d : Division 16) : Prop :=
  IsComplete d ∧ (∀ i, IsTwoIntervalUnion (d i)) ∧ IsBalanced ε d ∧ IsEnvyFree profile d

/-- Rejection of malformed outputs needs no adversary: any profile rejects a
division that fails completeness, 2-connectivity, or balance. Only well-formed
divisions require the envy-freeness violation from the hidden-knot argument. -/
theorem not_acceptable_of_not_complete {ε : ℝ} {profile : Profile (Fin 16)} {d : Division 16}
    (h : ¬ IsComplete d) : ¬ Acceptable ε profile d :=
  fun accepted => h accepted.1

theorem not_acceptable_of_not_two_connected {ε : ℝ} {profile : Profile (Fin 16)}
    {d : Division 16} (h : ¬ ∀ i, IsTwoIntervalUnion (d i)) : ¬ Acceptable ε profile d :=
  fun accepted => h accepted.2.1

theorem not_acceptable_of_not_balanced {ε : ℝ} {profile : Profile (Fin 16)} {d : Division 16}
    (h : ¬ IsBalanced ε d) : ¬ Acceptable ε profile d :=
  fun accepted => h accepted.2.2.1

/-- A ledger adversary for an acceptability predicate refutes any protocol that
terminates on every profile and always returns acceptable outputs. -/
theorem not_terminating_correct_of_ledgerAdversary {ε : ℝ}
    {protocol : Protocol (Fin 16) (Division 16)}
    (adversary : LedgerAdversary protocol (Acceptable ε))
    (limit : (∀ steps, ∃ history, protocol.run adversary.script steps = .inl history) →
      ∃ profile, adversary.RealizesRun profile) :
    ¬ (protocol.Terminates ∧ ∀ profile oracle, oracle.Valid profile →
      ∀ steps output, protocol.HaltsAt oracle steps output → Acceptable ε profile output) :=
  adversary.not_terminates_and_correct limit

end FairDivision.BF.Addendum.CakeQueryLowerHeadline
