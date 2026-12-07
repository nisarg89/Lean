import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedFromTop
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryItemSelector

/-!
# The finite FE witness yields a proper top Kuhn coloring

This is the mathematical interface between the paper's selected finite
score-maximizing allocation and the directed Kuhn graph. Exact rational
QP, flow, and witness-region construction, plus their FP cost, remain
separate obligations. The pointwise score-maximizer and bounded selected
price supplied here are precisely the data consumed by the manuscript's
per-item H/K boundary estimate.

The conditional top-color theorem has a focused standard-axiom audit.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open FairDivision.Optimization

/-- Real simplex weights of one rational lattice query. -/
noncomputable def kuhnFiniteGridWeight {d q : ℕ}
    (hq : 0 < q) (t : Pt d q) : stdSimplex ℝ (Fin (d + 1)) :=
  ⟨realize t, realize_mem_stdSimplex hq t⟩

/-- A chosen score-maximizing balanced witness and bounded price at every
rational grid point define a proper top-dimensional Sperner coloring. -/
noncomputable def kuhnTopColoringOfFiniteWitness {d q m : ℕ}
    (hq : 0 < q) (hm : d + 1 ≤ m)
    (v : Fin (d + 1) → Fin m → ℝ)
    (V ρ γ ε δ M : ℝ)
    (hV : 0 ≤ V) (hitem : ∀ a g, |v a g| ≤ V)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hρUpper : ((d + 1 : ℕ) : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (price : Pt d q → Fin m → ℝ)
    (hp : ∀ t g, |price t g| ≤ M)
    (A : Pt d q → BalancedAllocation (d + 1) m)
    (hscore : ∀ t,
      IsScoreMax v (simplexWeights ρ (kuhnFiniteGridWeight hq t))
        (price t) ε (A t).1)
    (hmargin :
      (((d + 1 - 1 : ℕ) : ℝ) *
          (ε * pricePrefixBound (d + 1) m M +
            ρ * (2 * (((m / (d + 1) : ℕ) : ℝ) + 1) * V)) + 4 * δ) <
        γ * (1 / (((d + 1 : ℕ) : ℝ)) - ρ) -
          ρ * (2 * (((m / (d + 1) : ℕ) : ℝ) + 2) * V)) :
    SpernerColoring d q where
  color t :=
    finiteShiftedLabel (Nat.succ_pos d) hm v ρ γ δ
      (kuhnFiniteGridWeight hq t) (A t)
  proper := by
    intro t i hi
    change finiteShiftedLabel (Nat.succ_pos d) hm v ρ γ δ
      (kuhnFiniteGridWeight hq t) (A t) = i at hi
    have hs := finiteShiftedLabel_support_item
      (Nat.succ_pos d) hm v V ρ γ ε δ hV hitem hρ hγ hρUpper
      hε hδ (A t) (kuhnFiniteGridWeight hq t) (price t) M hM
      (hp t) (hscore t) hmargin
    have hpos : 0 < t.1
        (finiteShiftedLabel (Nat.succ_pos d) hm v ρ γ δ
          (kuhnFiniteGridWeight hq t) (A t)) := by
      by_contra hn
      have hz : t.1
          (finiteShiftedLabel (Nat.succ_pos d) hm v ρ γ δ
            (kuhnFiniteGridWeight hq t) (A t)) = 0 :=
        Nat.eq_zero_of_not_pos hn
      apply hs
      change ((t.1
        (finiteShiftedLabel (Nat.succ_pos d) hm v ρ γ δ
          (kuhnFiniteGridWeight hq t) (A t)) : ℝ) / (q : ℝ)) = 0
      rw [hz]
      simp
    simpa only [hi] using hpos

end FairDivision.FE
