import FixedPointTheorems.kakutani
import FairDivision.Computation.Topology.FinitePriceBoxBrouwer

/-!
# Kakutani's theorem on a finite nonnegative price box

The upstream theorem applies to any nonempty compact convex subset of a
finite-dimensional real normed space. The pseudo-market price space is the
finite product `[0, cap]^n`; this adapter supplies its elementary geometry.
No economic demand-correspondence premise is discharged here.
-/

set_option autoImplicit false

namespace FairDivision.Topology

/-- The finite nonnegative price box is convex. -/
theorem finitePriceBox_convex (n : ℕ) (cap : ℝ) :
    Convex ℝ (finitePriceBox n cap) := by
  unfold finitePriceBox
  exact convex_pi (fun _ _ => convex_Icc (0 : ℝ) cap)

/-- The finite nonnegative price box is compact. -/
theorem finitePriceBox_isCompact (n : ℕ) (cap : ℝ) :
    IsCompact (finitePriceBox n cap) := by
  unfold finitePriceBox
  exact isCompact_univ_pi (s := fun _ : Fin n => Set.Icc (0 : ℝ) cap)
    (fun _ => isCompact_Icc)

/-- A nonnegative ceiling makes the price box nonempty, including in zero
dimensions. -/
theorem finitePriceBox_nonempty (n : ℕ) (cap : ℝ) (hcap : 0 ≤ cap) :
    (finitePriceBox n cap).Nonempty := by
  refine ⟨0, ?_⟩
  intro i _
  exact ⟨le_refl _, hcap⟩

/-- Kakutani's theorem specialized to the bounded price vectors used in the
finite pseudo-market equilibrium proof. -/
theorem finitePriceBox_kakutani (n : ℕ) (cap : ℝ) (hcap : 0 ≤ cap)
    (F : finitePriceBox n cap → Set (Fin n → ℝ))
    (hgraph : closedGraph F)
    (hval : ∀ p, F p ⊆ finitePriceBox n cap ∧
      Convex ℝ (F p) ∧ (F p).Nonempty) :
    ∃ p : finitePriceBox n cap, p.1 ∈ F p :=
  kakutani_fixed_point (finitePriceBox n cap)
    (finitePriceBox_convex n cap) (finitePriceBox_isCompact n cap)
    (finitePriceBox_nonempty n cap hcap) F hgraph hval

end FairDivision.Topology
