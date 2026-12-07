import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathStep
import FairDivision.Finite.ExactFairness.SupportedTransportationCorrection
import Mathlib.Tactic

/-!
# Rational supported row correction

The manuscript's finite path balancing can be performed on rational
entries. The strong induction uses the same positive-edge and
unbalanced-row measure as the real proof. Each selected critical amount
is an explicit rational minimum; each update is an explicit rational
matrix formula.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- Rational column supply can be corrected to unit row masses while
retaining support and the same entrywise real distance bound. -/
theorem exists_supported_rowCorrectionRat {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (hdiag : ∀ j, E j j)
    (Y : Fin n → Fin n → ℚ)
    (hY : IsColumnStochasticRat Y)
    (hSupport : SupportedOnRat E Y) :
    ∃ Z : Fin n → Fin n → ℚ,
      IsColumnStochasticRat Z ∧ SupportedOnRat E Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      (∑ a : Fin n, ∑ b : Fin n,
        |(Z a b : ℝ) - (Y a b : ℝ)|) ≤
        2 * n *
          (∑ i : Fin n,
            rowSurplus (fun a g => (Y a g : ℝ)) i) := by
  classical
  let P : ℕ → Prop := fun m =>
    ∀ K : Fin n → Fin n → ℚ,
      IsColumnStochasticRat K → SupportedOnRat E K →
      transportMeasure (fun i g => (K i g : ℝ)) = m →
      ∃ Z : Fin n → Fin n → ℚ,
        IsColumnStochasticRat Z ∧ SupportedOnRat E Z ∧
        (∀ i, rowMassRat Z i = 1) ∧
        (∑ a : Fin n, ∑ b : Fin n,
          |(Z a b : ℝ) - (K a b : ℝ)|) ≤
          2 * n *
            (∑ i : Fin n,
              rowSurplus (fun a g => (K a g : ℝ)) i)
  have hMain : ∀ m : ℕ, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro K hK hKsupport hm
      let Kr : Fin n → Fin n → ℝ := fun i g => (K i g : ℝ)
      have hKr : IsColumnStochastic Kr :=
        isColumnStochasticRat_cast K hK
      by_cases hsur : ∃ start : Fin n, 1 < rowMassRat K start
      · obtain ⟨start, hstart⟩ := hsur
        have hstartReal : 1 < rowMass Kr start := by
          rw [← rowMassRat_cast]
          exact_mod_cast hstart
        obtain ⟨sink, hreach, hsinkReal⟩ :=
          exists_reachable_deficit_of_surplus Kr hKr
            start hstartReal
        have hreach' : Relation.ReflTransGen (PositiveArc Kr)
            start sink := by
          simpa [positiveReachableSet] using hreach
        obtain ⟨w, hnodup, hlen⟩ :=
          exists_simple_positiveWalk_of_reachable
            Kr start sink hreach'
        have hneq : start ≠ sink := by
          intro heq
          rw [← heq] at hsinkReal
          linarith
        have hne : w.tail ≠ [] := by
          intro hnil
          have heq : start = sink := by
            simpa [hnil] using w.ends
          exact hneq heq
        have hchainRat : List.IsChain
            (fun i j => 0 < K i j) (start :: w.tail) := by
          apply w.chain.imp
          intro i j hij
          change (0 : ℝ) < (K i j : ℝ) at hij
          exact (Rat.cast_pos (K := ℝ)).1 hij
        have hsink : rowMassRat K sink < 1 := by
          have hc : (rowMassRat K sink : ℝ) < ((1 : ℚ) : ℝ) := by
            simpa only [Rat.cast_one, rowMassRat_cast, Kr] using hsinkReal
          exact (Rat.cast_lt (K := ℝ)).1 hc
        let δ := criticalPathAmountRat K start sink w.tail
        let Z := moveAlongSimplePathRat K start w.tail δ
        obtain ⟨hδ, hZ, hZsupport, hmeasure,
            hsurplus, hl1⟩ :=
          criticalPathStepRat_spec E K start sink w.tail
            hK hKsupport hdiag w.ends hnodup
            hchainRat hne hstart hsink
        have hmZ : transportMeasure
            (fun i g => (Z i g : ℝ)) < m := by
          simpa [hm] using hmeasure
        obtain ⟨W, hW, hWsupport, hWrow, hWl1⟩ :=
          ih (transportMeasure (fun i g => (Z i g : ℝ)))
            hmZ Z hZ hZsupport rfl
        have htri := matrixL1_triangle
          (fun i g => (W i g : ℝ))
          (fun i g => (Z i g : ℝ))
          Kr
        have hcost : 2 * (w.tail.length : ℝ) * (δ : ℝ) ≤
            2 * (n : ℝ) * (δ : ℝ) := by
          have hlen' : (w.tail.length : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Nat.le_of_lt hlen)
          nlinarith [mul_nonneg
            (show 0 ≤ (n : ℝ) - w.tail.length by linarith)
            (le_of_lt (show (0 : ℝ) < δ by exact_mod_cast hδ))]
        refine ⟨W, hW, hWsupport, hWrow, ?_⟩
        have hsum := htri.trans (add_le_add hWl1 hl1)
        rw [hsurplus] at hsum
        nlinarith [hsum, hcost]
      · have hno : ∀ i, rowMassRat K i ≤ 1 := by
          intro i
          exact le_of_not_gt (fun hi => hsur ⟨i, hi⟩)
        have hnoReal : ∀ i, rowMass Kr i ≤ 1 := by
          intro i
          rw [← rowMassRat_cast]
          exact_mod_cast hno i
        have hrowReal := rowMass_eq_one_of_no_surplus
          Kr hKr hnoReal
        have hrow : ∀ i, rowMassRat K i = 1 := by
          intro i
          have hi := hrowReal i
          rw [← rowMassRat_cast] at hi
          exact_mod_cast hi
        refine ⟨K, hK, hKsupport, hrow, ?_⟩
        simpa using mul_nonneg
          (by positivity : (0 : ℝ) ≤ 2 * n)
          (Finset.sum_nonneg
            (fun i _ => rowSurplus_nonneg Kr i))
  exact hMain
    (transportMeasure (fun i g => (Y i g : ℝ)))
    Y hY hSupport rfl

end RationalPathMove
end FairDivision.FE.Hardness
