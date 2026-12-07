import FairDivision.Finite.ExactFairness.SupportedTransportationBalancedBase
import FairDivision.Finite.ExactFairness.SupportedTransportationPathProgress

/-!
# Quantitative correction to supported doubly stochasticity

Starting with unit columns and an allowed diagonal, repeatedly send
surplus row mass to a reachable deficit row along a simple positive
path. The positive off-diagonal/imbalance support measure makes this a
finite induction. Exact surplus loss telescopes the L¹ bound.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A supported nonnegative unit-column matrix can be made doubly
stochastic without leaving its support graph, at L¹ cost at most twice
the row count times its initial total row surplus. -/
theorem exists_supported_rowCorrection {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (hdiag : ∀ j, E j j)
    (Y : Fin n → Fin n → ℝ)
    (hY : IsColumnStochastic Y) (hSupport : SupportedOn E Y) :
    ∃ Z : Fin n → Fin n → ℝ,
      IsColumnStochastic Z ∧ SupportedOn E Z ∧
      (∀ i, rowMass Z i = 1) ∧
      (∑ a : Fin n, ∑ b : Fin n, |Z a b - Y a b|) ≤
        2 * n * (∑ i : Fin n, rowSurplus Y i) := by
  classical
  let P : ℕ → Prop := fun m =>
    ∀ K : Fin n → Fin n → ℝ,
      IsColumnStochastic K → SupportedOn E K →
      transportMeasure K = m →
      ∃ Z : Fin n → Fin n → ℝ,
        IsColumnStochastic Z ∧ SupportedOn E Z ∧
        (∀ i, rowMass Z i = 1) ∧
        (∑ a : Fin n, ∑ b : Fin n, |Z a b - K a b|) ≤
          2 * n * (∑ i : Fin n, rowSurplus K i)
  have hMain : ∀ m : ℕ, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro K hK hKsupport hm
      by_cases hsur : ∃ start : Fin n, 1 < rowMass K start
      · obtain ⟨start, hstart⟩ := hsur
        obtain ⟨sink, hreach, hsink⟩ :=
          exists_reachable_deficit_of_surplus K hK start hstart
        have hreach' : Relation.ReflTransGen (PositiveArc K)
            start sink := by
          simpa [positiveReachableSet] using hreach
        obtain ⟨w, hnodup, hlen⟩ :=
          exists_simple_positiveWalk_of_reachable K start sink hreach'
        have hneq : start ≠ sink := by
          intro h
          rw [← h] at hsink
          linarith
        have hne : w.tail ≠ [] := by
          intro h
          have heq : start = sink := by simpa [h] using w.ends
          exact hneq heq
        obtain ⟨δ, Z, hδ, hZ, hZsupport, hmeasure,
            hsurplus, hl1⟩ :=
          exists_critical_pathStep E K start sink w.tail
            hK hKsupport hdiag w.ends hnodup w.chain hne
            hstart hsink
        have hmZ : transportMeasure Z < m := by
          simpa [hm] using hmeasure
        obtain ⟨W, hW, hWsupport, hWrow, hWl1⟩ :=
          ih (transportMeasure Z) hmZ Z hZ hZsupport rfl
        have htri := matrixL1_triangle W Z K
        have hcost : 2 * (w.tail.length : ℝ) * δ ≤
            2 * (n : ℝ) * δ := by
          have hlen' : (w.tail.length : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Nat.le_of_lt hlen)
          nlinarith [mul_nonneg
            (show 0 ≤ (n : ℝ) - w.tail.length by linarith)
            (le_of_lt hδ)]
        refine ⟨W, hW, hWsupport, hWrow, ?_⟩
        have hsum := htri.trans (add_le_add hWl1 hl1)
        rw [hsurplus] at hsum
        nlinarith [hsum, hcost]
      · have hno : ∀ i, rowMass K i ≤ 1 := by
          intro i
          exact le_of_not_gt (fun hi => hsur ⟨i, hi⟩)
        refine ⟨K, hK, hKsupport,
          rowMass_eq_one_of_no_surplus K hK hno, ?_⟩
        simpa using mul_nonneg
          (by positivity : (0 : ℝ) ≤ 2 * n)
          (Finset.sum_nonneg
            (fun i _ => rowSurplus_nonneg K i))
  exact hMain (transportMeasure Y) Y hY hSupport rfl

end FairDivision.Finite
