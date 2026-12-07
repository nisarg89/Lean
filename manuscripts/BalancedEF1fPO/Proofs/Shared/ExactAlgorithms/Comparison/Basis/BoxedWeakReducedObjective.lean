import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedWeakReducedCramerCorrect

/-!
# Positive boxed margin from small-order Cramer bases

The existing no-ray theorem supplies an objective-preserving full basis.
The reduced Cramer equality places that basis in the new feasible list.
`List.argmax` therefore returns a point with at least the supplied margin.
This changes the implementation of each basis solve, not the LP or its
mathematical acceptance criterion.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- An independent feasible boxed basis appears in the reduced list. -/
theorem boxedReducedFeasibleList_mem_of_basis {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c))))
    (z : S → ℚ)
    (hcard : S.card = r + c)
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (boxedWeakFinMatrix A) S).col)
    (hnonneg : ∀ j, 0 ≤ z j)
    (heq : (standardRestrictedMatrix (boxedWeakFinMatrix A) S).mulVec z =
      boxedWeakFinRhs A b lo hi) :
    standardExtendZero S z ∈ boxedReducedFeasibleList A b lo hi := by
  have hcand : boxedReducedBasisCandidate A b lo hi S hcard = z :=
    boxedReducedBasisCandidate_eq_of_solution
      A b lo hi S hcard hLI z heq
  have hacc : boxedReducedBasisAccepted A b lo hi S = true :=
    (boxedReducedBasisAccepted_iff A b lo hi S).mpr
      ⟨hcard, by simpa [hcand] using hnonneg,
        by simpa [hcand] using heq⟩
  have hlist : toColex S ∈
      standardBasisCandidateList (r + c) (c + (r + c)) := by
    simp [standardBasisCandidateList_eq_selected, Finset.mem_sort, hcard]
  have hcandidate : boxedReducedBasisCandidate? A b lo hi S =
      some (standardExtendZero S z) := by
    simp [boxedReducedBasisCandidate?, hcard, hacc, hcand]
  apply List.mem_filterMap.mpr
  exact ⟨toColex S, hlist, by simpa using hcandidate⟩

/-- On the boxed no-ray system, the argmax of the small-order candidates
weakly dominates any supplied feasible point in the selected objective. -/
theorem boxedReducedArgmax_ge_of_feasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (margin : Fin c)
    (y : Fin (c + (r + c)) → ℚ)
    (hy : StandardFeasible (boxedWeakFinMatrix A)
      (boxedWeakFinRhs A b lo hi) y) :
    ∃ x : Fin (c + (r + c)) → ℚ,
      (boxedReducedFeasibleList A b lo hi).argmax
        (standardObjective (boxedWeakMarginCost margin)) = some x ∧
      StandardFeasible (boxedWeakFinMatrix A)
        (boxedWeakFinRhs A b lo hi) x ∧
      standardObjective (boxedWeakMarginCost margin) y ≤
        standardObjective (boxedWeakMarginCost margin) x := by
  classical
  obtain ⟨S, z, hcard, hLI, hnonneg, heq, hobj⟩ :=
    exists_full_basis_objective_ge_of_no_ray
      (boxedWeakFinMatrix A) (boxedWeakFinRhs A b lo hi)
      (boxedWeakMarginCost margin) (boxedWeakFin_span A)
      y hy (boxedWeakFin_no_nonnegative_null A)
  have hmember := boxedReducedFeasibleList_mem_of_basis
    A b lo hi S z hcard hLI hnonneg heq
  have hnonempty : boxedReducedFeasibleList A b lo hi ≠ [] :=
    List.ne_nil_of_mem hmember
  cases hsearch : (boxedReducedFeasibleList A b lo hi).argmax
      (standardObjective (boxedWeakMarginCost margin)) with
  | none =>
      have hempty : boxedReducedFeasibleList A b lo hi = [] :=
        (List.argmax_eq_none
          (f := standardObjective (boxedWeakMarginCost margin))
          (l := boxedReducedFeasibleList A b lo hi)).mp hsearch
      exact (hnonempty hempty).elim
  | some x =>
      have hxmem : x ∈
          (boxedReducedFeasibleList A b lo hi).argmax
            (standardObjective (boxedWeakMarginCost margin)) := by
        simp [hsearch]
      have hmax :
          standardObjective (boxedWeakMarginCost margin)
              (standardExtendZero S z) ≤
            standardObjective (boxedWeakMarginCost margin) x :=
        List.le_of_mem_argmax hmember hxmem
      have hx : x ∈ boxedReducedFeasibleList A b lo hi :=
        List.argmax_mem hsearch
      exact ⟨x, rfl,
        boxedReducedFeasibleList_sound A b lo hi x hx,
        le_trans hobj hmax⟩

/-- A returned positive-margin point solves the original boxed weak
system. -/
theorem boxedReducedPositiveMarginSearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (margin : Fin c) (hlo : lo margin = 0)
    (x : Fin c → ℚ)
    (hx : boxedReducedPositiveMarginSearch A b lo hi margin = some x) :
    BoxedWeakFeasible A b lo hi x ∧ 0 < x margin := by
  unfold boxedReducedPositiveMarginSearch at hx
  cases hbest : (boxedReducedFeasibleList A b lo hi).argmax
      (standardObjective (boxedWeakMarginCost margin)) with
  | none => simp [hbest] at hx
  | some z =>
      by_cases hpos : 0 < standardObjective (boxedWeakMarginCost margin) z
      · have hxz : boxedWeakSlackDecode lo
            (z ∘ (boxedWeakColumnFinEquiv r c).symm) = x := by
          simpa [hbest, hpos] using hx
        subst x
        have hzmem : z ∈ boxedReducedFeasibleList A b lo hi :=
          List.argmax_mem hbest
        have hz := boxedReducedFeasibleList_sound A b lo hi z hzmem
        have hboxed := (boxedWeakFin_feasible_iff A b lo hi z).mp hz
        refine ⟨boxedWeakSlackDecode_feasible A b lo hi _ hboxed, ?_⟩
        rw [boxedWeakMarginCost_objective] at hpos
        simpa [boxedWeakSlackDecode, hlo] using hpos
      · simp [hbest, hpos] at hx

/-- A boxed feasible rational point with positive selected margin is found
by the reduced Cramer scan. -/
theorem boxedReducedPositiveMarginSearch_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (margin : Fin c) (hlo : lo margin = 0)
    (x : Fin c → ℚ)
    (hx : BoxedWeakFeasible A b lo hi x)
    (hpositive : 0 < x margin) :
    ∃ y : Fin c → ℚ,
      boxedReducedPositiveMarginSearch A b lo hi margin = some y ∧
      BoxedWeakFeasible A b lo hi y ∧ 0 < y margin := by
  let z₀ := boxedWeakSlackEncode A b lo hi x
  let z : Fin (c + (r + c)) → ℚ :=
    z₀ ∘ boxedWeakColumnFinEquiv r c
  have hz₀ := boxedWeakSlackEncode_feasible A b lo hi x hx
  have hz : StandardFeasible (boxedWeakFinMatrix A)
      (boxedWeakFinRhs A b lo hi) z :=
    (boxedWeakFin_feasible_iff A b lo hi z).mpr (by
      simpa [z, z₀, Function.comp_def] using hz₀)
  have hzpositive : 0 < standardObjective (boxedWeakMarginCost margin) z := by
    rw [boxedWeakMarginCost_objective]
    simpa [z, z₀, boxedWeakSlackEncode, hlo] using hpositive
  obtain ⟨w, hbest, _, hge⟩ :=
    boxedReducedArgmax_ge_of_feasible A b lo hi margin z hz
  have hwpositive : 0 < standardObjective (boxedWeakMarginCost margin) w :=
    lt_of_lt_of_le hzpositive hge
  let y := boxedWeakSlackDecode lo
    (w ∘ (boxedWeakColumnFinEquiv r c).symm)
  have hysearch : boxedReducedPositiveMarginSearch A b lo hi margin =
      some y := by
    simp [boxedReducedPositiveMarginSearch, hbest, hwpositive, y]
  obtain ⟨hy, hypos⟩ := boxedReducedPositiveMarginSearch_sound
    A b lo hi margin hlo y hysearch
  exact ⟨y, hysearch, hy, hypos⟩

end FairDivision.FE
