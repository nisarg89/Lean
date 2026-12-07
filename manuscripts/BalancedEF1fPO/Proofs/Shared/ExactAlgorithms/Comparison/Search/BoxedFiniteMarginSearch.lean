import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedWeakBasisSearch
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakInequalityFiniteRows

/-!
# Exact positive-margin search on tagged finite row and variable types

The sorted constructive numbering of finite linearly ordered types passes
structured FE face rows and coordinates to the Fin-indexed bounded LP scan.
The result is a correct executable search, with the same exponential basis
cost as the underlying scanner.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Reindex a boxed weak LP and return a positive-margin point. -/
def boxedFinitePositiveMarginSearch {I J : Type*}
    [LinearOrder I] [Fintype I]
    [LinearOrder J] [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ)
    (lo hi : J → ℚ) (margin : J) : Option (J → ℚ) :=
  (boxedWeakPositiveMarginSearch (weakFiniteMatrix A) (weakRowRhs b)
    (lo ∘ weakColumnEquiv J) (hi ∘ weakColumnEquiv J)
    ((weakColumnEquiv J).symm margin)).map fun x =>
      x ∘ (weakColumnEquiv J).symm

/-- Soundness of the structured positive-margin search. -/
theorem boxedFinitePositiveMarginSearch_sound {I J : Type*}
    [LinearOrder I] [Fintype I]
    [LinearOrder J] [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ)
    (lo hi : J → ℚ) (margin : J) (hlo : lo margin = 0)
    (x : J → ℚ)
    (hx : boxedFinitePositiveMarginSearch A b lo hi margin = some x) :
    (∀ i : I, b i ≤ ∑ j : J, A i j * x j) ∧
    (∀ j : J, lo j ≤ x j ∧ x j ≤ hi j) ∧
    0 < x margin := by
  unfold boxedFinitePositiveMarginSearch at hx
  cases hsearch : boxedWeakPositiveMarginSearch
    (weakFiniteMatrix A) (weakRowRhs b)
    (lo ∘ weakColumnEquiv J) (hi ∘ weakColumnEquiv J)
    ((weakColumnEquiv J).symm margin) with
  | none => simp [hsearch] at hx
  | some y =>
      have hxy : y ∘ (weakColumnEquiv J).symm = x := by
        simpa [hsearch] using hx
      rw [← hxy]
      have hresult :=
        boxedWeakPositiveMarginSearch_sound
          (weakFiniteMatrix A) (weakRowRhs b)
          (lo ∘ weakColumnEquiv J) (hi ∘ weakColumnEquiv J)
          ((weakColumnEquiv J).symm margin)
          (by simpa using hlo) y hsearch
      have hweak := hresult.1.1
      have hbox := hresult.1.2
      have hpos := hresult.2
      refine ⟨?_, ?_, ?_⟩
      · intro i
        obtain ⟨k, rfl⟩ := (weakRowEquiv I).surjective i
        have hsum :
            (∑ l : Fin (Fintype.card J),
              A (weakRowEquiv I k) (weakColumnEquiv J l) * y l) =
            ∑ j : J, A (weakRowEquiv I k) j *
              y ((weakColumnEquiv J).symm j) := by
          simpa using
            (Equiv.sum_comp (weakColumnEquiv J)
              (fun j : J => A (weakRowEquiv I k) j *
                y ((weakColumnEquiv J).symm j)))
        change b (weakRowEquiv I k) ≤
          ∑ j : J, A (weakRowEquiv I k) j *
            y ((weakColumnEquiv J).symm j)
        rw [← hsum]
        exact hweak k
      · intro j
        simpa using hbox ((weakColumnEquiv J).symm j)
      · simpa using hpos

/-- Completeness of the structured positive-margin search. -/
theorem boxedFinitePositiveMarginSearch_complete {I J : Type*}
    [LinearOrder I] [Fintype I]
    [LinearOrder J] [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ)
    (lo hi : J → ℚ) (margin : J) (hlo : lo margin = 0)
    (x : J → ℚ)
    (hweak : ∀ i : I, b i ≤ ∑ j : J, A i j * x j)
    (hbox : ∀ j : J, lo j ≤ x j ∧ x j ≤ hi j)
    (hpositive : 0 < x margin) :
    ∃ y : J → ℚ,
      boxedFinitePositiveMarginSearch A b lo hi margin = some y ∧
      (∀ i : I, b i ≤ ∑ j : J, A i j * y j) ∧
      (∀ j : J, lo j ≤ y j ∧ y j ≤ hi j) ∧
      0 < y margin := by
  let xf : Fin (Fintype.card J) → ℚ := x ∘ weakColumnEquiv J
  have hxfweak : WeakFeasible (weakFiniteMatrix A) (weakRowRhs b) xf := by
    intro k
    have hsum :
        (∑ l : Fin (Fintype.card J),
          A (weakRowEquiv I k) (weakColumnEquiv J l) * xf l) =
        ∑ j : J, A (weakRowEquiv I k) j * x j := by
      simpa [xf, Function.comp_def] using
        (Equiv.sum_comp (weakColumnEquiv J)
          (fun j : J => A (weakRowEquiv I k) j * x j))
    change b (weakRowEquiv I k) ≤
      ∑ l : Fin (Fintype.card J),
        A (weakRowEquiv I k) (weakColumnEquiv J l) * xf l
    rw [hsum]
    exact hweak (weakRowEquiv I k)
  have hxfbox : ∀ l : Fin (Fintype.card J),
      (lo ∘ weakColumnEquiv J) l ≤ xf l ∧
      xf l ≤ (hi ∘ weakColumnEquiv J) l :=
    fun l => hbox (weakColumnEquiv J l)
  have hxfpositive : 0 < xf ((weakColumnEquiv J).symm margin) := by
    simpa [xf] using hpositive
  obtain ⟨yf, hsearch, _, _⟩ :=
    boxedWeakPositiveMarginSearch_complete
      (weakFiniteMatrix A) (weakRowRhs b)
      (lo ∘ weakColumnEquiv J) (hi ∘ weakColumnEquiv J)
      ((weakColumnEquiv J).symm margin)
      (by simpa using hlo) xf ⟨hxfweak, hxfbox⟩ hxfpositive
  let y : J → ℚ := yf ∘ (weakColumnEquiv J).symm
  have hysearch : boxedFinitePositiveMarginSearch A b lo hi margin = some y := by
    simp [boxedFinitePositiveMarginSearch, hsearch, y]
  obtain ⟨hyweak, hybox, hypositive⟩ :=
    boxedFinitePositiveMarginSearch_sound A b lo hi margin hlo y hysearch
  exact ⟨y, hysearch, hyweak, hybox, hypositive⟩

end FairDivision.FE
