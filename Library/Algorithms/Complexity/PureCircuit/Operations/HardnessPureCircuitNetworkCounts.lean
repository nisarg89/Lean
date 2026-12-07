import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitNetworkBridge
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSortingSpec
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Value multiplicities through ideal comparator networks

Each min/max comparator either leaves all wires fixed or swaps its two
wires. This proves count preservation for the fixed network without a new
sorting implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

private theorem count_comp_perm {K : ℕ} (x : Fin K → PureValue)
    (σ : Equiv.Perm (Fin K)) (v : PureValue) :
    (Finset.univ.filter (fun k : Fin K => (x ∘ σ) k = v)).card =
    (Finset.univ.filter (fun k : Fin K => x k = v)).card := by
  classical
  apply Finset.card_equiv σ
  intro k
  simp [Function.comp_def]

/-- One ideal comparator preserves every value count. -/
theorem ComparatorStep.idealStep_count {K : ℕ}
    (g : ComparatorStep K) (x : Fin K → PureValue) (v : PureValue) :
    (Finset.univ.filter (fun k : Fin K => g.idealStep x k = v)).card =
    (Finset.univ.filter (fun k : Fin K => x k = v)).card := by
  classical
  by_cases h : x g.low ≤ x g.high
  · have heq : g.idealStep x = x := by
      funext k
      rw [g.idealStep_eq_minMax]
      by_cases hlo : k = g.low
      · subst k
        simp [min_eq_left h]
      by_cases hhi : k = g.high
      · subst k
        simp [hlo, max_eq_right h]
      simp [hlo, hhi]
    simp [heq]
  · push_neg at h
    have hrev : x g.high ≤ x g.low := h.le
    have heq : g.idealStep x = x ∘ Equiv.swap g.low g.high := by
      funext k
      rw [g.idealStep_eq_minMax]
      by_cases hlo : k = g.low
      · subst k
        simp [min_eq_right hrev, Equiv.swap_apply_left]
      by_cases hhi : k = g.high
      · subst k
        simp [hlo, max_eq_left hrev, Equiv.swap_apply_right]
      simp [hlo, hhi, Equiv.swap_apply_of_ne_of_ne hlo hhi]
    rw [heq]
    exact count_comp_perm x (Equiv.swap g.low g.high) v

/-- A fixed ideal comparator network preserves the number of zeros, ones,
and garbage values. -/
theorem idealNetwork_count {K : ℕ}
    (gs : List (ComparatorStep K)) (x : Fin K → PureValue)
    (v : PureValue) :
    (Finset.univ.filter (fun k : Fin K => idealNetwork gs x k = v)).card =
    (Finset.univ.filter (fun k : Fin K => x k = v)).card := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      calc
        (Finset.univ.filter (fun k : Fin K =>
          idealNetwork (g :: gs) x k = v)).card =
            (Finset.univ.filter (fun k : Fin K =>
              idealNetwork gs (g.idealStep x) k = v)).card := rfl
        _ = (Finset.univ.filter (fun k : Fin K =>
              g.idealStep x k = v)).card := ih (g.idealStep x)
        _ = (Finset.univ.filter (fun k : Fin K => x k = v)).card :=
          g.idealStep_count x v

/-- Any fixed comparator network that sorts the ideal three-valued inputs
has the paper's exact zero-prefix and one-suffix guarantees. -/
theorem idealNetwork_pure_prefix_suffix {K : ℕ}
    (gs : List (ComparatorStep K)) (x : Fin K → PureValue)
    (hmono : Monotone (idealNetwork gs x)) :
    (∀ j : Fin K,
      j.val < (Finset.univ.filter
        (fun q : Fin K => x q = .zero)).card →
      idealNetwork gs x j = .zero) ∧
    (∀ j : Fin K,
      K - (Finset.univ.filter
        (fun q : Fin K => x q = .one)).card ≤ j.val →
      idealNetwork gs x j = .one) := by
  constructor
  · intro j hj
    apply pureSort_zero_prefix _ hmono j
    rwa [idealNetwork_count gs x .zero]
  · intro j hj
    apply pureSort_one_suffix _ hmono j
    rwa [idealNetwork_count gs x .one]

/-- The actual robust comparator run inherits the paper's pure prefix and
suffix from a sorting ideal network. This is DFHM's Sorting Lemma in the
form consumed by the Selection Lemma. -/
theorem ComparatorRun.actual_pure_prefix_suffix {K : ℕ}
    {gs : List (ComparatorStep K)}
    {values sorted : Fin K → PureValue}
    (run : ComparatorRun gs values sorted)
    (hmono : Monotone (idealNetwork gs values)) :
    (∀ j : Fin K,
      j.val < (Finset.univ.filter
        (fun q : Fin K => values q = .zero)).card →
      sorted j = .zero) ∧
    (∀ j : Fin K,
      K - (Finset.univ.filter
        (fun q : Fin K => values q = .one)).card ≤ j.val →
      sorted j = .one) := by
  have hagree : ∀ j : Fin K,
      PureAgreement (idealNetwork gs values j) (sorted j) :=
    run.pureAgreement values (by
      intro j
      exact ⟨id, id⟩)
  obtain ⟨hprefix, hsuffix⟩ :=
    idealNetwork_pure_prefix_suffix gs values hmono
  constructor
  · intro j hj
    exact (hagree j).1 (hprefix j hj)
  · intro j hj
    exact (hagree j).2 (hsuffix j hj)

end FairDivision.FE.Hardness
