import FairDivision.Computation.Optimization.Flow.DirectedSupportGraph

/-!
# Independent support arcs are integral under integer balance

This adapts the cut argument in the accepted public Formalpedia proof of
`VanderbeiLP.Networks.integrality_theorem` to an arc-identity multigraph and
rational flow values. The published theorem uses endpoint-pair arcs and real
flows. FE needs distinct parallel arcs and rational finite LP duality.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A walk in the undirected support graph is a linear combination of its
arc columns, equal to the incidence difference of its endpoints. -/
theorem directedSupportGraph_walk_comb {V E : Type*} [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (T : Finset E)
    {u v : V} (p : (directedSupportGraph tail head T).Walk u v) :
    ∃ g : E → ℚ, ∀ k : V,
      (∑ e ∈ T, g e * directedIncidenceRat tail head k e) =
        (if k = u then (1 : ℚ) else 0) -
        (if k = v then (1 : ℚ) else 0) := by
  induction p with
  | nil =>
      exact ⟨fun _ => 0, fun k => by simp⟩
  | @cons u w v hadj p ih =>
      obtain ⟨g, hg⟩ := ih
      have hadj' := hadj
      rw [directedSupportGraph, SimpleGraph.fromRel_adj] at hadj'
      rcases hadj'.2 with ⟨e, he, htu, hhw⟩ | ⟨e, he, htw, hhu⟩
      · refine ⟨fun e' => g e' + if e' = e then 1 else 0, fun k => ?_⟩
        have hdelta :
            (∑ e' ∈ T, (if e' = e then (1 : ℚ) else 0) *
              directedIncidenceRat tail head k e') =
              directedIncidenceRat tail head k e := by
          simp [he]
        have hsum :
            (∑ e' ∈ T, (g e' + if e' = e then (1 : ℚ) else 0) *
              directedIncidenceRat tail head k e') =
            (∑ e' ∈ T, g e' * directedIncidenceRat tail head k e') +
              directedIncidenceRat tail head k e := by
          simp only [add_mul, Finset.sum_add_distrib]
          rw [hdelta]
        rw [hsum, hg k]
        simp only [directedIncidenceRat, htu, hhw]
        ring
      · refine ⟨fun e' => g e' - if e' = e then 1 else 0, fun k => ?_⟩
        have hdelta :
            (∑ e' ∈ T, (if e' = e then (1 : ℚ) else 0) *
              directedIncidenceRat tail head k e') =
              directedIncidenceRat tail head k e := by
          simp [he]
        have hsum :
            (∑ e' ∈ T, (g e' - if e' = e then (1 : ℚ) else 0) *
              directedIncidenceRat tail head k e') =
            (∑ e' ∈ T, g e' * directedIncidenceRat tail head k e') -
              directedIncidenceRat tail head k e := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          rw [hdelta]
        rw [hsum, hg k]
        simp only [directedIncidenceRat, htw, hhu]
        ring

/-- A zero combination of independent support columns has every support
coefficient zero. -/
theorem directedIncidenceRat_indep_zero {V E : Type*}
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (T : Finset E)
    (hind : LinearIndependent ℚ
      (fun a : T => fun k : V => directedIncidenceRat tail head k a.1))
    (g : E → ℚ)
    (hg : ∀ k : V,
      (∑ e ∈ T, g e * directedIncidenceRat tail head k e) = 0) :
    ∀ e ∈ T, g e = 0 := by
  rw [Fintype.linearIndependent_iff] at hind
  intro e he
  refine hind (fun a : T => g a.1) ?_ ⟨e, he⟩
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
  simpa only [← T.sum_coe_sort] using hg k

/-- Removing an arc from an independent support leaves no undirected walk
between that arc's endpoints. Parallel arcs are covered: a remaining
parallel arc would immediately contradict independence. -/
theorem directedIncidenceRat_indep_not_reachable {V E : Type*}
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (T : Finset E)
    (hind : LinearIndependent ℚ
      (fun a : T => fun k : V => directedIncidenceRat tail head k a.1))
    (a : E) (ha : a ∈ T) :
    ¬ (directedSupportGraph tail head (T.erase a)).Reachable
      (tail a) (head a) := by
  rintro ⟨p⟩
  obtain ⟨g, hg⟩ :=
    directedSupportGraph_walk_comb tail head (T.erase a) p
  have key := directedIncidenceRat_indep_zero tail head T hind
    (fun e => if e = a then (-1 : ℚ) else g e) ?_ a ha
  · simpa using key
  · intro k
    rw [← Finset.add_sum_erase T _ ha]
    have hrest :
        (∑ e ∈ T.erase a,
          (if e = a then (-1 : ℚ) else g e) *
            directedIncidenceRat tail head k e) =
        ∑ e ∈ T.erase a,
          g e * directedIncidenceRat tail head k e := by
      exact Finset.sum_congr rfl (fun e he => by
        rw [if_neg (Finset.ne_of_mem_erase he)])
    rw [hrest, hg k]
    simp only [if_true, directedIncidenceRat]
    ring

/-- Every arc in an independent support is nonloop. A loop has a zero
incidence column. -/
theorem directedIncidenceRat_indep_nonloop {V E : Type*}
    [DecidableEq V]
    (tail head : E → V) (T : Finset E)
    (hind : LinearIndependent ℚ
      (fun a : T => fun k : V => directedIncidenceRat tail head k a.1))
    (e : E) (he : e ∈ T) : tail e ≠ head e := by
  intro hloop
  have hzero :
      (fun k : V => directedIncidenceRat tail head k e) = 0 := by
    funext k
    simp [directedIncidenceRat, hloop]
  exact (LinearIndependent.ne_zero ⟨e, he⟩ hind) hzero

/-- A rational flow with integer vertex balances and independent nonzero
support has integer amounts on every arc. This is the multigraph form of
the accepted public basic-feasible-flow integrality argument. -/
theorem directedIncidenceRat_integral_of_independent_support {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (f : E → ℚ) (b : V → ℤ)
    (T : Finset E)
    (hind : LinearIndependent ℚ
      (fun a : T => fun k : V => directedIncidenceRat tail head k a.1))
    (hoff : ∀ e : E, e ∉ T → f e = 0)
    (hbalance : ∀ v : V,
      (∑ e : E, directedIncidenceRat tail head v e * f e) = (b v : ℚ)) :
    ∀ e : E, ∃ z : ℤ, f e = (z : ℚ) := by
  apply directedIncidenceRat_integral_of_single_crossing_cuts
    tail head f b hbalance
  intro e hnonzero
  have he : e ∈ T := by
    by_contra hnot
    exact hnonzero (hoff e hnot)
  have hnonloop : ∀ e' ∈ T.erase e, tail e' ≠ head e' := by
    intro e' he'
    exact directedIncidenceRat_indep_nonloop tail head T hind e'
      (Finset.mem_of_mem_erase he')
  obtain ⟨S, ht, hh, hclosed⟩ :=
    directedSupportGraph_cut_of_not_reachable tail head T e hnonloop
      (directedIncidenceRat_indep_not_reachable tail head T hind e he)
  refine ⟨S, ht, hh, ?_⟩
  intro e' hne
  by_cases he' : e' ∈ T
  · exact Or.inr (hclosed e' (Finset.mem_erase.mpr ⟨hne, he'⟩))
  · exact Or.inl (hoff e' he')

end FairDivision.Optimization
