import SantaClaus.Algorithm.Submodular.Activation
import SantaClaus.Algorithm.TrailBalance

/-! Overloaded free endpoints can be dropped at small total marginal cost. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def surviving {s : SMExchangeInput} (a : ProcessState s) : List (RecordedPath s) :=
  a.recorded.filter (fun p => ¬ ∃ g, p.path.freeEnd g ∧ s.kappa < a.load g)

private def overloaded {s : SMExchangeInput} (a : ProcessState s) : Finset (Good s) :=
  Finset.univ.filter (fun g => s.kappa < a.load g)

private theorem finished_risk_nonneg {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) (g : Good s) : 0 ≤ a.state.risk g := by
  apply List.sum_nonneg
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  split
  · exact (a.valid.2.2.2 p hp).2.2
  · exact le_rfl

private theorem finished_phiGood {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) (g : Good s) :
    phiGood D a.state g = (2 : ℚ) ^ a.state.load g *
      ((if s.projection.M g = none then 0 else 1) + 2 / sigma * a.state.risk g) := by
  simp [phiGood, a.remaining_zero]

private theorem finished_phiGood_nonneg {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) (g : Good s) : 0 ≤ phiGood D a.state g := by
  rw [finished_phiGood a g]
  apply mul_nonneg (by positivity)
  apply add_nonneg (by split <;> norm_num)
  exact mul_nonneg (by norm_num [sigma]) (finished_risk_nonneg a g)

private theorem finished_total_phiGood {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) :
    (∑ g, phiGood D a.state g) < (1 / 4 : ℚ) * (2 : ℚ) ^ s.kappa :=
  (div_lt_iff₀ (by positivity)).mp a.potential

-- uses: phiGood
theorem overloaded_is_free {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) (g : Good s) (hg : s.kappa < a.state.load g) :
    s.projection.M g = none := by
  by_contra hn
  have hpow : (2 : ℚ) ^ s.kappa ≤ (2 : ℚ) ^ a.state.load g :=
    pow_le_pow_right₀ (by norm_num) hg.le
  have hprod : (2 : ℚ) ^ a.state.load g ≤ phiGood D a.state g := by
    rw [finished_phiGood a g, ite_eq_right hn]
    exact le_mul_of_one_le_right (by positivity) (by
      have hr := finished_risk_nonneg a g
      nlinarith only [mul_nonneg (show (0 : ℚ) ≤ 2 / sigma by norm_num [sigma]) hr])
  have hle := (hpow.trans hprod).trans (Finset.single_le_sum
    (fun k _ => finished_phiGood_nonneg a k) (Finset.mem_univ g))
  linarith only [finished_total_phiGood a, hle, show (0 : ℚ) < (2 : ℚ) ^ s.kappa by positivity]

-- uses: phiGood
theorem overloaded_risk_bound {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) :
    (∑ g ∈ overloaded a.state, a.state.risk g) < sigma / 8 := by
  have hSum : (2 : ℚ) ^ s.kappa * ((2 / sigma) * (∑ g ∈ overloaded a.state, a.state.risk g)) ≤
      ∑ g, phiGood D a.state g := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum (fun g hg => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _ => finished_phiGood_nonneg a g))
    have hload := (Finset.mem_filter.mp hg).2
    have hFree := overloaded_is_free a g hload
    rw [finished_phiGood a g, ite_eq_left hFree, zero_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hload.le)
      (mul_nonneg (by norm_num [sigma]) (finished_risk_nonneg a g))
  have hBound := hSum.trans_lt (finished_total_phiGood a)
  rw [mul_comm (1 / 4 : ℚ)] at hBound
  have hSmall : 2 / sigma * (∑ g ∈ overloaded a.state, a.state.risk g) < 1 / 4 := by
    exact lt_of_not_ge fun hz => hBound.not_ge (mul_le_mul_of_nonneg_left hz (by positivity))
  norm_num [sigma] at hSmall ⊢
  linarith

private theorem routed_free_last {s : ExchangeInput} {i : Fin s.I.n} {gs : List (Fin s.I.m)}
    {e : Option (Fin s.I.n)} (h : routed s i gs e) {g : Fin s.I.m}
    (hg : g ∈ gs) (hf : s.M g = none) : gs.getLast? = some g := by
  induction gs generalizing i with
  | nil => simp at hg
  | cons k ks ih =>
    rw [routed] at h
    cases hm : s.M k with
    | none =>
      rw [hm] at h
      have htail := h.1
      subst ks
      simp only [List.mem_singleton] at hg
      simp [hg]
    | some j =>
      rw [hm] at h
      have hg' : g ∈ ks := (List.mem_cons.mp hg).resolve_left (fun he => by
        subst k
        rw [hf] at hm
        contradiction)
      have hLast := ih (bigTrail.routed (e := e) h) hg'
      cases ks with
      | nil => simp at hg'
      | cons k' ks => simpa only [List.getLast?_cons_cons] using hLast

-- uses: smallTrail.routed
theorem surviving_load_le {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) (g : Good s) :
    trailLoad ((surviving a.state).map fun p => p.path.trail) g ≤ s.kappa := by
  by_cases hg : s.kappa < a.state.load g
  · have hm := overloaded_is_free a g hg
    have hNo (p : RecordedPath s) (hp : p ∈ surviving a.state) : g ∉ p.path.trail.2 := by
      obtain ⟨hrecorded, hkeep⟩ := List.mem_filter.mp hp
      have hn : ¬ ∃ k, p.path.freeEnd k ∧ s.kappa < a.state.load k := of_decide_eq_true hkeep
      have hPath := D.legal p.node p.path (a.valid.2.2.2 p hrecorded).2.1
      obtain ⟨j, hr, _⟩ := smallTrail.routed hPath
      exact fun hi => hn ⟨g, ⟨routed_free_last hr hi hm, hm⟩, hg⟩
    have hEmpty : (((surviving a.state).map fun p => p.path.trail).filter fun p => g ∈ p.2) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro trail hmem
      obtain ⟨hm, hg⟩ := List.mem_filter.mp hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hNo p hp (of_decide_eq_true hg)
    rw [trailLoad, hEmpty]
    exact Nat.zero_le _
  · have hSub : (surviving a.state).Sublist a.state.recorded := List.filter_sublist
    have hLe := ((hSub.map (fun p => p.path.trail)).filter (fun p => g ∈ p.2)).length_le
    exact hLe.trans (Nat.le_of_not_gt hg)

private def removed {s : SMExchangeInput} (a : ProcessState s) (p : RecordedPath s) : Prop :=
  ∃ g, p.path.freeEnd g ∧ s.kappa < a.load g

private theorem sum_filter_charge {s : SMExchangeInput} (L : List (RecordedPath s))
    (keep : RecordedPath s → Prop) [DecidablePred keep] :
    ((L.filter keep).map RecordedPath.charge).sum =
      (L.map fun p => if keep p then p.charge else 0).sum := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : keep p <;> simp [hp, ih]

-- uses: overloaded_risk_bound
theorem removed_charge_bound {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) :
    ((a.state.recorded.filter (removed a.state)).map RecordedPath.charge).sum < sigma / 8 := by
  rw [sum_filter_charge]
  refine lt_of_le_of_lt ?_ (overloaded_risk_bound a)
  calc
    _ ≤ (a.state.recorded.map fun p => ∑ g ∈ overloaded a.state,
        if p.path.freeEnd g then p.charge else 0).sum := by
      apply List.sum_le_sum
      intro p hp
      have hn (g : Good s) (_ : g ∈ overloaded a.state) :
          0 ≤ if p.path.freeEnd g then p.charge else 0 := by
        split
        · exact (a.valid.2.2.2 p hp).2.2
        · exact le_rfl
      by_cases he : removed a.state p
      · rw [ite_eq_left he]
        obtain ⟨g, hg, ho⟩ := he
        have hgo : g ∈ overloaded a.state := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩
        simpa only [ite_eq_left hg] using Finset.single_le_sum hn hgo
      · rw [ite_eq_right he]
        exact Finset.sum_nonneg hn
    _ = _ := by
      simp only [overloaded, Finset.sum_filter]
      rw [SlotInput.sum_over_list]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : s.kappa < a.state.load g <;> simp [hg, ProcessState.risk]

private theorem completed_node_charge {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) (u : FlowHistory s) (hu : u ∈ a.state.active)
    (i : Agent s) (hi : u.head? = some i) :
    sigma / 2 ≤
      s.valuation i ((((a.state.selected u).filter fun p => ¬ removed a.state p).map
        (fun p => p.path.first)).toFinset) := by
  let selected := a.state.selected u
  let good := fun p : RecordedPath s => p.path.first
  let survive := selected.filter (fun p => ¬ removed a.state p)
  let discard := selected.filter (removed a.state)
  let w := (s.valuation i).supportWeights (selected.map good)
  have hLabel (p : RecordedPath s) (hp : p ∈ selected) : p.path.trail.1 = i := by
    have hmem := List.mem_filter.mp hp
    have hnode : p.node = u := of_decide_eq_true hmem.2
    have hhead := D.labels p.node p.path (a.valid.2.2.2 p hmem.1).2.1
    rw [hnode, hi] at hhead
    exact (Option.some.inj hhead).symm
  have hWeight (p : RecordedPath s) (hp : p ∈ selected) : p.charge = w (good p) := by
    have hw := a.actual_support u p hp
    rw [hLabel p hp] at hw
    exact hw
  have hTotal : (selected.map RecordedPath.charge).sum = s.valuation i (a.state.setOfGoods u) := by
    rw [List.map_congr_left hWeight]
    change (List.map (w ∘ good) selected).sum = _
    rw [← List.map_map, ← List.sum_toFinset _ (a.first_fresh u)]
    exact (s.valuation i).sum_supportWeights_eq (selected.map good) (a.first_fresh u)
  have hSurvive : (survive.map RecordedPath.charge).sum ≤ s.valuation i ((survive.map good).toFinset) := by
    have hSub : (survive.map good).Sublist (selected.map good) := (List.filter_sublist).map good
    have hFresh := (a.first_fresh u).sublist hSub
    have hSlow (p : RecordedPath s) (hp : p ∈ survive) : p.charge = w (good p) :=
      hWeight p (List.mem_filter.mp hp).1
    rw [List.map_congr_left hSlow]
    change (List.map (w ∘ good) survive).sum ≤ _
    rw [← List.map_map, ← List.sum_toFinset _ hFresh]
    exact (s.valuation i).sum_supportWeights_le _ (a.first_fresh u) _
  have hPartition : (survive.map RecordedPath.charge).sum + (discard.map RecordedPath.charge).sum =
      (selected.map RecordedPath.charge).sum := by
    unfold survive discard
    rw [sum_filter_charge, sum_filter_charge, ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    by_cases hp : removed a.state p <;> simp [hp]
  have hDiscard : (discard.map RecordedPath.charge).sum ≤
      ((a.state.recorded.filter (removed a.state)).map RecordedPath.charge).sum := by
    have hFilter : discard = a.state.recorded.filter
        (fun p => removed a.state p ∧ p.node = u) := by
      simp only [discard, selected, ProcessState.selected, List.filter_filter]
      congr 1
    rw [hFilter, sum_filter_charge, sum_filter_charge]
    apply List.sum_le_sum
    intro p hp
    by_cases ho : removed a.state p <;> by_cases hu : p.node = u <;>
      simp [ho, hu, (a.valid.2.2.2 p hp).2.2]
  have hLost := hDiscard.trans_lt (removed_charge_bound a)
  have hAdequate := a.adequate u hu i hi
  change sigma / 2 ≤ s.valuation i ((survive.map good).toFinset)
  norm_num [sigma] at hLost hAdequate ⊢
  linarith

private theorem surviving_paths_legal {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) (p : RecordedPath s) (hp : p ∈ surviving a.state) :
    smallTrail s.projection a.state.labels p.path.trail := by
  have hRec := (List.mem_filter.mp hp).1
  obtain ⟨hNode, hPath, _⟩ := a.valid.2.2.2 p hRec
  have hStart : p.path.trail.1 ∈ a.state.labels :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.node, hNode, D.labels p.node p.path hPath⟩
  have hLegal := D.legal p.node p.path hPath
  obtain ⟨g, gs, hgs, hpos, hsmall, htail⟩ := hLegal.2.2
  refine ⟨hStart, hLegal.2.1, g, gs, hgs, hpos, hsmall, ?_⟩
  cases hm : s.projection.M g with
  | none => simpa [hm] using htail
  | some j =>
    rw [hm] at htail
    obtain ⟨e, he, _⟩ := htail
    refine ⟨e, he, fun k hk => a.endpoints_active p hRec k ?_⟩
    have hTerm := trailEndpoint_of_big he
    have hSame : trailEndpoint p.path.trail = trailEndpoint (s := s) (j, gs) := by
      cases gs <;> simp [trailEndpoint, hgs, hm, List.getLast?_cons]
    exact hSame.trans (hTerm.trans hk)

private theorem surviving_path_value {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) (i : Agent s) (hi : i ∈ a.state.labels) :
    sigma / 2 ≤ s.valuation i (trailFirstGoods ((surviving a.state).map (fun p => p.path.trail)) i) := by
  obtain ⟨_, u, hu, hHead⟩ := Finset.mem_filter.mp hi
  refine (completed_node_charge a u hu i hHead).trans ((s.valuation i).monotone ?_)
  intro g hg
  obtain ⟨p, psel, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
  obtain ⟨psel, prem⟩ := List.mem_filter.mp psel
  obtain ⟨hRec, hu'⟩ := List.mem_filter.mp psel
  have hNotRemoved : ¬ removed a.state p := of_decide_eq_true prem
  have hKeep : p ∈ surviving a.state := by
    simp only [surviving, List.mem_filter, decide_eq_true_eq]
    exact ⟨hRec, hNotRemoved⟩
  have hLabel := D.labels p.node p.path (a.valid.2.2.2 p hRec).2.1
  have hNode : p.node = u := of_decide_eq_true hu'
  rw [hNode, hHead] at hLabel
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p.path.trail, List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨p, hKeep, rfl⟩, decide_eq_true (Option.some.inj hLabel).symm⟩, p.path.first_eq⟩)

-- uses: finishNodes SMValuation.sum_supportWeights_le
theorem deleteOverloaded {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : Finished r) :
    ∃ e : SMExchange s, e.initial = r.initial ∧ e.endpoints = r.endpoints ∧
      e.active = a.state.labels ∧ e.paths = (surviving a.state).map (fun p => p.path.trail) := by
  let Y := (surviving a.state).map (fun p => p.path.trail)
  let e : SMExchange s :=
    { initial := r.initial
      endpoints := r.endpoints
      active := a.state.labels
      paths := Y
      initial_legal := r.initial_legal
      terminal := r.terminal
      terminal_exact := r.terminal_exact
      endpoints_subset := by
        intro i hi
        have hRoot : [i] ∈ r.state.active := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, [i], a.includes_initial hRoot, rfl⟩
      uncovered_exact := a.uncovered_exact
      eligible := a.eligible
      paths_legal := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact surviving_paths_legal a q hq
      path_value := surviving_path_value a
      good_capacity := surviving_load_le a
      owner_capacity := by
        intro i
        by_cases h : ∃ g, s.projection.M g = some i
        · obtain ⟨g, hg⟩ := h
          rw [ownerLoad_of_match Y i g hg]
          exact surviving_load_le a g
        · have hNone (p : Trail s) : ¬ ∃ g ∈ p.2, s.projection.M g = some i :=
            fun ⟨g, _, hg⟩ => h ⟨g, hg⟩
          simp [ownerLoad, hNone] }
  exact ⟨e, rfl, rfl, rfl, rfl⟩

end SantaClaus.Submodular
