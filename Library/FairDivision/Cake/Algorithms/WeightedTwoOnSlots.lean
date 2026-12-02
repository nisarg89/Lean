import FairDivision.Cake.Protocol.ConcatenatedQueries
import FairDivision.Cake.Geometry.SlotRefinement
import FairDivision.Cake.Protocol.TwoQueryReplay

/-! # Weighted two-agent splitting on an observed union of disjoint slots -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Concatenation

open MeasureTheory Set
open scoped ENNReal
open ConcatenatedQueries (Data Cached restricted slots)
open WeightedTwo (MeasurableFamily)

private abbrev Input := Division 2 × ℝ
private abbrev Observed := Data × ℝ
private abbrev Row (m : ℕ) := Fin m → Agent 2 × Interval

private theorem measurable_sigmaMk {ι : Type*} {F : ι → Type*}
    [m : ∀ j, MeasurableSpace (F j)] (j : ι) : Measurable (@Sigma.mk ι F j) :=
  Measurable.of_le_map (iInf_le (fun k => (m k).map (Sigma.mk k)) j)

private theorem measurable_division_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : Division 2 × X → Y) (h : ∀ m, Measurable (fun z : Row m × X => f (⟨m,z.1⟩,z.2))) :
    Measurable f := by
  have hs : Measurable (fun z : X × Division 2 => f (z.2,z.1)) := by
    apply Replay.measurable_prod_sigma
    intro m
    exact (h m).comp measurable_swap
  exact hs.comp measurable_swap

private def evalSlot (D : Division 2) (j : Fin D.1) (i : Agent 2) : EvalQuery 2 :=
  (i,(D.2 j).2.1,(D.2 j).2.2.1)

private def evalAt (D : Division 2) (t : ℕ) : EvalQuery 2 :=
  if ht : t < D.1*2 then
    let p := (finProdFinEquiv : (Fin D.1 × Agent 2) ≃ Fin (D.1*2)).symm ⟨t,ht⟩
    evalSlot D p.1 p.2
  else (0,0,0)

private theorem evalAt_order {D : Division 2} (hD : DisjointSlots D) (t : ℕ) :
    (evalAt D t).2.1 ≤ (evalAt D t).2.2 := by
  by_cases ht : t < D.1*2
  · rw [evalAt,dite_eq_left ht]
    exact (hD _).1.le
  · rw [evalAt,dite_eq_right ht]

private theorem measurable_evalAt : Measurable (fun z : Division 2 × ℕ => evalAt z.1 z.2) := by
  apply measurable_division_slices
  intro m
  apply measurable_from_prod_countable_left
  intro t
  by_cases ht : t < m*2
  · simp only [evalAt,dite_eq_left ht,evalSlot]
    let p := (finProdFinEquiv : (Fin m × Agent 2) ≃ Fin (m*2)).symm ⟨t,ht⟩
    have hs := (measurable_pi_apply (X := fun _ : Fin m => Agent 2 × Interval) p.1).snd
    exact measurable_const.prodMk (hs.fst.prodMk hs.snd.fst)
  · simp only [evalAt,dite_eq_right ht]
    exact measurable_const

private def timeOf (m : ℕ) (i : Agent 2) (j : Fin m) : Fin (m*2) :=
  finProdFinEquiv (j,i)

private theorem evalAt_timeOf (D : Division 2) (i : Agent 2) (j : Fin D.1) :
    evalAt D (timeOf D.1 i j).val = evalSlot D j i := by
  rw [evalAt,dite_eq_left (timeOf D.1 i j).isLt]
  have h := (finProdFinEquiv : (Fin D.1 × Agent 2) ≃ Fin (D.1*2)).symm_apply_apply (j,i)
  change evalSlot D ((finProdFinEquiv : (Fin D.1 × Agent 2) ≃ Fin (D.1*2)).symm
    (timeOf D.1 i j)).1 ((finProdFinEquiv : (Fin D.1 × Agent 2) ≃ Fin (D.1*2)).symm
      (timeOf D.1 i j)).2 = _
  rw [timeOf,h]

private def evalNumber : Event 2 → ℝ := Sum.elim Prod.snd (fun _ => 0)

private theorem measurable_evalNumber : Measurable evalNumber := measurable_snd.sumElim measurable_const

private def freezeIndex (m k : ℕ) (hk : m*2 ≤ k)
    (i : Agent 2) (j : Fin m) : Fin k :=
  ⟨k-1-(timeOf m i j).val,by have := (timeOf m i j).isLt; omega⟩

/-- Read only the deterministic initial evaluation block, even after further physical events. -/
private def cache (D : Division 2) (h : History 2) : Data :=
  ⟨D.1,D.2,fun i j => if hh : D.1*2 ≤ h.1 then evalNumber (h.2 (freezeIndex D.1 h.1 hh i j)) else 0⟩

private theorem cache_slots (D : Division 2) (h : History 2) : slots (cache D h) = D := by
  cases D
  rfl

private theorem cache_push (D : Division 2) (h : History 2) (e : Event 2) (hh : D.1*2 ≤ h.1) :
    cache D (h.push e) = cache D h := by
  have hs : D.1*2 ≤ (h.push e).1 := hh.trans (Nat.le_succ _)
  have hi (i : Agent 2) (j : Fin D.1) :
      freezeIndex D.1 (h.push e).1 hs i j = (freezeIndex D.1 h.1 hh i j).succ := by
    apply Fin.ext
    have := (timeOf D.1 i j).isLt
    simp only [freezeIndex, History.push,Fin.val_succ]
    omega
  refine congrArg (fun m : Agent 2 → Fin D.1 → ℝ => (⟨D.1,D.2,m⟩ : Data)) ?_
  funext i j
  rw [dite_eq_left hs,dite_eq_left hh,hi]
  rfl

private theorem measurable_cache : Measurable (fun z : Division 2 × History 2 => cache z.1 z.2) := by
  apply measurable_division_slices
  intro m
  apply Replay.measurable_prod_sigma
  intro k
  let T (q : ℕ) := Row q × (Agent 2 → Fin q → ℝ)
  have hm := @measurable_sigmaMk ℕ T (fun _ => inferInstance) m
  apply hm.comp
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases h : m*2 ≤ k
  · simp only [dite_eq_left h]
    exact measurable_evalNumber.comp ((measurable_pi_apply
      (freezeIndex m k h i j)).comp measurable_snd)
  · simp only [dite_eq_right h]
    exact measurable_const

private def next (call : Observed × ℕ → Protocol 2) (z : Input × History 2) : Step 2 :=
  if z.2.1 < z.1.1.1*2 then .inl (.inl (evalAt z.1.1 z.2.1)) else
    (call ((cache z.1.1 z.2,z.1.2),z.1.1.1*2)).next z.2

private theorem measurable_length {F : ℕ → Type*} [m : ∀ j, MeasurableSpace (F j)] :
    Measurable (fun z : Sigma F => z.1) :=
  Measurable.of_comap_le (le_iInf fun j => MeasurableSpace.comap_le_iff_le_map.2
    (show Measurable (fun _ : F j => j) from measurable_const))

private theorem measurable_next (call : Observed × ℕ → Protocol 2) (hc : MeasurableFamily call) :
    Measurable (next call) := by
  change Measurable (fun z : Input × History 2 => if z.2.1 < z.1.1.1*2 then
    .inl (.inl (evalAt z.1.1 z.2.1)) else (call ((cache z.1.1 z.2,z.1.2),z.1.1.1*2)).next z.2)
  have hH : Measurable (fun z : Input × History 2 => z.2.1) := measurable_length.comp measurable_snd
  have hD : Measurable (fun z : Input × History 2 => z.1.1.1*2) :=
    (measurable_length.comp measurable_fst.fst).mul_const 2
  apply Measurable.ite (measurableSet_lt hH hD)
  · exact measurable_inl.comp (measurable_inl.comp
      (measurable_evalAt.comp (measurable_fst.fst.prodMk hH)))
  · have hdata := measurable_cache.comp (measurable_fst.fst.prodMk
      (measurable_snd : Measurable (Prod.snd : Input × History 2 → History 2)))
    exact hc.comp (((hdata.prodMk measurable_fst.snd).prodMk hD).prodMk measurable_snd)

private def wrapper (call : Observed × ℕ → Protocol 2) (hc : MeasurableFamily call)
    (u : Input) : Protocol 2 where
  next h := next call (u,h)
  measurable_next := (measurable_next call hc).comp (measurable_const.prodMk measurable_id)

private theorem measurable_wrapper (call : Observed × ℕ → Protocol 2) (hc : MeasurableFamily call) :
    MeasurableFamily (wrapper call hc) := measurable_next call hc

private def observedPrefix {E : Type*} (f : ℕ → E) (k : ℕ) : Σ m : ℕ, Fin m → E :=
  ⟨k,fun j => f (k-1-j.val)⟩

private theorem observedPrefix_succ {E : Type*} (f : ℕ → E) (k : ℕ) :
    observedPrefix f (k+1) = ⟨k+1,Fin.cons (f k) (observedPrefix f k).2⟩ := by
  refine congrArg (Sigma.mk (k+1)) ?_
  funext j
  induction j using Fin.cases with
  | zero => simp [observedPrefix]
  | succ i =>
    simp only [observedPrefix,Fin.cons_succ,Fin.val_succ]
    congr 1
    omega

private def entry (D : Division 2) (profile : Profile 2) (t : ℕ) : EvalQuery 2 × ℝ :=
  let q := evalAt D t
  (q,ConcatenatedQueries.evalReply profile q)

private def warmHistory (D : Division 2) (profile : Profile 2) (k : ℕ) : History 2 :=
  observedPrefix (fun t => .inl (entry D profile t)) k

private def warmQueries (D : Division 2) (profile : Profile 2) (k : ℕ) : QueryHistory 2 :=
  observedPrefix (fun t => .inl (entry D profile t)) k

private theorem cache_warm (D : Division 2) (profile : Profile 2) :
    Cached profile (cache D (warmHistory D profile (D.1*2))) := by
  intro i j
  change Fin D.1 at j
  let m := D.1*2
  have ht := (timeOf D.1 i j).isLt
  have hi : m-1-(m-1-(timeOf D.1 i j).val) = (timeOf D.1 i j).val := by omega
  change (if hh : D.1*2 ≤ m then evalNumber ((warmHistory D profile m).2
    (freezeIndex D.1 m hh i j)) else 0) = (profile i).eval (D.2 j).2.1 (D.2 j).2.2.1
  rw [dite_eq_left (show D.1*2 ≤ m from le_rfl)]
  change ConcatenatedQueries.evalReply profile (evalAt D (m-1-(m-1-(timeOf D.1 i j).val))) = _
  rw [hi,evalAt_timeOf]
  rfl

private theorem warm_run (call : Observed × ℕ → Protocol 2) (hc : MeasurableFamily call)
    (u : Input) (profile : Profile 2) (policy : CutPolicy 2) (seed : Seed) (k : ℕ)
    (hk : k ≤ u.1.1*2) :
    (wrapper call hc u).run profile policy seed k =
      .running (warmHistory u.1 profile k) (warmQueries u.1 profile k) 0 := by
  induction k with
  | zero =>
    change RunState.running History.empty QueryHistory.empty 0 = _
    have hH : (History.empty : History 2) = warmHistory u.1 profile 0 := by
      refine congrArg (Sigma.mk 0) ?_
      funext j
      exact Fin.elim0 j
    have hQ : (QueryHistory.empty : QueryHistory 2) = warmQueries u.1 profile 0 := by
      refine congrArg (Sigma.mk 0) ?_
      funext j
      exact Fin.elim0 j
    rw [hH,hQ]
  | succ k ih =>
    have hlt : k < u.1.1*2 := by omega
    rw [Protocol.run,Protocol.runFrom]
    change (wrapper call hc u).advance profile policy seed
      ((wrapper call hc u).run profile policy seed k) = _
    rw [ih hlt.le]
    simp only [Protocol.advance,wrapper,next,warmHistory,warmQueries,observedPrefix]
    rw [ite_eq_left hlt]
    have hH := observedPrefix_succ (fun t => (Sum.inl (entry u.1 profile t) : Event 2)) k
    have hQ := observedPrefix_succ (fun t => (Sum.inl (entry u.1 profile t) : QueryEvent 2)) k
    exact congrArg₂ (fun h a => RunState.running h a 0) hH.symm hQ.symm

private def ReadyCache (u : Input) (T : Data) (s : RunState 2) : Prop :=
  match s with
  | .running h _ _ => u.1.1*2 ≤ h.1 ∧ cache u.1 h = T
  | .returned .. => True

private theorem continuations_agree (call : Observed × ℕ → Protocol 2) (hc : MeasurableFamily call)
    (u : Input) (T : Data) (profile : Profile 2) (policy : CutPolicy 2) (seed : Seed)
    (s : RunState 2) (hs : ReadyCache u T s) :
    let p := wrapper call hc u
    let localP := call ((T,u.2),u.1.1*2)
    p.advance profile policy seed s = localP.advance profile policy seed s ∧
      ReadyCache u T (localP.advance profile policy seed s) := by
  cases s with
  | returned h A q => exact ⟨rfl,trivial⟩
  | running h tr d =>
    have hh : u.1.1*2 ≤ h.1 := hs.1
    have hT : cache u.1 h = T := hs.2
    have hn : (wrapper call hc u).next h = (call ((T,u.2),u.1.1*2)).next h := by
      change (if h.1 < u.1.1*2 then .inl (.inl (evalAt u.1 h.1)) else
        (call ((cache u.1 h,u.2),u.1.1*2)).next h) = _
      rw [ite_eq_right (not_lt_of_ge hh),hT]
    constructor
    · simp only [Protocol.advance,hn]
    · have hp (e : Event 2) (v : QueryHistory 2) (l : ℕ) :
          ReadyCache u T (.running (h.push e) v l) :=
        ⟨hh.trans (Nat.le_succ _),(cache_push u.1 h e hh).trans hT⟩
      simp only [Protocol.advance]
      split
      · exact hp _ _ _
      · exact hp _ _ _
      · exact hp _ _ _
      · trivial

private theorem call_after_cache (call : Observed × ℕ → Protocol 2) (hc : MeasurableFamily call)
    (u : Input) (profile : Profile 2) (policy : CutPolicy 2) (seed : Seed) (k : ℕ) :
    let m := u.1.1*2
    let h := warmHistory u.1 profile m
    let tr := warmQueries u.1 profile m
    let T := cache u.1 h
    let p := wrapper call hc u
    let v := call ((T,u.2),m)
    let s := v.runFrom profile policy seed (.running h tr 0) k
    p.run profile policy seed (m+k) = s ∧ ReadyCache u T s := by
  let m := u.1.1*2
  let h := warmHistory u.1 profile m
  let tr := warmQueries u.1 profile m
  let T := cache u.1 h
  let p := wrapper call hc u
  let v := call ((T,u.2),m)
  let st := RunState.running h tr 0
  change p.run profile policy seed (m+k) = v.runFrom profile policy seed st k ∧ _
  induction k with
  | zero => exact ⟨warm_run call hc u profile policy seed m le_rfl,le_rfl,rfl⟩
  | succ k ih =>
    have hk := continuations_agree call hc u T profile policy seed
      (v.runFrom profile policy seed st k) ih.2
    change p.advance profile policy seed (p.run profile policy seed (m+k)) =
      v.advance profile policy seed (v.runFrom profile policy seed st k) ∧ _
    rw [ih.1]
    exact hk

private theorem warm_legal (call : Observed × ℕ → Protocol 2) (hc : MeasurableFamily call)
    (u : Input) (hD : DisjointSlots u.1) (profile : Profile 2) (k : ℕ) (hk : k < u.1.1*2) :
    (wrapper call hc u).next (warmHistory u.1 profile k) = .inl (.inl (evalAt u.1 k)) ∧
      (evalAt u.1 k).2.1 ≤ (evalAt u.1 k).2.2 := by
  have h : (warmHistory u.1 profile k).1 < u.1.1*2 := hk
  exact ⟨ite_eq_left h,evalAt_order hD k⟩

open WeightedTwo (SplitterSpec DrawGapAt splitFactor MeetsOn FreshCuts twoWeights)
open FairDivision.Cake.DivisionGeometry (endpoints)

private theorem whole_points : SlotRefinement.whole.points = univ := by
  ext x
  exact ⟨fun _ => mem_univ _,fun _ => ⟨bot_le,le_top⟩⟩

private theorem rendered_meets (kind : Kind) (lam : ℝ) (profile : Profile 2)
    (D A V : Division 2)
    (hmass : ∀ (μ : CakeMeasure) i, A.piece i =ᵐ[μ.measure] V.piece i ∩ covered D)
    (hv : MeetsOn kind SlotRefinement.whole.points (twoWeights lam) (restricted profile D) V) :
    MeetsOn kind (covered D) (twoWeights lam) profile A := by
  intro i
  have hp : (profile i).measure.real (A.piece i) = (restricted profile D i).measure.real (V.piece i) := by
    change _ = ((profile i).measure.restrict (covered D)).real (V.piece i)
    rw [measureReal_restrict_apply (measurableSet_piece V i)]
    exact measureReal_congr (hmass (profile i) i)
  have ht : (restricted profile D i).measure.real SlotRefinement.whole.points =
      (profile i).measure.real (covered D) := by
    rw [whole_points]
    exact measureReal_restrict_apply_univ _
  rw [hp,← ht]
  exact hv i

private def emulation : TwoQueryReplay.Emulation Observed 2 where
  first z := ConcatenatedQueries.first (z.1.1,z.2)
  second z := ConcatenatedQueries.second (z.1.1,z.2)
  evalValue z := ConcatenatedQueries.evalValue (z.1.1,z.2)
  cutValue z := ConcatenatedQueries.cutValue (z.1.1,z.2)
  measurable_first := ConcatenatedQueries.measurable_first.comp (measurable_fst.fst.prodMk measurable_snd)
  measurable_second := ConcatenatedQueries.measurable_second.comp (measurable_fst.fst.prodMk measurable_snd)
  measurable_evalValue := ConcatenatedQueries.measurable_evalValue.comp (measurable_fst.fst.prodMk measurable_snd)
  measurable_cutValue := ConcatenatedQueries.measurable_cutValue.comp (measurable_fst.fst.prodMk measurable_snd)

private theorem emulation_valid (profile : Profile 2) (z : Observed) (hD : DisjointSlots (slots z.1))
    (hc : Cached profile z.1) :
    TwoQueryReplay.Valid emulation z profile (restricted profile (slots z.1)) (endpoints (slots z.1)) := by
  have fcompat (q : Query 2) : TwoQueryReplay.feasible profile q ↔ ConcatenatedQueries.feasible profile q := by
    cases q <;> rfl
  have tcompat (q : Query 2) (r : ℝ ⊕ Point) :
      TwoQueryReplay.truthful profile q r ↔ ConcatenatedQueries.truthful profile q r := by
    cases q <;> cases r <;> rfl
  intro q hq
  have hh (a : Query 2) (r : ℝ ⊕ Point) (hr : TwoQueryReplay.truthful profile a r) := (tcompat a r).1 hr
  cases q with
  | inl q =>
    have h := ConcatenatedQueries.query_spec profile z.1 (.inl q) hD hc hq
    refine ⟨h.1,(fcompat _).2 h.2.1,?_⟩
    intro r hr
    exact h.2.2 r (hh _ _ hr)
  | inr q =>
    have h := ConcatenatedQueries.query_spec profile z.1 (.inr q) hD hc hq
    refine ⟨h.1,(fcompat _).2 h.2.1,?_⟩
    intro r hr
    have hr' := h.2.2 r (hh _ _ hr)
    refine ⟨hr'.1,?_⟩
    have hp := hr'.2
    simp only [TwoQueryReplay.CutSource,emulation,TwoQueryReplay.evalReply,ConcatenatedQueries.evalReply] at hp ⊢
    generalize hrequest : ConcatenatedQueries.second (z.1,.inr q,
      (profile (ConcatenatedQueries.first (z.1,.inr q)).1).eval
        (ConcatenatedQueries.first (z.1,.inr q)).2.1 (ConcatenatedQueries.first (z.1,.inr q)).2.2) = req at hp ⊢
    cases req <;> exact hp

private theorem measurable_slots : Measurable slots := by
  apply Measurable.of_comap_le
  apply le_iInf
  intro m
  apply MeasurableSpace.comap_le_iff_le_map.2
  exact (measurable_sigmaMk (F := Row) m).comp measurable_fst

private theorem ready_next (call : Observed × ℕ → Protocol 2) (hc : MeasurableFamily call)
    {u : Input} {T : Data} {h : History 2} {q : QueryHistory 2} {d : ℕ}
    (hh : ReadyCache u T (.running h q d)) :
    (wrapper call hc u).next h = (call ((T,u.2),u.1.1*2)).next h := by
  change (if h.1 < u.1.1*2 then .inl (.inl (evalAt u.1 h.1)) else
    (call ((cache u.1 h,u.2),u.1.1*2)).next h) = _
  rw [ite_eq_right (not_lt_of_ge hh.1),hh.2]

private theorem mean_cost (p v : Protocol 2) (profile localProfile : Profile 2)
    (policy localPolicy : CutPolicy 2) (m : ℕ)
    (h : ∀ᵐ s ∂seedLaw, p.queryCost profile policy s = m + 2*v.queryCost localProfile localPolicy s) :
    p.expectedQueries profile policy = (m : ℝ≥0∞) + 2*v.expectedQueries localProfile localPolicy := by
  let _ : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
  rw [Protocol.expectedQueries, lintegral_congr_ae h, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (Replay.measurable_queryCost v localProfile localPolicy)]
  rfl

private theorem budget (m : ℕ) (C lam : ℝ) (hC : 0 < C) (hlo : 0 < lam) (hhi : lam < 1) :
    (↑(m*2) : ℝ≥0∞) + 2 * ENNReal.ofReal (C * splitFactor lam) =
      ENNReal.ofReal (2 * (m : ℝ) + (2*C) * splitFactor lam) := by
  have hmin : 0 < min lam (1-lam) := lt_min hlo (sub_pos.mpr hhi)
  have hlog : 0 ≤ Real.log (1/min lam (1-lam)) := Real.log_nonneg
    ((le_div_iff₀ hmin).2 (by simpa using (min_le_left lam (1-lam)).trans hhi.le))
  have hfac : 0 ≤ C * splitFactor lam := mul_nonneg hC.le (by unfold splitFactor; linarith)
  have hm : ENNReal.ofReal (2 * (m : ℝ)) = (↑(m*2) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast (m*2)]
    congr 1
    norm_num [Nat.cast_mul,mul_comm]
  rw [show (2*C)*splitFactor lam = 2*(C*splitFactor lam) by ring]
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) hfac), hm,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Weighted splitting on a union of slots makes two cache queries per input slot and at most
six new physical boundaries. Valuations are restricted in the original coordinates. -/
theorem weightedTwoOnSlots :
    ∃ C : ℝ, 0 < C ∧ ∀ kind : Kind, ∃ family : Division 2 × ℝ → Protocol 2,
      MeasurableFamily family ∧ ∀ (D : Division 2) (lam : ℝ),
        DisjointSlots D → 0 < lam → lam < 1 →
        SplitterSpec (family (D, lam)) (2 * (D.1 : ℝ) + C * splitFactor lam) fun profile h A =>
          DisjointSlots A ∧ Refines A D ∧ MeetsOn kind (covered D) (twoWeights lam) profile A ∧
          A.1 ≤ D.1 + 6 ∧ (endpoints A \ endpoints D).card ≤ 6 ∧ FreshCuts (endpoints D) h A := by
  obtain ⟨C,hC,hfamilies⟩ := WeightedTwo.weightedTwo
  obtain ⟨render,hrender,hspecRender⟩ := SlotRefinement.refineSlots
  refine ⟨2*C,by positivity,?_⟩
  intro kind
  obtain ⟨split,hsplit,honly⟩ := hfamilies kind
  let virtual (x : Observed) := split (SlotRefinement.whole,x.2)
  have hv : MeasurableFamily virtual :=
    hsplit.comp ((measurable_const.prodMk measurable_fst.snd).prodMk measurable_snd)
  let out (z : Observed × Division 2) := render (slots z.1.1,z.2)
  have ho : Measurable out := hrender.comp ((measurable_slots.comp measurable_fst.fst).prodMk measurable_snd)
  obtain ⟨call,hcall,hcompile⟩ := TwoQueryReplay.compile emulation virtual hv out ho
  refine ⟨wrapper call hcall,measurable_wrapper call hcall,?_⟩
  intro D lam hD hlo hhi profile policy hpolicy
  let u : Input := (D,lam)
  let m := D.1*2
  let h0 := warmHistory D profile m
  let tr0 := warmQueries D profile m
  let T := cache D h0
  let x : Observed := (T,lam)
  let ν := restricted profile D
  let p := wrapper call hcall u
  let compiled := call (x,m)
  have hT : slots T = D := cache_slots D h0
  have hc : Cached profile T := cache_warm D profile
  have hvalid : TwoQueryReplay.Valid emulation x profile ν (endpoints D) := by
    have hl := emulation_valid profile x (hT.symm ▸ hD) hc
    change TwoQueryReplay.Valid emulation x profile (restricted profile (slots T)) (endpoints (slots T)) at hl
    rw [hT] at hl
    exact hl
  obtain ⟨oracle,horacle,himpl⟩ := hcompile x h0 tr0 profile ν (endpoints D) hvalid policy hpolicy
  have hw : SlotRefinement.whole.1 < SlotRefinement.whole.2.1 := zero_lt_one
  obtain ⟨hlegal,hreturn,hterm,hmean,hgap⟩ := honly SlotRefinement.whole lam hw hlo hhi ν oracle horacle
  obtain ⟨hrawLegal,hrawReturn,hrawTerm,hrawProgress⟩ := himpl hlegal
  let localRun := (virtual x).run ν oracle
  let physical := fun seed => compiled.runFrom profile policy seed (.running h0 tr0 0)
  have hafter (seed : Seed) (k : ℕ) : p.run profile policy seed (m+k) = physical seed k ∧
      ReadyCache u T (physical seed k) := call_after_cache call hcall u profile policy seed k
  have hterm' : ∀ᵐ seed ∂seedLaw, ∃ t h A q, p.run profile policy seed t = .returned h A q := by
    filter_upwards [hterm] with seed ⟨t,h,V,q,hV⟩
    obtain ⟨k,hA,hk⟩ := hrawTerm seed t h V q hV
    exact ⟨m+k,hA,out (x,V),tr0.1+2*q,(hafter seed k).1.trans hk⟩
  refine ⟨?_,?_,hterm',?_,?_⟩
  · intro seed t h q d hh
    by_cases ht : t < m
    · have hh' := (RunState.running.inj (hh.symm.trans (warm_run call hcall u profile policy seed t ht.le))).1
      rw [hh',(warm_legal call hcall u hD profile t ht).1]
      exact evalAt_order hD t
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
      have hraw := (hafter seed k).1.symm.trans hh
      have hc := hraw ▸ (hafter seed k).2
      rw [ready_next call hcall hc]
      have hq := hrawLegal seed k h q d hraw
      have hlen : h0.1 = m := rfl
      rw [hlen] at hq
      cases hnext : (call (x,m)).next h with
      | inl req => cases req <;> simpa only [hnext, TwoQueryReplay.feasible] using hq
      | inr s => exact trivial
  · intro seed t h A q hh
    have ht : m ≤ t := by
      by_contra! hlt
      cases hh.symm.trans (warm_run call hcall u profile policy seed t hlt.le)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨s,vh,V,vq,hV,hA,_,hcut⟩ := hrawReturn seed k h A q ((hafter seed k).1.symm.trans hh)
    obtain ⟨hcanon,hmeets,hsize,hfresh⟩ := hreturn seed s vh V vq hV
    have hAA : A = render (D,V) := by
      change A = render (slots T,V) at hA
      rw [hT] at hA
      exact hA
    rw [hAA]
    obtain ⟨hd,hr,hcount,hends,hbound,hmass⟩ := hspecRender D V hD hcanon
    refine ⟨hd,hr,rendered_meets kind lam profile D _ V hmass hmeets,by omega,by omega,?_⟩
    intro z hz
    exact hcut z (hfresh z (hends hz)) (Finset.mem_sdiff.mp hz).2
  · have hcost : ∀ᵐ seed ∂seedLaw, p.queryCost profile policy seed =
        (m : ℝ≥0∞) + 2*(virtual x).queryCost ν oracle seed := by
      filter_upwards [hterm] with seed ⟨t,h,V,q,hV⟩
      obtain ⟨k,hA,hk⟩ := hrawTerm seed t h V q hV
      have hf := (hafter seed k).1.trans hk
      rw [Replay.queryCost_of_return p profile policy seed hf,
        Replay.queryCost_of_return (virtual x) ν oracle seed hV]
      change (↑(m+2*q) : ℝ≥0∞) = (m : ℝ≥0∞)+2*(q : ℝ≥0∞)
      norm_num
    rw [mean_cost p (virtual x) profile ν policy oracle m hcost, ← budget D.1 C lam hC hlo hhi]
    gcongr
  · intro anotherPolicy ha seed t h q d hh
    by_cases ht : t < m
    · have hb := (RunState.running.inj (hh.symm.trans
        (warm_run call hcall u profile anotherPolicy seed t ht.le))).2.1
      refine ⟨1,by decide,Or.inl ?_⟩
      have hsucc : t+1 ≤ u.1.1*2 := Nat.succ_le_of_lt ht
      rw [warm_run call hcall u profile anotherPolicy seed (t+1) hsucc,hb]
      exact Nat.lt_succ_self t
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
      obtain ⟨otherOracle, hOther, hOtherImpl⟩ := hcompile x h0 tr0 profile ν (endpoints D) hvalid anotherPolicy ha
      obtain ⟨hl,_,_,_,hg⟩ := honly SlotRefinement.whole lam hw hlo hhi ν otherOracle hOther
      have hp := (hOtherImpl hl).2.2.2 hg
      have hAfter (l : ℕ) := (call_after_cache call hcall u profile anotherPolicy seed l).1
      obtain ⟨a,ha,hprogress⟩ := hp seed k h q d ((hAfter k).symm.trans hh)
      refine ⟨a,ha,?_⟩
      rw [Nat.add_assoc,hAfter (k+a)]
      exact hprogress

end FairDivision.Cake.Concatenation
