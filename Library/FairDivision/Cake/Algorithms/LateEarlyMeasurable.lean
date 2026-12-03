import FairDivision.Cake.Algorithms.LateEarly
import FairDivision.Cake.Protocol.MeasuredIntervalProgram

/-! Measurability of the exact linear-cut fallback under variable entry parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace FairDivision.Cake.LateEarly

open FairDivision.Cake MeasureTheory

/-- The operations with real inputs use the product Borel space. Agent groups
have their finite discrete measurable spaces. -/
instance {n : ℕ} : MeasurableSpace (Subsistence n) :=
  MeasurableSpace.comap (fun S => (S.interval, S.separator, S.full, S.remaining)) inferInstance

open Set MeasurableIntervalProgram

@[fun_prop] theorem subs_interval {n : ℕ} : Measurable (@Subsistence.interval n) :=
  measurable_fst.comp (comap_measurable (fun s : Subsistence n => (s.interval, s.separator, s.full, s.remaining)))

@[fun_prop] theorem subs_separator {n : ℕ} : Measurable (@Subsistence.separator n) :=
  measurable_snd.fst.comp (comap_measurable (fun s : Subsistence n => (s.interval, s.separator, s.full, s.remaining)))

@[fun_prop] theorem subs_full {n : ℕ} : Measurable (@Subsistence.full n) :=
  measurable_snd.snd.fst.comp (comap_measurable (fun s : Subsistence n => (s.interval, s.separator, s.full, s.remaining)))

@[fun_prop] theorem subs_remaining {n : ℕ} : Measurable (@Subsistence.remaining n) :=
  measurable_snd.snd.snd.comp (comap_measurable (fun s : Subsistence n => (s.interval, s.separator, s.full, s.remaining)))

@[fun_prop] theorem subs_roster {n : ℕ} : Measurable (@Subsistence.roster n) :=
  (measurable_of_finite (fun p : Finset (Agent n) × Finset (Agent n) => p.1 ∪ p.2)).comp
    (subs_full.prodMk subs_remaining)

@[fun_prop] theorem subs_mk {n : ℕ} : Measurable
    (fun p : Interval × Point × Finset (Agent n) × Finset (Agent n) =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : Subsistence n)) :=
  measurable_comap_iff.mpr measurable_id

theorem measurable_finite_filter {X : Type} [MeasurableSpace X] {n : ℕ}
    {s : X → Finset (Agent n)} (hs : Measurable s) {P : X → Agent n → Prop}
    [∀ x, DecidablePred (P x)] (hP : ∀ i, MeasurableSet {x | P x i}) :
    Measurable (fun x => (s x).filter (P x)) := by
  classical
  apply measurable_to_countable'
  intro t
  have he : (fun x => (s x).filter (P x)) ⁻¹' {t} =
      ⋂ i : Agent n, {x | (i ∈ s x ∧ P x i) ↔ i ∈ t} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact Finset.ext_iff.trans (forall_congr' fun i => by simp only [Finset.mem_filter])
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hh : MeasurableSet {x | i ∈ s x ∧ P x i} :=
    (hs (MeasurableSet.of_discrete : MeasurableSet {a : Finset (Agent n) | i ∈ a})).inter (hP i)
  by_cases hi : i ∈ t
  · simpa [hi] using hh
  · convert hh.compl using 1
    ext x
    simp only [mem_ofPred_eq, hi, iff_false, mem_compl_iff]

private theorem measurable_markRank_lt {X : Type} [MeasurableSpace X] {n : ℕ}
    {i j : X → Agent n} {a b : X → ℝ} (hi : Measurable i) (hj : Measurable j)
    (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x | markRank (i x) (a x) < markRank (j x) (b x)} := by
  have hs : MeasurableSet {x | i x < j x} :=
    (hi.prodMk hj) (MeasurableSet.of_discrete : MeasurableSet {p : Agent n × Agent n | p.1 < p.2})
  simpa only [markRank, Prod.Lex.lt_iff, ofLex_toLex, Set.ofPred_or, Set.ofPred_and] using
    (measurableSet_lt ha hb).union ((measurableSet_eq_fun ha hb).inter hs)

private instance markOrderSpace {n : ℕ} : MeasurableSpace (List (Agent n)) := ⊤
private instance {n : ℕ} : DiscreteMeasurableSpace (List (Agent n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

@[fun_prop] private theorem measurable_orderByMark {n : ℕ} : Measurable
    (fun p : Finset (Agent n) × (Agent n → Point) => orderByMark p.1 p.2) := by
  classical
  let X := Finset (Agent n) × (Agent n → Point)
  apply measurable_to_countable'
  intro xs
  by_cases hNodup : xs.Nodup
  · have hfiber : (fun p : X => orderByMark p.1 p.2) ⁻¹' {xs} =
        {p | p.1 = xs.toFinset} ∩ {p | xs.Pairwise (fun i j => markRank i (p.2 i) < markRank j (p.2 j))} := by
      ext p
      obtain ⟨hmem, _, hnd, hsort⟩ := orderByMark_spec p.1 p.2
      constructor
      · intro hp
        have he : orderByMark p.1 p.2 = xs := hp
        refine ⟨?_, he ▸ hsort⟩
        apply Finset.ext
        intro i
        simpa [he] using (hmem i).symm
      · rintro ⟨hroster, hsorted⟩
        have hr : p.1 = xs.toFinset := hroster
        have hp : List.Perm (orderByMark p.1 p.2) xs := List.perm_of_nodup_nodup_toFinset_eq hnd hNodup (by
          apply Finset.ext
          intro i
          simpa [hr] using hmem i)
        exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => False.elim (lt_asymm h1 h2)) hsort hsorted hp
    rw [hfiber]
    refine (measurable_fst (measurableSet_singleton xs.toFinset)).inter ?_
    clear hNodup hfiber
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.pairwise_cons, Set.ofPred_and]
      have he : {p : X | ∀ j ∈ xs, markRank i (p.2 i) < markRank j (p.2 j)} =
          ⋂ j : {a : Agent n // a ∈ xs}, {p : X | markRank i (p.2 i) < markRank j.1 (p.2 j.1)} := by
        ext p
        simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
      rw [he]
      refine (MeasurableSet.iInter fun j => ?_).inter ih
      exact measurable_markRank_lt (i := fun _ => i) (j := fun _ => j.1) measurable_const measurable_const
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd))
        (measurable_subtype_coe.comp ((measurable_pi_apply j.1).comp measurable_snd))
  · have he : (fun p : X => orderByMark p.1 p.2) ⁻¹' {xs} = ∅ := by
      ext p
      constructor
      · intro he
        have same : orderByMark p.1 p.2 = xs := he
        exact hNodup (same ▸ (orderByMark_spec p.1 p.2).2.2.1)
      · exact False.elim
    rw [he]
    exact MeasurableSet.empty

@[fun_prop] theorem measurable_splitInterval : Measurable
    (fun p : Interval × Point => Fallback.splitInterval p.1 p.2) := by
  have hFlag : Measurable (fun p : Interval × Point => if p.2 = p.1.1 then p.1.2.2.1 else true) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst.fst)
      measurable_fst.snd.snd.fst measurable_const
  unfold Fallback.splitInterval
  exact (measurable_fst.fst.prodMk (measurable_snd.prodMk
    (measurable_fst.snd.snd.fst.prodMk measurable_const))).prodMk
      (measurable_snd.prodMk (measurable_fst.snd.fst.prodMk (hFlag.prodMk measurable_fst.snd.snd.snd)))

@[fun_prop] theorem measurable_localSingleton {n : ℕ} : Measurable
    (fun p : Agent n × Interval => LocalDivision.singleton p.1 p.2) := by
  unfold LocalDivision.singleton
  have hcode : Measurable (@Sigma.mk ℕ (fun k => Fin k → Agent n × Interval) 1) := by
    apply Measurable.of_le_map
    exact iInf_le (fun k : ℕ => (inferInstance : MeasurableSpace (Fin k → Agent n × Interval)).map
      (@Sigma.mk ℕ (fun k => Fin k → Agent n × Interval) k)) 1
  exact hcode.comp (Measurable.of_eval fun _ => measurable_id)

attribute [local fun_prop] Concatenation.measurable_append

private instance {n : ℕ} : MeasurableSpace (RankedRow n) :=
  MeasurableSpace.comap (fun r => (r.index, r.firstMark, r.secondMark, r.firstBefore, r.secondBefore)) inferInstance

private theorem ranked_code {n : ℕ} : Measurable (fun r : RankedRow n =>
    (r.index, r.firstMark, r.secondMark, r.firstBefore, r.secondBefore)) := comap_measurable _

@[fun_prop] private theorem ranked_index {n : ℕ} : Measurable (@RankedRow.index n) :=
  measurable_fst.comp ranked_code
@[fun_prop] private theorem ranked_firstMark {n : ℕ} : Measurable (@RankedRow.firstMark n) :=
  measurable_snd.fst.comp ranked_code
@[fun_prop] private theorem ranked_secondMark {n : ℕ} : Measurable (@RankedRow.secondMark n) :=
  measurable_snd.snd.fst.comp ranked_code
@[fun_prop] private theorem ranked_firstBefore {n : ℕ} : Measurable (@RankedRow.firstBefore n) :=
  measurable_snd.snd.snd.fst.comp ranked_code
@[fun_prop] private theorem ranked_secondBefore {n : ℕ} : Measurable (@RankedRow.secondBefore n) :=
  measurable_snd.snd.snd.snd.comp ranked_code

@[fun_prop] private theorem ranked_label {n : ℕ} : Measurable (@RankedRow.label n) :=
  (Measurable.of_discrete : Measurable (fun p : ℕ × Finset (Agent n) × Finset (Agent n) =>
    decide (p.2.1.card < p.1 ∧ p.2.2.card < p.1))).comp
      (ranked_index.prodMk (ranked_firstBefore.prodMk ranked_secondBefore))

@[fun_prop] private theorem ranked_mk {n : ℕ} : Measurable
    (fun p : ℕ × Point × Point × Finset (Agent n) × Finset (Agent n) =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ : RankedRow n)) :=
  measurable_comap_iff.mpr measurable_id

private instance {n : ℕ} : MeasurableSpace (RankSetup n) :=
  MeasurableSpace.comap (fun r => (r.p, r.q, r.endValues, r.low, r.high)) inferInstance

private theorem setup_code {n : ℕ} : Measurable (fun r : RankSetup n =>
    (r.p, r.q, r.endValues, r.low, r.high)) := comap_measurable _

@[fun_prop] private theorem setup_p {n : ℕ} : Measurable (@RankSetup.p n) := measurable_fst.comp setup_code
@[fun_prop] private theorem setup_q {n : ℕ} : Measurable (@RankSetup.q n) := measurable_snd.fst.comp setup_code
@[fun_prop] private theorem setup_endValues {n : ℕ} : Measurable (@RankSetup.endValues n) :=
  measurable_snd.snd.fst.comp setup_code
@[fun_prop] private theorem setup_low {n : ℕ} : Measurable (@RankSetup.low n) :=
  measurable_snd.snd.snd.fst.comp setup_code
@[fun_prop] private theorem setup_high {n : ℕ} : Measurable (@RankSetup.high n) :=
  measurable_snd.snd.snd.snd.comp setup_code

@[fun_prop] private theorem setup_mk {n : ℕ} : Measurable
    (fun p : Agent n × Agent n × (Agent n → ℝ) × RankedRow n × RankedRow n =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ : RankSetup n)) :=
  measurable_comap_iff.mpr measurable_id

@[fun_prop] private theorem measurable_agent_lookup {n : ℕ} {T : Type} [MeasurableSpace T] :
    Measurable (fun p : (Agent n → T) × Agent n => p.1 p.2) :=
  measurable_from_prod_countable_left measurable_pi_apply

@[fun_prop] private theorem measurable_set_card {n : ℕ} :
    Measurable (@Finset.card (Agent n)) := measurable_of_finite _

@[fun_prop] private theorem measurable_sdiff {n : ℕ} :
    Measurable (fun p : Finset (Agent n) × Finset (Agent n) => p.1 \ p.2) := measurable_of_finite _

@[fun_prop] private theorem measurable_inter {n : ℕ} :
    Measurable (fun p : Finset (Agent n) × Finset (Agent n) => p.1 ∩ p.2) := measurable_of_finite _

@[fun_prop] private theorem measurable_insert {n : ℕ} :
    Measurable (fun p : Agent n × Finset (Agent n) => insert p.1 p.2) := measurable_of_finite _

@[fun_prop] private theorem measurable_erase {n : ℕ} :
    Measurable (fun p : Finset (Agent n) × Agent n => p.1.erase p.2) := measurable_of_finite _

private theorem measurable_le_condition {X : Type} [MeasurableSpace X] {P : X → ℕ × ℕ}
    (h : Measurable P) : MeasurableSet {x | (P x).1 ≤ (P x).2} :=
  h (MeasurableSet.of_discrete : MeasurableSet {p : ℕ × ℕ | p.1 ≤ p.2})

set_option maxHeartbeats 2400000 in
@[fun_prop] private theorem childInstances_measurable {n : ℕ} : Measurable
    (fun p : Subsistence n × Agent n × Agent n × ℕ × Point × Point × Finset (Agent n) × Finset (Agent n) =>
      childInstances p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  unfold childInstances
  let X := Subsistence n × Agent n × Agent n × ℕ × Point × Point × Finset (Agent n) × Finset (Agent n)
  have hLeft : Measurable (fun p : X => chooseLeft p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.1 p.2.2.2.1) :=
    (Measurable.of_discrete : Measurable (fun z : Finset (Agent n) × Finset (Agent n) × Agent n × ℕ =>
      chooseLeft z.1 z.2.1 z.2.2.1 z.2.2.2)).comp
        (measurable_snd.snd.snd.snd.snd.snd.fst.prodMk
          (measurable_snd.snd.snd.snd.snd.snd.snd.prodMk
            (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst)))
  dsimp only
  have hParts : Measurable (fun p : X => Fallback.splitInterval p.1.interval p.2.2.2.2.1) :=
    measurable_splitInterval.comp ((subs_interval.comp measurable_fst).prodMk measurable_snd.snd.snd.snd.fst)
  have hRight : Measurable (fun p : X => p.1.roster \ chooseLeft p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.1 p.2.2.2.1) :=
    measurable_sdiff.comp ((subs_roster.comp measurable_fst).prodMk hLeft)
  have hRightFull : Measurable (fun p : X => insert p.2.1 (p.2.2.2.2.2.2.2 \ p.2.2.2.2.2.2.1)) :=
    measurable_insert.comp (measurable_snd.fst.prodMk (measurable_sdiff.comp
      (measurable_snd.snd.snd.snd.snd.snd.snd.prodMk measurable_snd.snd.snd.snd.snd.snd.fst)))
  have left := subs_mk.comp (hParts.fst.prodMk
    (((subs_separator.comp measurable_fst).min measurable_snd.snd.snd.snd.fst).prodMk
      ((measurable_inter.comp (hLeft.prodMk (subs_full.comp measurable_fst))).prodMk
        (measurable_inter.comp (hLeft.prodMk (subs_remaining.comp measurable_fst))))))
  have right := subs_mk.comp (hParts.snd.prodMk
    (measurable_snd.snd.snd.snd.snd.fst.prodMk (hRightFull.prodMk
      (measurable_sdiff.comp (hRight.prodMk hRightFull)))))
  exact left.prodMk right

private theorem family_bind_context {n : ℕ} {X α β : Type}
    [MeasurableSpace X] [MeasurableSpace α] [MeasurableSpace β]
    {f : X → IntervalProgram n α} {g : X → α → IntervalProgram n β}
    (hf : Family f) (hg : Family (fun p : X × α => g p.1 p.2)) :
    Family (fun x => (f x).bind (g x)) := family_bind hf hg

private theorem eval_family {n : ℕ} {X : Type} [MeasurableSpace X]
    {i : X → Agent n} {x : X → Point} (hi : Measurable i) (hx : Measurable x) :
    Family (fun p => IntervalProgram.evalPrefix (i p) (x p)) := family_comp family_eval (hi.prodMk hx)

private theorem cut_family {n : ℕ} {X : Type} [MeasurableSpace X]
    {i : X → Agent n} {r : X → ℝ} (hi : Measurable i) (hr : Measurable r) :
    Family (fun p => IntervalProgram.cutPrefix (i p) (r p)) := family_comp family_cut (hi.prodMk hr)

private theorem prefixShareMark_family {n : ℕ} : Family (fun p : Agent n × Point × Point × ℝ =>
    prefixShareMark p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold prefixShareMark
  refine family_bind_context ?_ ?_
  · exact eval_family measurable_fst measurable_snd.fst
  · refine family_bind_context ?_ ?_
    · exact cut_family measurable_fst.fst (measurable_snd.add measurable_fst.snd.snd.snd)
    · exact family_done _ (measurable_getD.comp (measurable_fst.fst.snd.snd.fst.prodMk measurable_snd))

private theorem suffixMark_family {n : ℕ} : Family (fun p : Agent n × Interval × ℝ × ℝ =>
    suffixMark p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold suffixMark
  refine family_bind_context ?_ ?_
  · exact cut_family measurable_fst (measurable_snd.snd.fst.sub measurable_snd.snd.snd)
  · apply family_done
    have hL : Measurable (fun p : (Agent n × Interval × ℝ × ℝ) × Option Point => p.1.2.1.1) := by fun_prop
    have hR : Measurable (fun p : (Agent n × Interval × ℝ × ℝ) × Option Point => p.1.2.1.2.1) := by fun_prop
    exact hL.max (hR.min (measurable_getD.comp (hL.prodMk measurable_snd)))

private theorem querySuffixMarks_family {n : ℕ} : Family
    (fun p : Interval × (Agent n → ℝ) × ℝ × Finset (Agent n) =>
      querySuffixMarks p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let X := Interval × (Agent n → ℝ) × ℝ × Finset (Agent n)
  have hQuery (i : Agent n) : Family (fun p : X => suffixMark i p.1 (p.2.1 i) p.2.2.1) :=
    family_comp (g := fun p : X => (i, p.1, p.2.1 i, p.2.2.1)) suffixMark_family
      (measurable_const.prodMk (measurable_fst.prodMk
        (((measurable_pi_apply i).comp measurable_snd.fst).prodMk measurable_snd.snd.fst)))
  have hCurrent : Measurable (fun p : X => fun _ : Agent n => p.1.1) :=
    Measurable.of_eval fun _ => measurable_fst.fst
  exact family_queryAgents_by hQuery measurable_snd.snd.snd
    (fun s : Finset (Agent n) => s.sort (· ≤ ·)) hCurrent

private theorem readEndValues_family {n : ℕ} : Family (@readEndValues n) := by
  unfold readEndValues
  exact family_queryAgents_by (fun _ => eval_family measurable_const subs_interval.snd.fst)
    subs_roster (fun s => s.sort (· ≤ ·)) measurable_const

@[fun_prop] private theorem observedScore_measurable : Measurable
    (fun p : Point × Point × ℝ × ℝ × ℝ => observedScore p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold observedScore
  apply Measurable.ite (measurableSet_lt measurable_snd.snd.fst measurable_snd.snd.snd.fst)
    measurable_const
  apply Measurable.ite (measurableSet_eq_fun measurable_snd.snd.fst measurable_snd.snd.snd.fst)
    (measurable_subtype_coe.comp measurable_fst)
  apply Measurable.ite (measurableSet_lt measurable_snd.snd.fst measurable_snd.snd.snd.snd)
    (by fun_prop)
  exact Measurable.ite (measurableSet_eq_fun measurable_snd.snd.fst measurable_snd.snd.snd.snd)
    (measurable_subtype_coe.comp measurable_snd.fst) measurable_const

private theorem comparisonScore_family {n : ℕ} : Family (fun p : Agent n × Point × Point × ℝ =>
    comparisonScore p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold comparisonScore
  refine family_bind_context ?_ ?_
  · exact eval_family measurable_fst measurable_snd.fst
  · refine family_bind_context ?_ ?_
    · exact eval_family measurable_fst.fst measurable_fst.snd.snd.fst
    · apply family_done
      exact observedScore_measurable.comp (measurable_fst.fst.snd.fst.prodMk
        (measurable_fst.fst.snd.snd.fst.prodMk (measurable_fst.fst.snd.snd.snd.prodMk
          (measurable_fst.snd.prodMk measurable_snd))))

private theorem rowFromKnownMarks_family {n : ℕ} {X : Type} [MeasurableSpace X]
    {s : X → Subsistence n} {j : X → ℕ} {p q : X → Agent n} {known : X → Finset (Agent n)}
    {marks : X → Agent n → Point} {values : X → Agent n → ℝ} {amount : X → ℝ}
    (hs : Measurable s) (hj : Measurable j) (hp : Measurable p) (hq : Measurable q)
    (hk : Measurable known) (hm : Measurable marks) (hv : Measurable values) (ha : Measurable amount) :
    Family (fun x => rowFromKnownMarks (s x) (j x) (p x) (q x) (known x) (marks x) (values x) (amount x)) := by
  classical
  let mP : X → Point := fun x => marks x (p x)
  let mQ : X → Point := fun x => marks x (q x)
  have hmP : Measurable mP := measurable_agent_lookup.comp (hm.prodMk hp)
  have hmQ : Measurable mQ := measurable_agent_lookup.comp (hm.prodMk hq)
  have hRoster := subs_roster.comp hs
  have hKey := measurable_sdiff.comp (hRoster.prodMk hk)
  have hQuery (i : Agent n) : Family (fun x => comparisonScore i (min (mP x) (mQ x))
      (max (mP x) (mQ x)) (values x i - amount x)) :=
    family_comp comparisonScore_family (measurable_const.prodMk ((hmP.min hmQ).prodMk ((hmP.max hmQ).prodMk
      (((measurable_pi_apply i).comp hv).sub ha))))
  have hCast : Measurable (fun x => fun i => (marks x i : ℝ)) :=
    Measurable.of_eval (fun i => measurable_subtype_coe.comp ((measurable_pi_apply i).comp hm))
  unfold rowFromKnownMarks
  apply family_bind_context (family_queryAgents_by hQuery hKey (fun r => r.sort (· ≤ ·)) hCast)
  apply family_done
  have hP : Measurable (fun z : X × (Agent n → ℝ) => (s z.1).roster.filter
      (fun i => markRank i (z.2 i) < markRank (p z.1) (mP z.1))) :=
    measurable_finite_filter (hRoster.comp measurable_fst) (fun i => measurable_markRank_lt
      measurable_const (hp.comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
      (measurable_subtype_coe.comp (hmP.comp measurable_fst)))
  have hQ : Measurable (fun z : X × (Agent n → ℝ) => (s z.1).roster.filter
      (fun i => markRank i (z.2 i) < markRank (q z.1) (mQ z.1))) :=
    measurable_finite_filter (hRoster.comp measurable_fst) (fun i => measurable_markRank_lt
      measurable_const (hq.comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
      (measurable_subtype_coe.comp (hmQ.comp measurable_fst)))
  exact ranked_mk.comp ((hj.comp measurable_fst).prodMk ((hmP.comp measurable_fst).prodMk
    ((hmQ.comp measurable_fst).prodMk (hP.prodMk hQ))))

private theorem queryRankedRow_family {n : ℕ} {X : Type} [MeasurableSpace X]
    {s : X → Subsistence n} {t : X → ℝ} {e : X → Agent n → ℝ} {p q : X → Agent n} {j : X → ℕ}
    (hs : Measurable s) (ht : Measurable t) (he : Measurable e) (hp : Measurable p) (hq : Measurable q)
    (hj : Measurable j) :
    Family (fun x => queryRankedRow (s x) (t x) (e x) (p x) (q x) (j x)) := by
  let amount : X → ℝ := fun x => ((s x).roster.card - j x : ℕ) * t x
  let known : X → Finset (Agent n) := fun x => {p x, q x}
  have ha : Measurable amount := by dsimp [amount]; fun_prop
  have hk : Measurable known := (measurable_of_finite (fun z : Agent n × Agent n =>
    ({z.1, z.2} : Finset (Agent n)))).comp (hp.prodMk hq)
  unfold queryRankedRow
  apply family_bind_context (family_comp querySuffixMarks_family
    ((subs_interval.comp hs).prodMk (he.prodMk (ha.prodMk hk))))
  exact rowFromKnownMarks_family (hs.comp measurable_fst) (hj.comp measurable_fst)
    (hp.comp measurable_fst) (hq.comp measurable_fst) (hk.comp measurable_fst) measurable_snd
    (he.comp measurable_fst) (ha.comp measurable_fst)

private theorem bisectRows_family {n : ℕ} (fuel : ℕ) : ∀ {X : Type} [MeasurableSpace X]
    {query : X → ℕ → IntervalProgram n (RankedRow n)},
    (∀ j, Family (fun x => query x j)) →
    ∀ {lo hi : X → RankedRow n}, Measurable lo → Measurable hi →
    Family (fun x => bisectRows (query x) fuel (lo x) (hi x)) := by
  induction fuel with
  | zero => intro X _ query hQuery lo hi hlo hhi; exact family_done _ (hlo.prodMk hhi)
  | succ fuel ih =>
    intro X _ query hQuery lo hi hlo hhi
    simp only [bisectRows]
    refine family_ite (measurable_le_condition ((ranked_index.comp hhi).prodMk
      ((ranked_index.comp hlo).add_const 1))) (family_done _ (hlo.prodMk hhi)) ?_
    have hMid : Measurable (fun x => ((lo x).index + (hi x).index) / 2) :=
      (Measurable.of_discrete : Measurable (fun a : ℕ => a / 2)).comp
        ((ranked_index.comp hlo).add (ranked_index.comp hhi))
    refine family_bind_context (family_countable hQuery hMid) ?_
    · have hLabel : MeasurableSet {p : X × RankedRow n | p.2.label = true} :=
        (ranked_label.comp measurable_snd) (measurableSet_singleton true)
      exact family_ite hLabel
        (ih (fun j => family_comp (hQuery j) measurable_fst) (hlo.comp measurable_fst) measurable_snd)
        (ih (fun j => family_comp (hQuery j) measurable_fst) measurable_snd (hhi.comp measurable_fst))

private theorem bisectRows_variable {n : ℕ} {X : Type} [MeasurableSpace X]
    {query : X → ℕ → IntervalProgram n (RankedRow n)} (hQuery : ∀ j, Family (fun x => query x j))
    {fuel : X → ℕ} (hFuel : Measurable fuel)
    {lo hi : X → RankedRow n} (hLo : Measurable lo) (hHi : Measurable hi) :
    Family (fun x => bisectRows (query x) (fuel x) (lo x) (hi x)) :=
  family_countable (fun k => bisectRows_family k hQuery hLo hHi) hFuel

private theorem bracketRows_family {n : ℕ} (fuel : ℕ) : ∀ {X : Type} [MeasurableSpace X]
    {query : X → ℕ → IntervalProgram n (RankedRow n)},
    (∀ j, Family (fun x => query x j)) →
    ∀ {l u distance : X → ℕ}, Measurable l → Measurable u → Measurable distance →
    ∀ {lo hi : X → RankedRow n}, Measurable lo → Measurable hi →
    Family (fun x => bracketRows (query x) (l x) (u x) fuel (distance x) (lo x) (hi x)) := by
  induction fuel with
  | zero =>
    intro X _ query hQuery l u distance hl hu hd lo hi hlo hhi
    exact bisectRows_variable hQuery
      ((Measurable.of_discrete : Measurable (Nat.clog 2)).comp
        ((ranked_index.comp hhi).sub (ranked_index.comp hlo))) hlo hhi
  | succ fuel ih =>
    intro X _ query hQuery l u distance hl hu hd lo hi hlo hhi
    let nextLo : X → ℕ := fun x => l x + distance x
    let nextHi : X → ℕ := fun x => u x - distance x
    have hNextLo : Measurable nextLo := hl.add hd
    have hNextHi : Measurable nextHi := hu.sub hd
    simp only [bracketRows]
    refine family_ite (measurable_le_condition ((ranked_index.comp hhi).prodMk
      ((ranked_index.comp hlo).add_const 1))) (family_done _ (hlo.prodMk hhi)) ?_
    refine family_ite (measurable_le_condition (hNextHi.prodMk hNextLo))
      (bisectRows_variable hQuery ((Measurable.of_discrete : Measurable (Nat.clog 2)).comp
        ((ranked_index.comp hhi).sub (ranked_index.comp hlo))) hlo hhi) ?_
    refine family_bind_context (f := fun x => query x (nextLo x)) (family_countable hQuery hNextLo) ?_
    have hLabel : MeasurableSet {p : X × RankedRow n | p.2.label = true} :=
      (ranked_label.comp measurable_snd) (measurableSet_singleton true)
    let hQuery₁ (j : ℕ) := family_comp (hQuery j) (measurable_fst : Measurable (Prod.fst : X × RankedRow n → X))
    refine family_ite hLabel ?_ ?_
    · exact bisectRows_variable hQuery₁ ((Measurable.of_discrete : Measurable (Nat.clog 2)).comp
        (ranked_index.comp measurable_snd |>.sub (ranked_index.comp (hlo.comp measurable_fst))))
        (hlo.comp measurable_fst) measurable_snd
    · apply family_bind_context (family_comp (family_countable hQuery hNextHi) measurable_fst)
      have hRLabel : MeasurableSet {p : (X × RankedRow n) × RankedRow n | p.2.label = true} :=
        (ranked_label.comp measurable_snd) (measurableSet_singleton true)
      let hQuery₂ (j : ℕ) := family_comp (hQuery₁ j)
        (measurable_fst : Measurable (Prod.fst : (X × RankedRow n) × RankedRow n → X × RankedRow n))
      refine family_ite hRLabel ?_ ?_
      · exact ih hQuery₂ (hl.comp measurable_fst.fst) (hu.comp measurable_fst.fst)
          ((hd.comp measurable_fst.fst).const_mul 2) measurable_fst.snd measurable_snd
      · exact bisectRows_variable hQuery₂ ((Measurable.of_discrete : Measurable (Nat.clog 2)).comp
          ((ranked_index.comp (hhi.comp measurable_fst.fst)).sub (ranked_index.comp measurable_snd)))
          measurable_snd (hhi.comp measurable_fst.fst)

private theorem measurable_firstMark {n : ℕ} (r : Finset (Agent n)) : Measurable
    (fun p : Point × (Agent n → Point) => (insert p.1 (r.image p.2)).min' ⟨p.1, by simp⟩) := by
  classical
  apply measurable_of_Ioi
  intro a
  have hEq : (fun p : Point × (Agent n → Point) => (insert p.1 (r.image p.2)).min' ⟨p.1, by simp⟩) ⁻¹' Ioi a =
      {p | a < p.1} ∩ ⋂ i : r, {p | a < p.2 i} := by
    ext p
    simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h
      refine ⟨h.trans_le (Finset.min'_le _ _ (by simp)), fun i => ?_⟩
      exact h.trans_le (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)))
    · rintro ⟨he, hi⟩
      have hm := Finset.min'_mem (insert p.1 (r.image p.2)) ⟨p.1, by simp⟩
      rcases Finset.mem_insert.mp hm with same | member
      · rwa [same]
      · obtain ⟨i, his, same⟩ := Finset.mem_image.mp member
        rw [← same]
        exact hi ⟨i, his⟩
  rw [hEq]
  exact (measurableSet_lt measurable_const measurable_fst).inter (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const ((measurable_pi_apply (i : Agent n)).comp measurable_snd))

private theorem measurable_prefixSplit {n : ℕ} (r : Finset (Agent n)) (hr : r.Nonempty) :
    Measurable (fun p : Subsistence n × (Agent n → Point) => prefixSplit {p.1 with full := r} hr p.2) := by
  classical
  let X := Subsistence n × (Agent n → Point)
  let first : X → Point := fun p => (insert p.1.separator (r.image p.2)).min' ⟨p.1.separator, by simp⟩
  let winners : X → Finset (Agent n) := fun p => r.filter (fun i => p.2 i = first p)
  let owner : X → Agent n := fun p => if h : (winners p).Nonempty then (winners p).min' h else r.min' hr
  let parts : X → Interval × Interval := fun p => Fallback.splitInterval p.1.interval (first p)
  have hFirst : Measurable first := (measurable_firstMark r).comp
    ((subs_separator.comp measurable_fst).prodMk measurable_snd)
  have hWinners : Measurable winners := measurable_finite_filter measurable_const fun i =>
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) hFirst
  have hOwner : Measurable owner := (measurable_of_finite (fun w : Finset (Agent n) =>
      if h : w.Nonempty then w.min' h else r.min' hr)).comp hWinners
  have hParts : Measurable parts := measurable_splitInterval.comp
    ((subs_interval.comp measurable_fst).prodMk hFirst)
  have hRemain : Measurable (fun p : X => (r ∪ p.1.remaining).erase (owner p)) :=
    measurable_erase.comp (((measurable_of_finite (fun a : Finset (Agent n) => r ∪ a)).comp
      (subs_remaining.comp measurable_fst)).prodMk hOwner)
  exact hOwner.prodMk (hParts.fst.prodMk (subs_mk.comp (hParts.snd.prodMk
    ((subs_interval.comp measurable_fst).snd.fst.prodMk (hRemain.prodMk measurable_const)))))

private theorem allocatePrefix_family {n : ℕ} : Family (fun p : Subsistence n × ℝ => allocatePrefix p.1 p.2) := by
  classical
  let X := Subsistence n × ℝ
  let f (r : Finset (Agent n)) (p : X) : IntervalProgram n (Option (Agent n × Interval × Subsistence n)) :=
    if hr : r.Nonempty then
      (IntervalProgram.queryAgents (fun i => prefixShareMark i p.1.interval.1 p.1.separator p.2)
        (r.sort (· ≤ ·)) (fun _ => p.1.separator)).bind fun marks =>
          .done (some (prefixSplit {p.1 with full := r} hr marks))
    else .done none
  have h (r : Finset (Agent n)) : Family (f r) := by
    by_cases hr : r.Nonempty
    · simp only [f, dite_eq_left hr]
      have hQuery (i : Agent n) : Family (fun p : X => prefixShareMark i p.1.interval.1 p.1.separator p.2) :=
        family_comp prefixShareMark_family (measurable_const.prodMk ((subs_interval.comp measurable_fst).fst.prodMk
          ((subs_separator.comp measurable_fst).prodMk measurable_snd)))
      have hCurrent : Measurable (fun p : X => fun _ : Agent n => p.1.separator) :=
        Measurable.of_eval fun _ => subs_separator.comp measurable_fst
      refine family_bind_context (family_queryAgents hQuery (r.sort (· ≤ ·)) hCurrent) ?_
      exact family_done _ (measurable_some.comp ((measurable_prefixSplit r hr).comp
        (measurable_fst.fst.prodMk measurable_snd)))
    · simp only [f, dite_eq_right hr]
      exact family_done _ measurable_const
  have hFinal := family_countable h (subs_full.comp (measurable_fst : Measurable (Prod.fst : X → Subsistence n)))
  convert hFinal using 1
  funext ⟨s, t⟩
  cases s
  rfl

private theorem prepareRanks_family {n : ℕ} : Family (fun p : Subsistence n × ℝ × ℕ => prepareRanks p.1 p.2.1 p.2.2) := by
  classical
  let X := Subsistence n × ℝ × ℕ
  let Values := Agent n → ℝ
  let Marks := Agent n → Point
  let Y := X × Values
  let Z := Y × Marks
  let W := Z × Marks
  let U := W × Agent n
  let shortlist : X → Finset (Agent n) := fun p => ((p.1.full.sort (· ≤ ·)).take (2 * p.2.2 + 1)).toFinset
  let high : X → ℕ := fun p => p.1.roster.card - p.2.2
  let lowAmount : X → ℝ := fun p => ((p.1.roster.card - p.2.2 : ℕ) : ℝ) * p.2.1
  let highAmount : X → ℝ := fun p => ((p.1.roster.card - high p : ℕ) : ℝ) * p.2.1
  have hShort : Measurable shortlist :=
    (Measurable.of_discrete : Measurable (fun p : Finset (Agent n) × ℕ =>
      ((p.1.sort (· ≤ ·)).take (2 * p.2 + 1)).toFinset)).comp
      ((subs_full.comp measurable_fst).prodMk measurable_snd.snd)
  have hCard : Measurable (fun p : X => p.1.roster.card) :=
    measurable_set_card.comp (subs_roster.comp measurable_fst)
  have hHigh : Measurable high := hCard.sub measurable_snd.snd
  have hLowAmount : Measurable lowAmount := ((Measurable.of_discrete : Measurable (fun k : ℕ => (k : ℝ))).comp hHigh).mul measurable_snd.fst
  have hHighAmount : Measurable highAmount :=
    ((Measurable.of_discrete : Measurable (fun k : ℕ => (k : ℝ))).comp (hCard.sub hHigh)).mul measurable_snd.fst
  let retained : Z → Finset (Agent n) := fun p =>
    ((orderByMark (shortlist p.1.1) p.2).take (p.1.1.2.2 + 1)).toFinset
  have hRetain : Measurable retained :=
    (Measurable.of_discrete : Measurable (fun p : List (Agent n) × ℕ =>
      (p.1.take (p.2 + 1)).toFinset)).comp ((measurable_orderByMark.comp
        ((hShort.comp measurable_fst.fst).prodMk measurable_snd)).prodMk measurable_fst.fst.snd.snd)
  let pick : W → Option (Agent n) := fun p => (orderByMark (retained p.1) p.2).getLast?
  have hPick : Measurable pick :=
    (Measurable.of_discrete : Measurable (@List.getLast? (Agent n))).comp
      (measurable_orderByMark.comp ((hRetain.comp measurable_fst).prodMk measurable_snd))
  let remain : U → Finset (Agent n) := fun p => (retained p.1.1).erase p.2
  have hRemain : Measurable remain :=
    measurable_erase.comp ((hRetain.comp measurable_fst.fst).prodMk measurable_snd)
  let finish (r : Finset (Agent n)) (p : U) : IntervalProgram n (Option (RankSetup n)) :=
    if hr : r.Nonempty then
      let q := r.min' hr
      (rowFromKnownMarks p.1.1.1.1.1 p.1.1.1.1.2.2 p.2 q (retained p.1.1) p.1.2
        p.1.1.1.2 (lowAmount p.1.1.1.1)).bind fun lo =>
        (rowFromKnownMarks p.1.1.1.1.1 (high p.1.1.1.1) p.2 q (shortlist p.1.1.1.1)
          p.1.1.2 p.1.1.1.2 (highAmount p.1.1.1.1)).bind fun hi =>
          .done (some ⟨p.2, q, p.1.1.1.2, lo, hi⟩)
    else .done none
  have hFinish (r : Finset (Agent n)) : Family (finish r) := by
    by_cases hr : r.Nonempty
    · simp only [finish, dite_eq_left hr]
      have hf : Measurable (fun p : U => p.1.1.1.1) := measurable_fst.fst.fst.fst
      have hS : Measurable (fun p : U => p.1.1.1.1.1) := hf.fst
      have hE : Measurable (fun p : U => p.1.1.1.2) := measurable_fst.fst.fst.snd
      have hMarks : Measurable (fun p : U => p.1.1.2) := measurable_fst.fst.snd
      apply family_bind_context (rowFromKnownMarks_family hS hf.snd.snd measurable_snd measurable_const
        (hRetain.comp measurable_fst.fst) measurable_fst.snd hE (hLowAmount.comp hf))
      apply family_bind_context (family_comp (rowFromKnownMarks_family hS (hHigh.comp hf) measurable_snd measurable_const
        (hShort.comp hf) hMarks hE (hHighAmount.comp hf))
        (measurable_fst : Measurable (Prod.fst : U × RankedRow n → U)))
      exact family_done _ (measurable_some.comp (setup_mk.comp (measurable_fst.fst.snd.prodMk
        (measurable_const.prodMk ((hE.comp measurable_fst.fst).prodMk
          (measurable_fst.snd.prodMk measurable_snd))))))
    · simp only [finish, dite_eq_right hr]
      exact family_done _ measurable_const
  have hOption : Family (fun p : W × Option (Agent n) => match p.2 with
      | none => .done (none : Option (RankSetup n))
      | some i => finish (remain (p.1, i)) (p.1, i)) := by
    apply family_option
    · exact family_done _ measurable_const
    · exact family_countable hFinish hRemain
  have hLast : Family (fun p : W => (match pick p with
      | none => .done (none : Option (RankSetup n))
      | some i => finish (remain (p, i)) (p, i))) :=
    family_comp hOption (measurable_id.prodMk hPick)
  have hSecond : Family (fun p : Z => querySuffixMarks p.1.1.1.interval p.1.2
      (lowAmount p.1.1) (retained p)) :=
    family_comp querySuffixMarks_family ((subs_interval.comp measurable_fst.fst.fst).prodMk
      (measurable_fst.snd.prodMk ((hLowAmount.comp measurable_fst.fst).prodMk hRetain)))
  have hFirst : Family (fun p : Y => querySuffixMarks p.1.1.interval p.2
      (highAmount p.1) (shortlist p.1)) :=
    family_comp querySuffixMarks_family ((subs_interval.comp measurable_fst.fst).prodMk
      (measurable_snd.prodMk ((hHighAmount.comp measurable_fst).prodMk (hShort.comp measurable_fst))))
  exact family_bind_context (family_comp readEndValues_family measurable_fst)
    (family_bind_context hFirst (family_bind_context hSecond hLast))

private theorem measurable_splitFromRows {n : ℕ} : Measurable
    (fun p : Subsistence n × Agent n × Agent n × RankedRow n × RankedRow n =>
      splitFromRows p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  classical
  let X := Subsistence n × Agent n × Agent n × RankedRow n × RankedRow n
  let order : X → Prop := fun p => markRank p.2.2.1 (p.2.2.2.1.secondMark : ℝ) <
    markRank p.2.1 (p.2.2.2.1.firstMark : ℝ)
  let left : X → Subsistence n × Subsistence n := fun p => childInstances p.1 p.2.1 p.2.2.1
    p.2.2.2.1.index p.2.2.2.1.firstMark p.2.2.2.2.firstMark p.2.2.2.1.firstBefore p.2.2.2.2.firstBefore
  let right : X → Subsistence n × Subsistence n := fun p => childInstances p.1 p.2.2.1 p.2.1
    p.2.2.2.1.index p.2.2.2.1.secondMark p.2.2.2.2.secondMark p.2.2.2.1.secondBefore p.2.2.2.2.secondBefore
  have hP : Measurable (fun p : X => p.2.1) := measurable_snd.fst
  have hQ : Measurable (fun p : X => p.2.2.1) := measurable_snd.snd.fst
  have hLo : Measurable (fun p : X => p.2.2.2.1) := measurable_snd.snd.snd.fst
  have hHi : Measurable (fun p : X => p.2.2.2.2) := measurable_snd.snd.snd.snd
  have hOrder : MeasurableSet {p | order p} := measurable_markRank_lt hQ hP
    (measurable_subtype_coe.comp (ranked_secondMark.comp hLo))
    (measurable_subtype_coe.comp (ranked_firstMark.comp hLo))
  have hLeft : Measurable left := childInstances_measurable.comp (measurable_fst.prodMk
    (hP.prodMk (hQ.prodMk ((ranked_index.comp hLo).prodMk
      ((ranked_firstMark.comp hLo).prodMk ((ranked_firstMark.comp hHi).prodMk
        ((ranked_firstBefore.comp hLo).prodMk (ranked_firstBefore.comp hHi))))))))
  have hRight : Measurable right := childInstances_measurable.comp (measurable_fst.prodMk
    (hQ.prodMk (hP.prodMk ((ranked_index.comp hLo).prodMk
      ((ranked_secondMark.comp hLo).prodMk ((ranked_secondMark.comp hHi).prodMk
        ((ranked_secondBefore.comp hLo).prodMk (ranked_secondBefore.comp hHi))))))))
  let decideOrder : DecidablePred order := fun p => Classical.propDecidable (order p)
  convert @Measurable.ite _ _ _ _ _ _ order decideOrder hOrder hLeft hRight using 1
  funext p
  by_cases h : order p <;> simp [order, left, right, splitFromRows, h] at *

private theorem splitSubsistence_family {n : ℕ} : Family
    (fun p : Subsistence n × ℝ × ℕ => splitSubsistence p.1 p.2.1 p.2.2) := by
  let X := Subsistence n × ℝ × ℕ
  let Y := X × RankSetup n
  unfold splitSubsistence
  apply family_bind_context prepareRanks_family
  apply family_option (X := X) (α := RankSetup n) (β := Subsistence n × Subsistence n)
  · exact family_done _ (measurable_fst.prodMk measurable_fst)
  · let queries (p : Y) (j : ℕ) := queryRankedRow p.1.1 p.1.2.1 p.2.endValues p.2.p p.2.q j
    have hQuery (j : ℕ) : Family (fun p => queries p j) :=
      queryRankedRow_family measurable_fst.fst measurable_fst.snd.fst (setup_endValues.comp measurable_snd)
        (setup_p.comp measurable_snd) (setup_q.comp measurable_snd) measurable_const
    have hLo : Measurable (fun p : Y => p.1.2.2) := measurable_fst.snd.snd
    have hSize : Measurable (fun p : Y => p.1.1.roster.card) :=
      measurable_set_card.comp (subs_roster.comp measurable_fst.fst)
    have hHi := hSize.sub hLo
    have hFuel := ((Measurable.of_discrete : Measurable (Nat.clog 2)).comp hSize).add_const 1
    have hBracket : Family (fun p : Y => bracketRows (queries p) p.1.2.2 (p.1.1.roster.card - p.1.2.2)
          (Nat.clog 2 p.1.1.roster.card + 1) 1 p.2.low p.2.high) :=
      family_countable (fun f => bracketRows_family f hQuery hLo hHi measurable_const
        (setup_low.comp measurable_snd) (setup_high.comp measurable_snd)) hFuel
    exact family_bind_context hBracket (family_done _ (measurable_splitFromRows.comp
      (measurable_fst.fst.fst.prodMk ((setup_p.comp measurable_fst.snd).prodMk
        ((setup_q.comp measurable_fst.snd).prodMk measurable_snd)))))

private theorem lateEarlyOn_family {n : ℕ} (fuel : ℕ) :
    Family (fun p : Subsistence n × ℝ => lateEarlyOn p.2 fuel p.1) := by
  classical
  let X := Subsistence n × ℝ
  induction fuel with
  | zero => exact family_done _ measurable_const
  | succ fuel ih =>
    let f (r : Finset (Agent n)) (p : X) : IntervalProgram n (Division n) :=
      if hr : r.Nonempty then
        if r.card = 1 then .done (LocalDivision.singleton (r.min' hr) p.1.interval)
        else if 3 ≤ p.1.full.card then
          (splitSubsistence p.1 p.2 1).bind fun (left, right) =>
            (lateEarlyOn p.2 fuel left).bind fun a =>
              (lateEarlyOn p.2 fuel right).bind fun b => .done (Concatenation.append a b)
        else
          (allocatePrefix p.1 p.2).bind fun
            | none => .done ⟨0, Fin.elim0⟩
            | some (i, I, rest) => (lateEarlyOn p.2 fuel rest).bind fun b =>
                .done (Concatenation.append (LocalDivision.singleton i I) b)
      else .done ⟨0, Fin.elim0⟩
    have hCases (r : Finset (Agent n)) : Family (f r) := by
      by_cases hr : r.Nonempty
      · simp only [f, dite_eq_left hr]
        by_cases hOne : r.card = 1
        · simp only [ite_eq_left hOne]
          exact family_done _ (measurable_localSingleton.comp
            (measurable_const.prodMk (subs_interval.comp measurable_fst)))
        · simp only [ite_eq_right hOne]
          have hFull : MeasurableSet {p : X | 3 ≤ p.1.full.card} :=
            measurable_le_condition (measurable_const.prodMk
              (measurable_set_card.comp (subs_full.comp measurable_fst)))
          refine family_ite hFull ?_ ?_
          · apply family_bind_context (family_comp splitSubsistence_family
              (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
            have hLeft : Family (fun p : X × (Subsistence n × Subsistence n) =>
                lateEarlyOn p.1.2 fuel p.2.1) :=
              family_comp ih (measurable_snd.fst.prodMk measurable_fst.snd)
            have hRight : Family (fun p : (X × (Subsistence n × Subsistence n)) × Division n =>
                lateEarlyOn p.1.1.2 fuel p.1.2.2) :=
              family_comp ih (measurable_fst.snd.snd.prodMk measurable_fst.fst.snd)
            apply family_bind_context hLeft
            apply family_bind_context hRight
            exact family_done _ (Concatenation.measurable_append.comp (measurable_fst.snd.prodMk measurable_snd))
          · apply family_bind_context allocatePrefix_family
            apply family_option
            · exact family_done _ measurable_const
            · have hRest : Family (fun p : X × (Agent n × Interval × Subsistence n) =>
                   lateEarlyOn p.1.2 fuel p.2.2.2) :=
                 family_comp ih (measurable_snd.snd.snd.prodMk measurable_fst.snd)
              apply family_bind_context hRest
              exact family_done _ (Concatenation.measurable_append.comp
                ((measurable_localSingleton.comp (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.fst)).prodMk
                  measurable_snd))
      · simp only [f, dite_eq_right hr]
        exact family_done _ measurable_const
    exact family_countable hCases (subs_roster.comp measurable_fst)

theorem lateEarly_measurable {n : ℕ} :
    MeasurableIntervalProgram.Family (fun p : Subsistence n × ℝ => lateEarly p.1 p.2) :=
  family_countable lateEarlyOn_family (measurable_set_card.comp (subs_roster.comp measurable_fst))

end FairDivision.Cake.LateEarly
