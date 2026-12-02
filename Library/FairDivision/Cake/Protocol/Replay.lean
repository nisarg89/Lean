import FairDivision.Cake.Model
import Mathlib.MeasureTheory.Measure.Prod

/-! # Deterministic replay and measurability of the Robertson–Webb runner -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024

noncomputable section

namespace FairDivision.Cake
namespace Replay

open MeasureTheory Set
open scoped ENNReal

theorem monotone_queryCount_runFrom {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (initial : RunState n) :
    Monotone (fun t : ℕ => (p.runFrom profile policy seed initial t).queryCount) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [Protocol.runFrom]
  cases p.runFrom profile policy seed initial t with
  | returned => exact le_rfl
  | running h transcript d =>
    simp only [Protocol.advance, RunState.queryCount]
    cases p.next h with
    | inl req => cases req <;> exact Nat.le_succ _
    | inr action => cases action <;> exact le_rfl

theorem runFrom_return_absorbing {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (initial : RunState n)
    {t u : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.runFrom profile policy seed initial t = .returned h D q) (htu : t ≤ u) :
    p.runFrom profile policy seed initial u = .returned h D q := by
  induction u, htu using Nat.le_induction with
  | base => exact ht
  | succ _ _ ih => rw [Protocol.runFrom, ih, Protocol.advance]

theorem queryCost_of_return {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.run profile policy seed t = .returned h D q) :
    p.queryCost profile policy seed = (q : ℝ≥0∞) := by
  apply le_antisymm
  · refine iSup_le fun u => ?_
    rcases le_total u t with hut | htu
    · have hmono := monotone_queryCount_runFrom p profile policy seed
        (.running History.empty QueryHistory.empty 0) hut
      change (p.run profile policy seed u).queryCount ≤
        (p.run profile policy seed t).queryCount at hmono
      rw [ht] at hmono
      exact_mod_cast hmono
    · have hu : p.run profile policy seed u = .returned h D q :=
        runFrom_return_absorbing p profile policy seed _ ht htu
      rw [hu]
      exact le_rfl
  · have hle := le_iSup (fun u : ℕ => ((p.run profile policy seed u).queryCount : ℝ≥0∞)) t
    rwa [ht] at hle

/-- An absorbing successful return fixes the output at every stage observing a return. -/
theorem solves_sound_of_return {n : ℕ} (p : Protocol n) (kind : Kind)
    (accept : History n → Division n → Prop) (hp : p.Solves kind accept)
    {profile : Profile n} {policy : CutPolicy n} (hlegal : policy.Legal profile)
    {seed : Seed} {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.run profile policy seed t = .returned h D q) :
    D.Complete ∧ D.Proportional kind profile ∧ accept h D := by
  obtain ⟨u, h', D', q', hu, hD'⟩ := (hp profile policy hlegal).2 seed
  rcases le_total t u with htu | hut
  · have he := runFrom_return_absorbing p profile policy seed _ ht htu
    rw [← Protocol.run, hu] at he
    cases he
    exact hD'
  · have he := runFrom_return_absorbing p profile policy seed _ hu hut
    rw [← Protocol.run, ht] at he
    cases he
    exact hD'

theorem measurable_eval {n : ℕ} (profile : Profile n) :
    Measurable (fun q : EvalQuery n => (profile q.1).eval q.2.1 q.2.2) := by
  refine measurable_from_prod_countable_right fun i => ?_
  let s : Set ((Point × Point) × Point) := {z | z.1.1 ≤ z.2 ∧ z.2 ≤ z.1.2}
  have hs : MeasurableSet s :=
    (measurableSet_le (f := fun z : (Point × Point) × Point => z.1.1)
      (g := fun z => z.2) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (f := fun z : (Point × Point) × Point => z.2)
        (g := fun z => z.1.2) (by fun_prop) (by fun_prop))
  exact ENNReal.measurable_toReal.comp
    (measurable_measure_prodMk_left_finite (ν := (profile i).measure) hs)

abbrev StateCode (n : ℕ) := (History n × QueryHistory n × ℕ) ⊕ (History n × Division n × ℕ)

def stateCode {n : ℕ} : RunState n → StateCode n
  | .running h transcript draws => .inl (h, transcript, draws)
  | .returned h D queries => .inr (h, D, queries)

instance instMeasurableSpaceRunState {n : ℕ} : MeasurableSpace (RunState n) :=
  let h : MeasurableSpace (History n) := inferInstance
  let qh : MeasurableSpace (QueryHistory n) := inferInstance
  let div : MeasurableSpace (Division n) := inferInstance
  let nat : MeasurableSpace ℕ := inferInstance
  MeasurableSpace.comap (@stateCode n)
    (@Sum.instMeasurableSpace _ _ (h.prod (qh.prod nat)) (h.prod (div.prod nat)))

private theorem measurable_sigma_mk {ι : Type*} {X : ι → Type*}
    [m : ∀ i, MeasurableSpace (X i)] (i : ι) : Measurable (Sigma.mk i : X i → Sigma X) :=
  Measurable.of_le_map (iInf_le (fun j => (m j).map (Sigma.mk j)) i)

private theorem measurable_from_sigma {ι B : Type*} {X : ι → Type*}
    [m : ∀ i, MeasurableSpace (X i)] [MeasurableSpace B] {f : Sigma X → B}
    (hf : ∀ i, Measurable (f ∘ Sigma.mk i)) : Measurable f :=
  Measurable.of_comap_le (le_iInf fun i => MeasurableSpace.comap_le_iff_le_map.2 (hf i))

private theorem sigmaEmbedding {ι : Type*} {X : ι → Type*}
    [m : ∀ i, MeasurableSpace (X i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X i → Sigma X) := by
  classical
  have hi : Function.Injective (Sigma.mk i : X i → Sigma X) := fun _ _ h => by simpa using h
  refine ⟨hi, measurable_sigma_mk i, fun s hs => ?_⟩
  change MeasurableSet[⨅ j, (m j).map (Sigma.mk j)] (Sigma.mk i '' s)
  refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
  change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
  by_cases h : j = i
  · subst j
    simpa only [hi.preimage_image] using hs
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set (X j))) using 1
    ext x
    simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
    rintro ⟨y, _, he⟩
    exact h (congrArg Sigma.fst he).symm

theorem measurable_prod_sigma {A B ι : Type*} {X : ι → Type*}
    [MeasurableSpace A] [MeasurableSpace B] [∀ i, MeasurableSpace (X i)] [Countable ι]
    {f : A × Sigma X → B} (hf : ∀ i, Measurable (fun z : A × X i => f (z.1, ⟨i, z.2⟩))) :
    Measurable f := by
  intro s hs
  let e (i : ι) : A × X i → A × Sigma X := Prod.map id (Sigma.mk i)
  have he (i : ι) : MeasurableEmbedding (e i) := MeasurableEmbedding.id.prodMap (sigmaEmbedding i)
  have hpre : f ⁻¹' s = ⋃ i, e i '' ((f ∘ e i) ⁻¹' s) := by
    ext ⟨a, i, x⟩
    simp only [mem_preimage, mem_iUnion, mem_image, Function.comp_apply]
    exact ⟨fun h => ⟨i, (a, x), h, rfl⟩, fun ⟨j, z, hz, h⟩ => h ▸ hz⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i => (he i).measurableSet_image.2 (hf i hs)

theorem measurable_historyPush {E : Type*} [MeasurableSpace E] :
    Measurable (fun z : (Σ m : ℕ, Fin m → E) × E =>
      (⟨z.1.1 + 1, Fin.cons z.2 z.1.2⟩ : Σ m : ℕ, Fin m → E)) := by
  let swapPush (z : E × (Σ m : ℕ, Fin m → E)) : Σ m : ℕ, Fin m → E :=
    ⟨z.2.1 + 1, Fin.cons z.1 z.2.2⟩
  have h : Measurable swapPush := by
    refine measurable_prod_sigma ?_
    intro m
    apply (measurable_sigma_mk (m + 1)).comp
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (measurable_fst : Measurable (Prod.fst : E × (Fin m → E) → E))
    · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp
        (measurable_snd : Measurable (Prod.snd : E × (Fin m → E) → (Fin m → E)))
  exact h.comp measurable_swap

theorem measurable_prod_sum {A B C E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace E]
    {f : A × (B ⊕ C) → E}
    (hl : Measurable (fun z : A × B => f (z.1, .inl z.2)))
    (hr : Measurable (fun z : A × C => f (z.1, .inr z.2))) : Measurable f := by
  let l : A × B → A × (B ⊕ C) := Prod.map id Sum.inl
  let r : A × C → A × (B ⊕ C) := Prod.map id Sum.inr
  have hle : MeasurableEmbedding l := MeasurableEmbedding.id.prodMap
    ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩
  have hre : MeasurableEmbedding r := MeasurableEmbedding.id.prodMap
    ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩
  intro s hs
  have hpre : f ⁻¹' s = l '' ((f ∘ l) ⁻¹' s) ∪ r '' ((f ∘ r) ⁻¹' s) := by
    ext ⟨a, c⟩
    simp only [mem_preimage, mem_union, mem_image, Function.comp_apply]
    constructor
    · intro h
      cases c with
      | inl b => exact Or.inl ⟨(a, b), h, rfl⟩
      | inr c => exact Or.inr ⟨(a, c), h, rfl⟩
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩) <;> exact h ▸ hx
  rw [hpre]
  exact ((hle.measurableSet_image.2 (hl hs))).union (hre.measurableSet_image.2 (hr hs))

private abbrev RunningCode (n : ℕ) := History n × QueryHistory n × ℕ

private def advanceAction {n : ℕ} (profile : Profile n) (policy : CutPolicy n)
    (z : (Seed × RunningCode n) × Step n) : StateCode n :=
  let h := z.1.2.1
  let transcript := z.1.2.2.1
  let d := z.1.2.2.2
  match z.2 with
  | .inl (.inl req) =>
    let reply := (profile req.1).eval req.2.1 req.2.2
    .inl (h.push (.inl (req, reply)), transcript.push (.inl (req, reply)), d)
  | .inl (.inr req) =>
    let reply := policy.reply (transcript, req)
    .inl (h.push (.inr (.inl (req, reply))), transcript.push (.inr (req, reply)), d)
  | .inr (.inl _) => .inl (h.push (.inr (.inr (z.1.1 d))), transcript, d + 1)
  | .inr (.inr D) => .inr (h, D, transcript.1)

private theorem measurable_queryHistory_size {n : ℕ} :
    Measurable (fun h : QueryHistory n => h.1) :=
  measurable_from_sigma fun _ => measurable_const

private theorem measurable_advanceAction {n : ℕ} (profile : Profile n) (policy : CutPolicy n) :
    Measurable (advanceAction profile policy) := by
  have push : Measurable (fun z : History n × Event n => z.1.push z.2) := measurable_historyPush
  have tpush : Measurable (fun z : QueryHistory n × QueryEvent n => z.1.push z.2) :=
    measurable_historyPush
  have heval := measurable_eval profile
  have hreply := policy.measurable_reply
  have hsize := @measurable_queryHistory_size n
  have hdraw : Measurable (fun z : Seed × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hsucc : Measurable (fun d : ℕ => d + 1) := measurable_of_countable _
  apply measurable_prod_sum
  · apply measurable_prod_sum
    · let X := (Seed × RunningCode n) × EvalQuery n
      have hr : Measurable (fun z : X => (z.2, (profile z.2.1).eval z.2.2.1 z.2.2.2)) :=
        measurable_snd.prodMk (heval.comp measurable_snd)
      have hh : Measurable (fun z : X => z.1.2.1) := by fun_prop
      have ht : Measurable (fun z : X => z.1.2.2.1) := by fun_prop
      have hd : Measurable (fun z : X => z.1.2.2.2) := by fun_prop
      exact measurable_inl.comp ((push.comp (hh.prodMk (measurable_inl.comp hr))).prodMk
        ((tpush.comp (ht.prodMk (measurable_inl.comp hr))).prodMk hd))
    · let X := (Seed × RunningCode n) × CutQuery n
      have hh : Measurable (fun z : X => z.1.2.1) := by fun_prop
      have ht : Measurable (fun z : X => z.1.2.2.1) := by fun_prop
      have hd : Measurable (fun z : X => z.1.2.2.2) := by fun_prop
      have hr : Measurable (fun z : X => (z.2, policy.reply (z.1.2.2.1, z.2))) :=
        measurable_snd.prodMk (hreply.comp (ht.prodMk measurable_snd))
      exact measurable_inl.comp
        ((push.comp (hh.prodMk (measurable_inr.comp (measurable_inl.comp hr)))).prodMk
          ((tpush.comp (ht.prodMk (measurable_inr.comp hr))).prodMk hd))
  · apply measurable_prod_sum
    · let X := (Seed × RunningCode n) × Unit
      have hs : Measurable (fun z : X => z.1.1) := by fun_prop
      have hh : Measurable (fun z : X => z.1.2.1) := by fun_prop
      have ht : Measurable (fun z : X => z.1.2.2.1) := by fun_prop
      have hd : Measurable (fun z : X => z.1.2.2.2) := by fun_prop
      have hr := hdraw.comp (hs.prodMk hd)
      exact measurable_inl.comp
        ((push.comp (hh.prodMk (measurable_inr.comp (measurable_inr.comp hr)))).prodMk
          (ht.prodMk (hsucc.comp hd)))
    · let X := (Seed × RunningCode n) × Division n
      have hh : Measurable (fun z : X => z.1.2.1) := by fun_prop
      have ht : Measurable (fun z : X => z.1.2.2.1) := by fun_prop
      exact measurable_inr.comp (hh.prodMk (measurable_snd.prodMk (hsize.comp ht)))

private def fromStateCode {n : ℕ} : StateCode n → RunState n
  | .inl (h, transcript, draws) => .running h transcript draws
  | .inr (h, D, queries) => .returned h D queries

private theorem measurable_stateCode {n : ℕ} : Measurable (@stateCode n) := comap_measurable _

theorem measurable_family_advance {X : Type*} [MeasurableSpace X] {n : ℕ}
    (family : X → Protocol n)
    (hf : Measurable (fun z : X × History n => (family z.1).next z.2))
    (profile : Profile n) (policy : CutPolicy n) :
    Measurable (fun z : (X × Seed) × RunState n =>
      (family z.1.1).advance profile policy z.1.2 z.2) := by
  let advanceCode (z : (X × Seed) × StateCode n) : StateCode n :=
    stateCode ((family z.1.1).advance profile policy z.1.2 (fromStateCode z.2))
  have hc : Measurable advanceCode := by
    apply measurable_prod_sum
    · have harg : Measurable (fun z : (X × Seed) × RunningCode n => (z.1.1, z.2.1)) :=
        measurable_fst.fst.prodMk measurable_snd.fst
      have hr := (measurable_advanceAction profile policy).comp
        ((measurable_fst.snd.prodMk measurable_snd).prodMk (hf.comp harg))
      convert hr using 1
      ext ⟨⟨x, seed⟩, h, transcript, d⟩
      cases he : (family x).next h with
      | inl q => cases q <;> simp [advanceCode, fromStateCode, Protocol.advance, stateCode,
          advanceAction, he]
      | inr a => cases a <;> simp [advanceCode, fromStateCode, Protocol.advance, stateCode,
          advanceAction, he]
    · exact measurable_inr.comp measurable_snd
  apply measurable_comap_iff.2
  convert hc.comp (measurable_fst.prodMk (measurable_stateCode.comp measurable_snd)) using 1
  ext ⟨⟨x, seed⟩, u⟩
  cases u <;> rfl

theorem measurable_advance {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) :
    Measurable (fun us : Seed × RunState n => p.advance profile policy us.1 us.2) :=
  (measurable_family_advance (fun _ : Unit => p) (p.measurable_next.comp measurable_snd)
    profile policy).comp (((measurable_const (a := ())).prodMk measurable_fst).prodMk measurable_snd)

theorem measurable_runFrom {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (t : ℕ) :
    Measurable (fun us : Seed × RunState n => p.runFrom profile policy us.1 us.2 t) := by
  induction t with
  | zero => exact measurable_snd
  | succ t ih => exact (measurable_advance p profile policy).comp (measurable_fst.prodMk ih)

theorem measurable_queryCount {n : ℕ} : Measurable (@RunState.queryCount n) := by
  let count : StateCode n → ℕ := Sum.elim (fun z => z.2.1.1) (fun z => z.2.2)
  have hc : Measurable count :=
    (measurable_queryHistory_size.comp (by fun_prop)).sumElim (by fun_prop)
  convert hc.comp measurable_stateCode using 1
  ext u
  cases u <;> rfl

theorem measurable_queryCount_run {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (t : ℕ) :
    Measurable (fun seed : Seed => (p.run profile policy seed t).queryCount) :=
  measurable_queryCount.comp ((measurable_runFrom p profile policy t).comp
    (measurable_id.prodMk measurable_const))

theorem measurable_queryCost {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) : Measurable (p.queryCost profile policy) :=
  Measurable.iSup fun t =>
    (measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp
      (measurable_queryCount_run p profile policy t)

end Replay
end FairDivision.Cake
