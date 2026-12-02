import RandomizedProportionalCake.Upper.ProbeStage

/-!
# Replay of one executed probe batch

The incoming context and the cost of its fixed cell for each agent are
fixed. All randomness is the finite product on the batch's `4h` slots.
`ProbeStage` supplies the exact causal sampler; Mathlib's disjoint-coordinate
independence, `UniformChoice.executed_fiber_draw`, `ProbeTail` and `ProbeSelection`
then give the uniform-next law and rejection bound. No cursor or stopped
random block is used.
-/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.ProbeBatchReplay

open FairDivision.Cake

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev Ranks (h : ℕ) := Fin (4*h) → Point
abbrev Label (k h : ℕ) := Fin (4*h) → Agent k

def law (h : ℕ) : Measure (Ranks h) := Measure.pi (fun _ => (volume : Measure Point))

instance (h : ℕ) : IsProbabilityMeasure (law h) := by
  unfold law
  infer_instance

local instance {k : ℕ} : MeasurableSpace (List (Agent k)) := ⊤
local instance {k : ℕ} : DiscreteMeasurableSpace (List (Agent k)) :=
  inferInstanceAs (@DiscreteMeasurableSpace (List (Agent k)) ⊤)

private theorem measurable_by_label {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [MeasurableSpace β]
    {label : Ω → α} (hm : Measurable label) {f : α → Ω → β} (hf : ∀ a, Measurable (f a)) :
    Measurable (fun w => f (label w) w) := by
  intro s hs
  have he : (fun w => f (label w) w) ⁻¹' s = ⋃ a, label ⁻¹' {a} ∩ f a ⁻¹' s := by
    ext w
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hm (measurableSet_singleton a)).inter (hf a hs)

private theorem measurable_choose {k : ℕ} (n : ℕ) (pool : Finset (Agent k)) :
    Measurable (fun w : Fin n → Point => ProbeStage.chooseAgents pool (List.ofFn w)) := by
  induction n generalizing pool with
  | zero => simp [List.ofFn_zero, ProbeStage.chooseAgents]
  | succ n ih =>
    by_cases hp : pool.Nonempty
    · let head : (Fin (n+1) → Point) → Agent k := fun w => UniformChoice.draw pool hp (w 0)
      have hmHead : Measurable head :=
        (UniformChoice.measurable_draw pool hp).comp (measurable_pi_apply 0)
      have hmTail : Measurable (fun w : Fin (n+1) → Point => fun j : Fin n => w j.succ) :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ
      have hm := measurable_by_label hmHead (f := fun a w =>
        a :: ProbeStage.chooseAgents (pool.erase a) (List.ofFn fun j : Fin n => w j.succ))
        (fun a => (Measurable.of_discrete (f := List.cons a)).comp
          ((ih (pool.erase a)).comp hmTail))
      simpa [List.ofFn_succ, ProbeStage.chooseAgents, hp, head] using hm
    · simp [List.ofFn_succ, ProbeStage.chooseAgents, hp]

variable {k h : ℕ}

private theorem measurable_agents (c : ProbeStage.Context k h) : Measurable c.agents :=
  measurable_choose _ _

private def readSlot (c : ProbeStage.Context k h) (j : ℕ) (l : List (Agent k)) : Agent k :=
  (l[j]?).getD ⟨0, c.agents_pos⟩

theorem measurable_picked (c : ProbeStage.Context k h) (i : Fin (4*h)) :
    Measurable (fun w => c.picked w i) := by
  have hm := (Measurable.of_discrete (f := readSlot c i.val)).comp (measurable_agents c)
  convert hm using 1
  funext w
  have hi : i.val < (c.agents w).length := by simp [c.agents_length w]
  simp [readSlot, ProbeStage.Context.picked, List.get_eq_getElem, List.getElem?_eq_getElem hi]

/-- The finite label records earlier choices; later slots carry the fixed agent zero. -/
def labelAt (c : ProbeStage.Context k h) (i : ℕ) (w : Ranks h) : Label k h :=
  fun j => readSlot c j.val ((c.agents w).take i)

theorem measurable_prefix (c : ProbeStage.Context k h) (i : ℕ) : Measurable (labelAt c i) :=
  (Measurable.of_discrete (f := fun (l : List (Agent k)) (j : Fin (4*h)) =>
    readSlot c j.val (l.take i))).comp (measurable_agents c)

theorem measurable_prefix_joint (c : ProbeStage.Context k h) :
    Measurable (fun z : ℕ × Ranks h => labelAt c z.1 z.2) := by
  intro s hs
  have he : (fun z : ℕ × Ranks h => labelAt c z.1 z.2) ⁻¹' s =
      ⋃ i : ℕ, ({i} : Set ℕ) ×ˢ (labelAt c i ⁻¹' s) := by
    ext z
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod (measurable_prefix c i hs)

theorem measurable_joint_fiber (c : ProbeStage.Context k h) :
    MeasurableSet {z : (ℕ × Ranks h) × Label k h | labelAt c z.1.1 z.1.2 = z.2} :=
  measurableSet_eq_fun ((measurable_prefix_joint c).comp measurable_fst) measurable_snd

theorem prefix_eq_picked (c : ProbeStage.Context k h) (i : ℕ) (w : Ranks h)
    (j : Fin (4*h)) (hj : j.val < i) : labelAt c i w j = c.picked w j := by
  have hl : j.val < (c.agents w).length := by simp [c.agents_length w]
  simp [labelAt, readSlot, List.getElem?_take_of_lt hj, List.getElem?_eq_getElem hl,
    ProbeStage.Context.picked, List.get_eq_getElem]

private theorem take_ofFn_congr {α : Type*} {n i : ℕ} {f g : Fin n → α}
    (he : ∀ j : Fin n, j.val < i → f j = g j) :
    (List.ofFn f).take i = (List.ofFn g).take i := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    have hj' : j < min i n := by simpa only [List.length_take, List.length_ofFn] using hj
    simpa only [List.getElem_take, List.getElem_ofFn] using
      he ⟨j, hj'.trans_le (min_le_right _ _)⟩ (hj'.trans_le (min_le_left _ _))

private theorem prefix_congr (c : ProbeStage.Context k h) (i : ℕ) (w v : Ranks h)
    (he : ∀ j : Fin (4*h), j.val < i → w j = v j) : labelAt c i w = labelAt c i v := by
  have ht : (List.ofFn w).take i = (List.ofFn v).take i := take_ofFn_congr he
  have ha : (c.agents w).take i = (c.agents v).take i := by
    unfold ProbeStage.Context.agents
    rw [ProbeStage.chooseAgents_take, ProbeStage.chooseAgents_take, ht]
  unfold labelAt
  rw [ha]

def poolFor (c : ProbeStage.Context k h) (i : ℕ) (label : Label k h) : Finset (Agent k) :=
  ProbePool.available c.listed ((List.ofFn label).take i).toFinset

private theorem agents_ofFn (c : ProbeStage.Context k h) (w : Ranks h) :
    c.agents w = List.ofFn (fun j => c.picked w j) := by
  apply List.ext_getElem
  · simp [c.agents_length w]
  · intro j _ _
    simp [ProbeStage.Context.picked, List.get_eq_getElem]

theorem poolFor_prefix (c : ProbeStage.Context k h) (i : ℕ) (w : Ranks h) :
    poolFor c i (labelAt c i w) = c.poolAt w i := by
  unfold poolFor ProbeStage.Context.poolAt
  rw [agents_ofFn c w, take_ofFn_congr (prefix_eq_picked c i w)]

private def fillEarlier (i : Fin (4*h)) (z : Set.Iio i → Point) (j : Fin (4*h)) : Point :=
  if hj : j < i then z ⟨j, hj⟩ else ⟨0, by simp⟩

private theorem measurable_fillEarlier (i : Fin (4*h)) : Measurable (fillEarlier i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j < i
  · simpa [fillEarlier, hj] using (measurable_pi_apply (⟨j, hj⟩ : Set.Iio i))
  · simp [fillEarlier, hj, measurable_const]

theorem prefix_independent (c : ProbeStage.Context k h) (i : Fin (4*h)) :
    (labelAt c i.val) ⟂ᵢ[law h] (fun w => w i) := by
  have hind : iIndepFun (fun j (w : Ranks h) => w j) (law h) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hdis : Disjoint (Set.Iio i) ({i} : Set (Fin (4*h))) :=
    Set.disjoint_singleton_right.mpr (lt_irrefl i)
  have hpair := hind.indepFun_set (Set.Iio i) {i} hdis (fun j => measurable_pi_apply j)
  have hcomp := hpair.comp ((measurable_prefix c i.val).comp (measurable_fillEarlier i))
    (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Set (Fin (4*h)))))
  have he : (fun w : Ranks h => labelAt c i.val (fillEarlier i (fun j => w j.val))) =
      labelAt c i.val := by
    funext w
    apply prefix_congr
    intro j hj
    simp [fillEarlier, show j < i from hj]
  change (fun w : Ranks h => labelAt c i.val (fillEarlier i (fun j => w j.val)))
    ⟂ᵢ[law h] (fun w => w i) at hcomp
  rwa [he] at hcomp

def fiber (c : ProbeStage.Context k h) (i : ℕ) (label : Label k h) : Set (Ranks h) :=
  {w | labelAt c i w = label}

theorem measurable_fiber (c : ProbeStage.Context k h) (i : ℕ) (label : Label k h) :
    MeasurableSet (fiber c i label) := measurable_prefix c i (measurableSet_singleton label)

private theorem draw_congr {p q : Finset (Agent k)} (he : p = q)
    (hp : p.Nonempty) (hq : q.Nonempty) (rank : Point) :
    UniformChoice.draw p hp rank = UniformChoice.draw q hq rank := by
  subst q
  rfl

/-- Cross-multiplied so impossible prefix labels also satisfy the identity. -/
theorem next_factor (c : ProbeStage.Context k h) (i : Fin (4*h)) (label : Label k h)
    (s : Set (Agent k)) :
    law h (fiber c i.val label ∩ (fun w => c.picked w i) ⁻¹' s) =
      Measure.uniformOfFinset (poolFor c i.val label) s * law h (fiber c i.val label) := by
  by_cases he : (fiber c i.val label).Nonempty
  · obtain ⟨w, hw⟩ := he
    have hp : (poolFor c i.val label).Nonempty := by
      rw [← (show labelAt c i.val w = label from hw), poolFor_prefix]
      exact (c.next_agent w i).choose
    have hs : ∀ w ∈ (univ : Set (Ranks h)), labelAt c i.val w = label →
        c.picked w i = UniformChoice.draw (poolFor c i.val label) hp (w i) := by
      intro v _ hv
      obtain ⟨hp', he'⟩ := c.next_agent v i
      have hpool : poolFor c i.val label = c.poolAt v i.val := by
        rw [← hv, poolFor_prefix]
      exact he'.trans (draw_congr hpool.symm hp' hp _)
    have hi := (prefix_independent c i).comp
      (measurable_const.prodMk measurable_id : Measurable (fun a : Label k h => (true, a)))
      measurable_id
    have hexe : UniformChoice.executedHistory (univ : Set (Ranks h)) (labelAt c i.val) =
        fun v => (true, labelAt c i.val v) := by
      funext v
      simp [UniformChoice.executedHistory]
    have hie : (UniformChoice.executedHistory (univ : Set (Ranks h)) (labelAt c i.val))
        ⟂ᵢ[law h] (fun w => w i) := by
      rw [hexe]
      exact hi
    have hr := (measurePreserving_eval (fun _ : Fin (4*h) => (volume : Measure Point)) i).map_eq
    simpa only [fiber, univ_inter] using
      UniformChoice.executed_fiber_draw (law h) univ (labelAt c i.val)
        label (poolFor c i.val label) hp (fun v => v i) (fun v => c.picked v i)
        (measurable_pi_apply i) hr hie hs s MeasurableSet.of_discrete
  · rw [Set.not_nonempty_iff_eq_empty.1 he, empty_inter, measure_empty, mul_zero]

def bad (c : ProbeStage.Context k h) (cost : Agent k → ℝ) (i : ℕ) : Set (Ranks h) :=
  {w | ∃ hi : i < 4*h, c.picked w ⟨i, hi⟩ ∈ ProbePool.badAgents cost}

theorem batch_quarterLaw (c : ProbeStage.Context k h) (cost : Agent k → ℝ)
    (hn : ∀ a, 0 ≤ cost a) : ProbeTail.QuarterLaw (law h) univ (bad c cost) (4*h) := by
  apply ProbeTail.quarterLaw_of_prefix_fibers (law h) univ (bad c cost) (4*h) (labelAt c)
    MeasurableSet.univ (measurable_fiber c)
  · intro i hi j hj w v he
    have hj' : j < 4*h := hj.trans hi
    have hp : c.picked w ⟨j, hj'⟩ = c.picked v ⟨j, hj'⟩ := by
      rw [← prefix_eq_picked c i w ⟨j, hj'⟩ hj, ← prefix_eq_picked c i v ⟨j, hj'⟩ hj, he]
    simp [bad, hj', hp]
  · intro i hi label
    have hset : bad c cost i = (fun w => c.picked w ⟨i, hi⟩) ⁻¹' (↑(ProbePool.badAgents cost)) := by
      ext w
      simp [bad, hi]
    simp only [hset, univ_inter]
    change law h (fiber c i label ∩ (fun w => c.picked w ⟨i, hi⟩) ⁻¹'
      (↑(ProbePool.badAgents cost))) ≤ _ * law h (fiber c i label)
    rw [next_factor c ⟨i, hi⟩ label]
    apply mul_le_mul_of_nonneg_right _ zero_le
    have hcard : ((List.ofFn label).take i).toFinset.card ≤ i :=
      (List.toFinset_card_le _).trans (by simp [List.length_take])
    exact (ProbePool.executed_prefix cost hn c.agents_pos c.δ c.delta_nonneg c.delta_le_one
      c.listed _ c.listed_le c.reserved hcard hi).2

/-- For actual RW evaluation, `cost a` is `(profile a).eval c.left c.right`. -/
def run (c : ProbeStage.Context k h) (cost : Agent k → ℝ) (w : Ranks h) : ProbeStage.Batch k h :=
  ProbeStage.execute c w (fun j => cost (c.picked w j))

def rejected (c : ProbeStage.Context k h) (cost : Agent k → ℝ) (a γ : ℝ) : Set (Ranks h) :=
  {w | (run c cost w).decision a γ c.size_pos = false}

theorem measurable_rejected (c : ProbeStage.Context k h) (cost : Agent k → ℝ) (a γ : ℝ) :
    MeasurableSet (rejected c cost a γ) := by
  classical
  let decideLabel : Label k h → Bool := fun label =>
    if hp : Function.Injective label then
      let b : ProbeStage.Batch k h := ⟨c.left, c.right, c.ordered, ⟨label, hp⟩, cost ∘ label⟩
      b.decision a γ c.size_pos
    else false
  have hp : Measurable (fun w j => c.picked w j) := measurable_pi_iff.mpr (measurable_picked c)
  have hm := (Measurable.of_discrete (f := decideLabel)).comp hp
  have he : rejected c cost a γ = (fun w => decideLabel (fun j => c.picked w j)) ⁻¹' {false} := by
    ext w
    have hinj : Function.Injective (fun j => c.picked w j) := (c.picked w).injective
    simp [rejected, decideLabel, hinj, run, ProbeStage.execute, Function.comp_def]
  rw [he]
  exact hm (measurableSet_singleton false)

theorem rejected_bad_count (c : ProbeStage.Context k h) (cost : Agent k → ℝ)
    {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hb : ProbeMoments.baseSize γ a (ProbePool.meanCost cost) ≤ h) (w : Ranks h) (hw : w ∈ rejected c cost a γ) :
    3*h+1 ≤ ProbeSchedule.badCount (bad c cost) h w := by
  classical
  let b := run c cost w
  have hr := (b.rejected_iff a γ c.size_pos).mp hw
  exact ProbeSelection.failure_count b.observed b.order
    (FiniteSorting.sortSlots_cost_mono b.observed b.picked) c.size_pos ha hγ hb hr
    (fun j => w ∈ bad c cost j)
    (fun j hj => ⟨j.isLt, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩)

theorem rejection_le (c : ProbeStage.Context k h) (cost : Agent k → ℝ) (hn : ∀ j, 0 ≤ cost j)
    {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hb : ProbeMoments.baseSize γ a (ProbePool.meanCost cost) ≤ h) :
    law h (rejected c cost a γ) ≤ (4 : ℝ≥0∞)⁻¹ ^ h := by
  have hsub : rejected c cost a γ ⊆ ProbeTail.batchFailure univ (bad c cost) h := by
    intro w hw
    exact ⟨mem_univ _, (Nat.le_succ _).trans (rejected_bad_count c cost ha hγ hb w hw)⟩
  exact (measure_mono hsub).trans (by
    simpa using ProbeTail.batch_failure_le (law h) univ (bad c cost) h (batch_quarterLaw c cost hn))

/-- Specialization to the evaluation replies in the Robertson–Webb model. -/
theorem rw_rejection_le (c : ProbeStage.Context k h) (profile : Profile k) {a γ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ)
    (hb : ProbeMoments.baseSize γ a
      (ProbePool.meanCost (fun j => (profile j).eval c.left c.right)) ≤ h) :
    law h (rejected c (fun j => (profile j).eval c.left c.right) a γ) ≤ (4 : ℝ≥0∞)⁻¹ ^ h :=
  rejection_le c _ (fun _ => measureReal_nonneg) ha hγ hb

end RandomizedProportionalCake.Upper.ProbeBatchReplay
