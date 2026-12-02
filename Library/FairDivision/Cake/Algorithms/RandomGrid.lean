import FairDivision.Cake.Probability.UniformChoice
import FairDivision.Cake.Model
import FairDivision.Cake.Geometry.GridCells
import FairDivision.Cake.Probability.GridIID

/-!
# Bounded observed grid stage

Each sample reads an agent rank and a value rank, then asks one prefix cut.
The request and completion code never reads the profile. The oracle sees the
query transcript, not the private draws. Degenerate raw samples are rejected
only after recording all scheduled cuts. The replay interface is local to the
stage; it neither changes nor assumes freshness of the global seed cursor.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.GridStage

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

abbrev Ranks := Point × Point

/-- A full-agent draw followed by a rank of the normalized total. -/
def request {k : ℕ} (hk : 0 < k) (r : Ranks) : CutQuery k :=
  (UniformChoice.bin k hk r.1, 0, r.2.val)

theorem request_feasible {k : ℕ} (hk : 0 < k) (r : Ranks) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) : (request hk r).Feasible profile := by
  change 0 ≤ r.2.val ∧ r.2.val ≤ (profile (UniformChoice.bin k hk r.1)).eval 0 1
  rw [CakeMeasure.eval, ← unitInterval.univ_eq_Icc]
  change 0 ≤ r.2.val ∧ r.2.val ≤ (profile (UniformChoice.bin k hk r.1)).total
  rw [hn]
  exact r.2.property

/-- The oracle-facing reply is parameterized by the current transcript. -/
def sample {k : ℕ} (hk : 0 < k) (policy : CutPolicy k) (qh : QueryHistory k) (r : Ranks) :
    Point := policy.reply (qh, request hk r)

theorem sample_answers {k : ℕ} (hk : 0 < k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hp : policy.Legal profile)
    (qh : QueryHistory k) (r : Ranks) : (request hk r).Answers profile (sample hk policy qh r) :=
  hp qh _ (request_feasible hk r profile hn)

/-- Both supplied draws are visible to the program but not to the cut policy. -/
def recordDraws {k : ℕ} (h : History k) (r : Ranks) : History k :=
  (h.push (.inr (.inr r.1))).push (.inr (.inr r.2))

structure Trace (k m : ℕ) where
  history : History k
  transcript : QueryHistory k
  raw : Fin m → Point

/-- Exactly one query is recorded in this transition. -/
def appendSample {k m : ℕ} (hk : 0 < k) (policy : CutPolicy k) (tr : Trace k m) (r : Ranks) :
    Trace k (m + 1) :=
  let q := request hk r
  let x := sample hk policy tr.transcript r
  ⟨(recordDraws tr.history r).push (.inr (.inl (q, x))),
    tr.transcript.push (.inr (q, x)), Fin.snoc tr.raw x⟩

/-- Finite local trace from a supplied block of rank pairs. For `b` cells,
instantiate `m = b - 1` (with `0 < b`). -/
def trace {k : ℕ} (hk : 0 < k) (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) :
    (m : ℕ) → (Fin m → Ranks) → Trace k m
  | 0, _ => ⟨h, qh, Fin.elim0⟩
  | m + 1, r =>
    appendSample hk policy (trace hk policy h qh m (Fin.init r)) (r (Fin.last m))

theorem trace_counts {k : ℕ} (hk : 0 < k) (policy : CutPolicy k) (h : History k)
    (qh : QueryHistory k) (m : ℕ) (r : Fin m → Ranks) :
    (trace hk policy h qh m r).transcript.1 = qh.1 + m ∧
    (trace hk policy h qh m r).history.1 = h.1 + 3 * m := by
  induction m with
  | zero => simp [trace]
  | succ m ih =>
    have hi := ih (Fin.init r)
    simp only [trace, appendSample, QueryHistory.push, recordDraws, History.push]
    rw [hi.1, hi.2]
    omega

private theorem hasCut_push {k : ℕ} {h : History k} {x : Point} (hx : h.HasCut x) (e : Event k) :
    (h.push e).HasCut x := by
  obtain ⟨j, q, hj⟩ := hx
  exact ⟨j.succ, q, by simpa [History.push] using hj⟩

/-- All raw points in the finished trace were recorded as actual cut replies. -/
theorem trace_hasCut {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (m : ℕ) (r : Fin m → Ranks) (i : Fin m) :
    (trace hk policy h qh m r).history.HasCut ((trace hk policy h qh m r).raw i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [trace, appendSample, Fin.snoc_last]
      exact ⟨⟨0, Nat.zero_lt_succ _⟩, request hk (r (Fin.last m)), rfl⟩
    · simp only [trace, appendSample, Fin.snoc_castSucc]
      exact hasCut_push (hasCut_push (hasCut_push (ih (Fin.init r) j) _) _) _

/-- Endpoint flags match the exact ownership convention. -/
def cells {m : ℕ} (x : Fin m → Point) (j : Fin (m + 1)) : Interval :=
  (GridCells.grid x j.castSucc, GridCells.grid x j.succ, true, decide (j.val = m))

theorem cells_points {m : ℕ} (x : Fin m → Point) (j : Fin (m + 1)) :
    (cells x j).points = GridCells.ownedCell x j := by
  ext y
  by_cases hj : j.val = m <;> simp [cells, Interval.points, GridCells.ownedCell, hj]

theorem cells_partition {m : ℕ} (x : Fin m → Point) (y : Point) :
    ∃! j, y ∈ (cells x j).points := by
  simpa only [cells_points] using GridCells.ownedCell_partition x y

/-- A tied reply or a reply at either cake endpoint rejects the grid. -/
def GoodRaw {m : ℕ} (x : Fin m → Point) : Prop :=
  Function.Injective x ∧ ∀ i, (0 : Point) < x i ∧ x i < 1

def finish {m : ℕ} (x : Fin m → Point) : Option (Fin (m + 1) → Interval) := by
  classical
  exact if GoodRaw x then some (cells x) else none

theorem finish_spec {m : ℕ} (x : Fin m → Point) (out : Fin (m + 1) → Interval)
    (hf : finish x = some out) :
    out = cells x ∧ StrictMono (GridCells.grid x) ∧ ∀ y, ∃! j, y ∈ (out j).points := by
  classical
  by_cases h : GoodRaw x
  · have he : cells x = out := by simpa [finish, h] using hf
    subst out
    exact ⟨rfl, GridCells.strictMono_grid x h.1 h.2, cells_partition x⟩
  · simp [finish, h] at hf

theorem trace_grid_fromCuts {k m : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (r : Fin m → Ranks) (j : Fin m) :
    (trace hk policy h qh m r).history.HasCut
      (GridCells.grid (trace hk policy h qh m r).raw j.succ.castSucc) := by
  rw [GridCells.grid_internal]
  exact trace_hasCut hk policy h qh m r _

/-- The three actions a containing protocol must execute at the local frame. -/
def Agrees {k : ℕ} (p : Protocol k) (hk : 0 < k) (h : History k) (r : Ranks) : Prop :=
  p.next h = .inr (.inl ()) ∧
  p.next (h.push (.inr (.inr r.1))) = .inr (.inl ()) ∧
  p.next (recordDraws h r) = .inl (.inr (request hk r))

/-- The deterministic local trace commutes with three production RW steps. -/
theorem replay_frame {k m : ℕ} (p : Protocol k) (hk : 0 < k) (profile : Profile k)
    (policy : CutPolicy k) (tape : Seed) (d : ℕ) (tr : Trace k m)
    (ha : Agrees p hk tr.history (tape d, tape (d + 1))) :
    p.runFrom profile policy tape (.running tr.history tr.transcript d) 3 =
      .running (appendSample hk policy tr (tape d, tape (d + 1))).history
        (appendSample hk policy tr (tape d, tape (d + 1))).transcript (d + 2) := by
  simp only [Protocol.runFrom, Protocol.advance, ha.1, ha.2.1]
  change p.advance profile policy tape
    (.running (recordDraws tr.history (tape d, tape (d + 1))) tr.transcript (d + 2)) = _
  simp only [Protocol.advance, ha.2.2, appendSample, sample]

/-- The two consecutive tape coordinates used by a local frame. -/
def rankPair (tape : Seed) (d : ℕ) : Ranks := (tape d, tape (d + 1))

def rankBlock (tape : Seed) (d m : ℕ) (i : Fin m) : Ranks := rankPair tape (d + 2 * i.val)

private theorem runFrom_add {k : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (tape : Seed) (s : RunState k) (a b : ℕ) :
    p.runFrom profile policy tape s (a + b) =
      p.runFrom profile policy tape (p.runFrom profile policy tape s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    exact congrArg (p.advance profile policy tape) ih

/-- A containing protocol that follows the local commands agrees with the
whole finite trace, including its final query and draw accounting. -/
theorem replay_grid {k : ℕ} (p : Protocol k) (hk : 0 < k) (profile : Profile k)
    (policy : CutPolicy k) (tape : Seed) (h : History k) (qh : QueryHistory k) (d m : ℕ)
    (ha : ∀ j < m, Agrees p hk (trace hk policy h qh j (rankBlock tape d j)).history
      (rankPair tape (d + 2 * j))) :
    p.runFrom profile policy tape (.running h qh d) (3 * m) =
      .running (trace hk policy h qh m (rankBlock tape d m)).history
        (trace hk policy h qh m (rankBlock tape d m)).transcript (d + 2 * m) := by
  induction m with
  | zero => simp [trace, Protocol.runFrom]
  | succ m ih =>
    have hprev := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
    rw [show 3 * (m + 1) = 3 * m + 3 by omega, runFrom_add, hprev]
    have hframe := replay_frame p hk profile policy tape (d + 2 * m)
      (trace hk policy h qh m (rankBlock tape d m)) (ha m (Nat.lt_succ_self m))
    rw [hframe, show d + 2 * (m + 1) = d + 2 * m + 2 by omega]
    rfl

theorem measurable_request {k : ℕ} (hk : 0 < k) : Measurable (request hk) :=
  ((UniformChoice.measurable_bin k hk).comp measurable_fst).prodMk
    (measurable_const.prodMk (measurable_subtype_coe.comp measurable_snd))

theorem measurable_sample {k : ℕ} (hk : 0 < k) (policy : CutPolicy k) :
    Measurable (fun z : QueryHistory k × Ranks => sample hk policy z.1 z.2) :=
  policy.measurable_reply.comp (measurable_fst.prodMk ((measurable_request hk).comp measurable_snd))

theorem agent_bin_law {k : ℕ} (hk : 0 < k) :
    (volume : Measure Point).map (UniformChoice.bin k hk) = uniformOn (univ : Set (Agent k)) := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (UniformChoice.measurable_bin k hk) (measurableSet_singleton i),
    UniformChoice.volume_bin, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]

abbrev pairLaw : Measure Ranks := (volume : Measure Point).prod (volume : Measure Point)

def averageLaw {k : ℕ} (profile : Profile k) : Measure Point :=
  (k : ℝ≥0∞)⁻¹ • (∑ i, (profile i).measure)

/-- At each fixed transcript the two fresh uniform coordinates sample the
average valuation, even if the policy uses a transcript-dependent tie rule. -/
theorem sample_law {k : ℕ} (hk : 0 < k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hp : policy.Legal profile)
    (qh : QueryHistory k) : pairLaw.map (sample hk policy qh) = averageLaw profile := by
  let _ : Nonempty (Agent k) := ⟨⟨0, hk⟩⟩
  let _ : ∀ i, IsProbabilityMeasure (profile i).measure :=
    fun i => isProbabilityMeasure_iff_real.mpr (hn i)
  let f : Agent k × Point → Point := fun z => policy.reply (qh, (z.1, 0, z.2.val))
  have hf : Measurable f := policy.measurable_reply.comp (measurable_const.prodMk
    (measurable_fst.prodMk (measurable_const.prodMk (measurable_subtype_coe.comp measurable_snd))))
  have hlegal (i : Agent k) (r : Point) : (profile i).measure.real (Icc 0 (f (i, r))) = r.val := by
    have hq : CutQuery.Feasible (i, 0, r.val) profile := by
      change 0 ≤ r.val ∧ r.val ≤ (profile i).eval 0 1
      rw [CakeMeasure.eval, ← unitInterval.univ_eq_Icc]
      change 0 ≤ r.val ∧ r.val ≤ (profile i).total
      rw [hn]
      exact r.property
    exact (hp qh (i, 0, r.val) hq).2
  have hpairs := Measure.map_prod_map (volume : Measure Point) (volume : Measure Point)
    (UniformChoice.measurable_bin k hk) (measurable_id : Measurable (id : Point → Point))
  rw [agent_bin_law hk, Measure.map_id] at hpairs
  have hdecode : Measurable (Prod.map (UniformChoice.bin k hk) (id : Point → Point)) :=
    ((UniformChoice.measurable_bin k hk).comp measurable_fst).prodMk measurable_snd
  change pairLaw.map (f ∘ Prod.map (UniformChoice.bin k hk) id) = _
  rw [← Measure.map_map hf hdecode, ← hpairs]
  simpa only [averageLaw, Fintype.card_fin] using
    GridSampling.uniform_agent_cut_law (fun i => (profile i).measure) (fun i r => f (i, r))
      (fun i => hf.comp (measurable_prodMk_left (x := i))) hlegal

private def prefixSample {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (j : ℕ) (z : (Fin j → Ranks) × Ranks) : Point :=
  sample hk policy (trace hk policy h qh j z.1).transcript z.2

private theorem trace_raw_eq_adaptive {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (m : ℕ) (r : Fin m → Ranks) :
    (trace hk policy h qh m r).raw = GridIID.adaptiveSample (prefixSample hk policy h qh) m r := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [trace, appendSample, Fin.snoc_last]
      rfl
    · simp only [trace, appendSample, Fin.snoc_castSucc, ih (Fin.init r)]
      rfl

private def transcriptEntries {k : ℕ} (hk : 0 < k) (policy : CutPolicy k) (qh : QueryHistory k) :
    (m : ℕ) → (Fin m → Ranks) → Fin (qh.1 + m) → QueryEvent k
  | 0, _ => qh.2
  | m + 1, r =>
    let entries := transcriptEntries hk policy qh m (Fin.init r)
    let pair := r (Fin.last m)
    Fin.cons (.inr (request hk pair, sample hk policy ⟨qh.1 + m, entries⟩ pair)) entries

private theorem transcript_eq_entries {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (m : ℕ) (r : Fin m → Ranks) :
    (trace hk policy h qh m r).transcript = ⟨qh.1 + m, transcriptEntries hk policy qh m r⟩ := by
  induction m with
  | zero => cases qh; rfl
  | succ m ih =>
    simp only [trace, appendSample]
    rw [ih (Fin.init r)]
    rfl

private theorem measurable_queryHistory_mk {k : ℕ} (m : ℕ) :
    Measurable (@Sigma.mk ℕ (fun j => Fin j → QueryEvent k) m) :=
  Measurable.of_le_map (iInf_le (fun j =>
    (inferInstance : MeasurableSpace (Fin j → QueryEvent k)).map
      (@Sigma.mk ℕ (fun i => Fin i → QueryEvent k) j)) m)

private theorem measurable_transcriptEntries {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (qh : QueryHistory k) (m : ℕ) : Measurable (transcriptEntries hk policy qh m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hi : Measurable (Fin.init : (Fin (m + 1) → Ranks) → Fin m → Ranks) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc
    have hp := ih.comp hi
    have hsigma := measurable_queryHistory_mk (k := k) (qh.1 + m)
    have hl := measurable_pi_apply (Fin.last m) (X := fun _ => Ranks)
    have hh : Measurable (fun r : Fin (m + 1) → Ranks =>
        (Sum.inr (request hk (r (Fin.last m)),
          sample hk policy ⟨qh.1 + m, transcriptEntries hk policy qh m (Fin.init r)⟩
            (r (Fin.last m))) : QueryEvent k)) :=
      measurable_inr.comp (((measurable_request hk).comp hl).prodMk
        ((measurable_sample hk policy).comp ((hsigma.comp hp).prodMk hl)))
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [transcriptEntries, Fin.cons_zero] using hh
    · simpa only [transcriptEntries, Fin.cons_succ, Function.comp_def] using
        (measurable_pi_apply (X := fun _ : Fin (qh.1 + m) => QueryEvent k) j).comp hp

/-- The finite transcript is measurable without requiring global replay. -/
theorem measurable_trace_transcript {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (m : ℕ) :
    Measurable (fun r : Fin m → Ranks => (trace hk policy h qh m r).transcript) := by
  simp_rw [transcript_eq_entries]
  exact (measurable_queryHistory_mk (k := k) (qh.1 + m)).comp
    (measurable_transcriptEntries hk policy qh m)

private theorem measurable_prefixSample {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (j : ℕ) :
    Measurable (prefixSample hk policy h qh j) :=
  (measurable_sample hk policy).comp
    (((measurable_trace_transcript hk policy h qh j).comp measurable_fst).prodMk measurable_snd)

theorem measurable_trace_raw {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (m : ℕ) :
    Measurable (fun r : Fin m → Ranks => (trace hk policy h qh m r).raw) := by
  simp_rw [trace_raw_eq_adaptive]
  exact GridIID.measurable_adaptiveSample _ m (fun j _ => measurable_prefixSample hk policy h qh j)

/-- For a supplied iid rank block, the raw points have the iid average law.
A caller separately identifies its current tape block with this fresh product. -/
theorem trace_raw_iid {k : ℕ} (hk : 0 < k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hp : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (m : ℕ) :
    (Measure.pi fun _ : Fin m => pairLaw).map (fun r => (trace hk policy h qh m r).raw) =
      Measure.pi fun _ : Fin m => averageLaw profile := by
  let _ : IsProbabilityMeasure (averageLaw profile) := by
    rw [← sample_law hk profile hn policy hp qh]
    infer_instance
  simp_rw [trace_raw_eq_adaptive]
  apply GridIID.adaptiveSample_iid
  · exact fun j _ => measurable_prefixSample hk policy h qh j
  · intro j _
    exact Filter.Eventually.of_forall fun r =>
      sample_law hk profile hn policy hp (trace hk policy h qh j r).transcript

/-- On the supplied iid rank block the stage rejects only on a null event. -/
theorem trace_ae_not_rejected {k : ℕ} (hk : 0 < k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hp : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (m : ℕ) :
    ∀ᵐ r ∂(Measure.pi fun _ : Fin m => pairLaw),
      finish (trace hk policy h qh m r).raw ≠ none := by
  let _ : IsProbabilityMeasure (averageLaw profile) := by
    rw [← sample_law hk profile hn policy hp qh]
    infer_instance
  let _ : NullSingletonClass (averageLaw profile) := ⟨fun _ => by
    simp [averageLaw, Measure.smul_apply, Measure.finsetSum_apply]⟩
  have hne (z : Point) : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => averageLaw profile), ∀ i, x i ≠ z :=
    Filter.eventually_all.mpr fun i => Measure.ae_eval_ne (fun _ : Fin m => averageLaw profile) i z
  have hgood : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => averageLaw profile), GoodRaw x := by
    filter_upwards [GridMoments.ae_injective_iid (ι := Fin m) (averageLaw profile), hne 0, hne 1]
      with x hd h0 h1
    exact ⟨hd, fun i => ⟨unitInterval.pos_iff_ne_zero.mpr (h0 i),
      unitInterval.lt_one_iff_ne_one.mpr (h1 i)⟩⟩
  have hg : ∀ᵐ x ∂((Measure.pi fun _ : Fin m => pairLaw).map
      (fun r => (trace hk policy h qh m r).raw)), GoodRaw x := by
    rw [trace_raw_iid hk profile hn policy hp h qh m]
    exact hgood
  filter_upwards [ae_of_ae_map (measurable_trace_raw hk policy h qh m).aemeasurable hg] with r hr
  simp [finish, hr]

end FairDivision.Cake.GridStage
