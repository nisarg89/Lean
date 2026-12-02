import FairDivision.Cake.Algorithms.RandomGrid

/-!
# One observed suggestion on a fixed grid

The caller has already selected an unlisted agent and supplied a rank block.
Participation and smoothing are separate Bernoulli decisions. The uniform
branch issues no cut; a participating agent is always evaluated on the
closed endpoints of the selected cell. Only the oracle interprets valuations.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.SuggestionStage

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

abbrev Cell (m : ℕ) := Fin (m + 1)
abbrev RawRanks := Point × (Point × (GridStage.Ranks × Point))
abbrev Choices (m : ℕ) := Bool × (Bool × (GridStage.Ranks × Cell m))

/-- A threshold decision from a uniform rank; equality goes to the false branch. -/
def flip (p r : Point) : Bool := decide (r < p)

def decode (m : ℕ) (p : Point) (s : ℝ) (hs : 0 ≤ s) : RawRanks → Choices m :=
  Prod.map (flip p) (Prod.map (flip (CellSampling.cutProbability (m + 1) s hs))
    (Prod.map id (UniformChoice.bin (m + 1) (Nat.succ_pos m))))

/-- The selected agent cuts for goods; an independently decoded agent cuts for costs. -/
def cutRequest {k : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (r : GridStage.Ranks) :
    CutQuery k :=
  match kind with
  | .cake => (i, 0, r.2.val)
  | .burntCake => GridStage.request hk r

def cutPoint {k : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (policy : CutPolicy k)
    (qh : QueryHistory k) (r : GridStage.Ranks) : Point := policy.reply (qh, cutRequest hk kind i r)

private theorem prefix_feasible {k : ℕ} (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (i : Agent k) (r : Point) :
    (show CutQuery k from (i, 0, r.val)).Feasible profile := by
  change 0 ≤ r.val ∧ r.val ≤ (profile i).eval 0 1
  rw [CakeMeasure.eval, ← unitInterval.univ_eq_Icc]
  change 0 ≤ r.val ∧ r.val ≤ (profile i).total
  rw [hn]
  exact r.property

theorem cutRequest_feasible {k : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (profile : Profile k) (hn : ∀ a, (profile a).total = 1) (r : GridStage.Ranks) :
    (cutRequest hk kind i r).Feasible profile := by
  cases kind
  · exact prefix_feasible profile hn i r.2
  · exact GridStage.request_feasible hk r profile hn

/-- Closed eval request on the fixed endpoints, addressed to the suggesting agent. -/
def evalRequest {k m : ℕ} (x : Fin m → Point) (i : Agent k) (j : Cell m) : EvalQuery k :=
  (i, GridCells.grid x j.castSucc, GridCells.grid x j.succ)

theorem evalRequest_ordered {k m : ℕ} (x : Fin m → Point) (hx : GridStage.GoodRaw x)
    (i : Agent k) (j : Cell m) : (evalRequest x i j).2.1 ≤ (evalRequest x i j).2.2 :=
  (GridCells.strictMono_grid x hx.1 hx.2).monotone j.castSucc_le_succ

/-- Reduced offer, before reading the agent's evaluation response. -/
def selectCell {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (x : Fin m → Point)
    (policy : CutPolicy k) (qh : QueryHistory k) : Bool × (GridStage.Ranks × Cell m) → Cell m :=
  CellSampling.branch (GridCells.cellIndex x ∘ cutPoint hk kind i policy qh) id

def offer {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (x : Fin m → Point)
    (policy : CutPolicy k) (qh : QueryHistory k) (c : Choices m) : Option (Cell m) :=
  if c.1 then some (selectCell hk kind i x policy qh c.2) else none

structure Trace (k m : ℕ) where
  history : History k
  transcript : QueryHistory k
  observation : Option (Cell m × ℝ)

private def recordEval {k m : ℕ} (x : Fin m → Point) (i : Agent k) (eval : EvalQuery k → ℝ)
    (h : History k) (qh : QueryHistory k) (j : Cell m) : Trace k m :=
  let req := evalRequest x i j
  let v := eval req
  ⟨h.push (.inl (req, v)), qh.push (.inl (req, v)), some (j, v)⟩

/-- The local trace after draws have been supplied. The arguments `policy` and
`eval` furnish replies; neither changes the profile-free request constructors. -/
def execute {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (x : Fin m → Point)
    (policy : CutPolicy k) (eval : EvalQuery k → ℝ) (h : History k) (qh : QueryHistory k)
    (c : Choices m) : Trace k m :=
  if c.1 then
    if c.2.1 then
      let r := c.2.2.1
      let q := cutRequest hk kind i r
      let y := cutPoint hk kind i policy qh r
      recordEval x i eval (h.push (.inr (.inl (q, y)))) (qh.push (.inr (q, y)))
        (GridCells.cellIndex x y)
    else recordEval x i eval h qh c.2.2.2
  else ⟨h, qh, none⟩

/-- The raw rank block is private to the program and never enters the query transcript. -/
def recordRanks {k : ℕ} (h : History k) (r : RawRanks) : History k :=
  [r.1, r.2.1, r.2.2.1.1, r.2.2.1.2, r.2.2.2].foldl
    (fun h' u => h'.push (.inr (.inr u))) h

def run {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (x : Fin m → Point)
    (policy : CutPolicy k) (eval : EvalQuery k → ℝ) (h : History k) (qh : QueryHistory k)
    (p : Point) (s : ℝ) (hs : 0 ≤ s) (r : RawRanks) : Trace k m :=
  execute hk kind i x policy eval (recordRanks h r) qh (decode m p s hs r)

theorem execute_queryCount {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (policy : CutPolicy k) (eval : EvalQuery k → ℝ)
    (h : History k) (qh : QueryHistory k) (c : Choices m) :
    (execute hk kind i x policy eval h qh c).transcript.1 =
      qh.1 + (if c.1 then if c.2.1 then 2 else 1 else 0) := by
  by_cases ha : c.1 <;> by_cases hb : c.2.1 <;>
    simp [execute, recordEval, QueryHistory.push, ha, hb, Nat.add_assoc]

theorem run_queryCap {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (policy : CutPolicy k) (eval : EvalQuery k → ℝ)
    (h : History k) (qh : QueryHistory k) (p : Point) (s : ℝ) (hs : 0 ≤ s) (r : RawRanks) :
    (run hk kind i x policy eval h qh p s hs r).transcript.1 ≤ qh.1 + 2 := by
  unfold run
  rw [execute_queryCount]
  split_ifs <;> omega

theorem execute_offer {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (x : Fin m → Point)
    (policy : CutPolicy k) (eval : EvalQuery k → ℝ) (h : History k) (qh : QueryHistory k)
    (c : Choices m) : (execute hk kind i x policy eval h qh c).observation.map Prod.fst =
      offer hk kind i x policy qh c := by
  by_cases ha : c.1 <;> by_cases hb : c.2.1 <;>
    simp [execute, recordEval, offer, selectCell, CellSampling.branch, ha, hb]

private theorem recordEval_recorded {k m : ℕ} (x : Fin m → Point) (i : Agent k)
    (eval : EvalQuery k → ℝ) (h : History k) (qh : QueryHistory k) (a j : Cell m) (v : ℝ)
    (hv : (recordEval x i eval h qh a).observation = some (j, v)) :
    v = eval (evalRequest x i j) ∧
    (∃ u : Fin (recordEval x i eval h qh a).history.1,
      (recordEval x i eval h qh a).history.2 u = .inl (evalRequest x i j, v)) ∧
    ∃ u : Fin (recordEval x i eval h qh a).transcript.1,
      (recordEval x i eval h qh a).transcript.2 u = .inl (evalRequest x i j, v) := by
  have he := Option.some.inj hv
  have hj : a = j := congrArg Prod.fst he
  have hval : eval (evalRequest x i a) = v := congrArg Prod.snd he
  subst j
  subst v
  exact ⟨rfl, ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩, ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩⟩

/-- Every successful observation is backed by an actual evaluation in both histories. -/
theorem execute_recorded {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (x : Fin m → Point)
    (policy : CutPolicy k) (eval : EvalQuery k → ℝ) (h : History k) (qh : QueryHistory k)
    (c : Choices m) (j : Cell m) (v : ℝ)
    (hv : (execute hk kind i x policy eval h qh c).observation = some (j, v)) :
    v = eval (evalRequest x i j) ∧
    (∃ u : Fin (execute hk kind i x policy eval h qh c).history.1,
      (execute hk kind i x policy eval h qh c).history.2 u = .inl (evalRequest x i j, v)) ∧
    ∃ u : Fin (execute hk kind i x policy eval h qh c).transcript.1,
      (execute hk kind i x policy eval h qh c).transcript.2 u = .inl (evalRequest x i j, v) := by
  rcases c with ⟨a, b, r, u⟩
  cases a with
  | false => simp [execute] at hv
  | true =>
    cases b <;> exact recordEval_recorded x i eval _ _ _ j v hv

/-- The profile evaluates replies, not commands; closed queries measure the owned cell. -/
theorem eval_reply_mass {k m : ℕ} (profile : Profile k) (i : Agent k) (x : Fin m → Point)
    (j : Cell m) :
    (profile (evalRequest x i j).1).eval (evalRequest x i j).2.1 (evalRequest x i j).2.2 =
      (profile i).measure.real (GridCells.ownedCell x j) :=
  congrArg ENNReal.toReal (GridCells.measure_closedCell_eq_ownedCell (profile i).measure x j)

/-- With the model eval oracle, the recorded number is the suggesting agent's
mass of the selected owned cell, even in the burnt-cake branch. -/
theorem run_observed_mass {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (policy : CutPolicy k) (profile : Profile k)
    (h : History k) (qh : QueryHistory k) (p : Point) (s : ℝ) (hs : 0 ≤ s) (r : RawRanks)
    (j : Cell m) (v : ℝ)
    (hv : (run hk kind i x policy (fun q => (profile q.1).eval q.2.1 q.2.2)
      h qh p s hs r).observation = some (j, v)) :
    v = (profile i).measure.real (GridCells.ownedCell x j) :=
  (execute_recorded hk kind i x policy _ (recordRanks h r) qh (decode m p s hs r) j v hv).1.trans
    (eval_reply_mass profile i x j)

private theorem flip_true_fiber (p : Point) : flip p ⁻¹' {true} = Iio p := by
  ext r
  simp [flip]

private theorem flip_false_fiber (p : Point) : flip p ⁻¹' {false} = Ici p := by
  ext r
  simp [flip, not_lt]

theorem measurable_flip (p : Point) : Measurable (flip p) := by
  apply measurable_to_countable'
  intro b
  cases b
  · rw [flip_false_fiber]; exact measurableSet_Ici
  · rw [flip_true_fiber]; exact measurableSet_Iio

private abbrev coinLaw (p : Point) : Measure Bool := bernoulliMeasure true false p

private theorem ennreal_coin (p : Point) :
    (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal p.val := by
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private theorem coin_true_mass (p : Point) : coinLaw p {true} = ENNReal.ofReal p.val := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp),
    ennreal_coin]

private theorem coin_false_mass (p : Point) : coinLaw p {false} = ENNReal.ofReal (1 - p.val) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp),
    ennreal_coin]
  rfl

/-- The threshold decoder realizes a genuine Bernoulli from physical ranks. -/
theorem flip_law (p : Point) : (volume : Measure Point).map (flip p) = coinLaw p := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_flip p) (measurableSet_singleton b)]
  cases b
  · rw [flip_false_fiber, unitInterval.volume_Ici, coin_false_mass]
  · rw [flip_true_fiber, unitInterval.volume_Iio, coin_true_mass]

abbrev uniformCellLaw (m : ℕ) : Measure (Cell m) := uniformOn (univ : Set (Cell m))

private theorem uniformCell_real (m : ℕ) (j : Cell m) :
    (uniformCellLaw m).real {j} = 1 / (m + 1 : ℕ) := by
  simp only [Measure.real, uniformCellLaw, uniformOn_univ, Measure.count_singleton,
    Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]

/-- Five independent rank coordinates supplied to the local stage. -/
abbrev rawLaw : Measure RawRanks := (volume : Measure Point).prod
  ((volume : Measure Point).prod (GridStage.pairLaw.prod (volume : Measure Point)))

abbrev selectedLaw (m : ℕ) (s : ℝ) (hs : 0 ≤ s) : Measure (Bool × (GridStage.Ranks × Cell m)) :=
  (coinLaw (CellSampling.cutProbability (m + 1) s hs)).prod
    (GridStage.pairLaw.prod (uniformCellLaw m))

abbrev choicesLaw (m : ℕ) (p : Point) (s : ℝ) (hs : 0 ≤ s) : Measure (Choices m) :=
  (coinLaw p).prod (selectedLaw m s hs)

theorem measurable_decode (m : ℕ) (p : Point) (s : ℝ) (hs : 0 ≤ s) :
    Measurable (decode m p s hs) :=
  (measurable_flip p).prodMap
    ((measurable_flip _).prodMap (measurable_id.prodMap (UniformChoice.measurable_bin _ _)))

theorem decode_law (m : ℕ) (p : Point) (s : ℝ) (hs : 0 ≤ s) :
    rawLaw.map (decode m p s hs) = choicesLaw m p s hs := by
  unfold decode rawLaw choicesLaw selectedLaw
  rw [← Measure.map_prod_map _ _ (measurable_flip p)
    ((measurable_flip _).prodMap (measurable_id.prodMap (UniformChoice.measurable_bin _ _))), flip_law]
  rw [← Measure.map_prod_map _ _ (measurable_flip _)
    (measurable_id.prodMap (UniformChoice.measurable_bin _ _)), flip_law]
  rw [← Measure.map_prod_map _ _ (measurable_id : Measurable (id : GridStage.Ranks → _))
    (UniformChoice.measurable_bin _ _), Measure.map_id, GridStage.agent_bin_law]

/-- The physical marginal of the cut branch for the two kinds of suggestion. -/
def targetLaw {k : ℕ} (kind : Kind) (profile : Profile k) (i : Agent k) : Measure Point :=
  match kind with
  | .cake => (profile i).measure
  | .burntCake => GridStage.averageLaw profile

theorem targetLaw_real {k : ℕ} (kind : Kind) (profile : Profile k) (i : Agent k) (t : Set Point) :
    (targetLaw kind profile i).real t =
      match kind with
      | .cake => (profile i).measure.real t
      | .burntCake => (∑ a, (profile a).measure.real t) / (k : ℝ) := by
  cases kind
  · rfl
  · simp only [targetLaw, GridStage.averageLaw, Measure.real, Measure.smul_apply, smul_eq_mul,
      Measure.finsetSum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [ENNReal.toReal_sum (fun a _ => measure_ne_top (profile a).measure t),
      div_eq_mul_inv, mul_comm]

private theorem measurable_cutPoint {k : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (policy : CutPolicy k) (qh : QueryHistory k) : Measurable (cutPoint hk kind i policy qh) := by
  have hm : Measurable (cutRequest hk kind i) := by
    cases kind
    · exact measurable_const.prodMk
        (measurable_const.prodMk (measurable_subtype_coe.comp measurable_snd))
    · exact GridStage.measurable_request hk
  exact policy.measurable_reply.comp (measurable_const.prodMk hm)

theorem cutPoint_law {k : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k) (profile : Profile k)
    (hn : ∀ a, (profile a).total = 1) (policy : CutPolicy k) (hp : policy.Legal profile)
    (qh : QueryHistory k) :
    GridStage.pairLaw.map (cutPoint hk kind i policy qh) = targetLaw kind profile i := by
  cases kind
  · let _ : IsProbabilityMeasure (profile i).measure := isProbabilityMeasure_iff_real.mpr (hn i)
    let f : Point → Point := fun r => policy.reply (qh, (i, 0, r.val))
    have hf : Measurable f := policy.measurable_reply.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_subtype_coe)))
    change GridStage.pairLaw.map (f ∘ Prod.snd) = (profile i).measure
    rw [← Measure.map_map hf measurable_snd, measurePreserving_snd.map_eq]
    exact GridSampling.uniform_cut_law (profile i).measure f hf fun r =>
      (hp qh _ (prefix_feasible profile hn i r)).2
  · exact GridStage.sample_law hk profile hn policy hp qh

private theorem measurable_selectCell {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (policy : CutPolicy k) (qh : QueryHistory k) :
    Measurable (selectCell hk kind i x policy qh) := by
  have hm := (GridCells.measurable_cellIndex x).comp (measurable_cutPoint hk kind i policy qh)
  have ht : MeasurableSet {z : Bool × (GridStage.Ranks × Cell m) | z.1} :=
    measurable_fst (measurableSet_singleton true)
  exact (hm.comp (measurable_fst.comp measurable_snd)).ite ht (measurable_snd.comp measurable_snd)

theorem selected_cell_law {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (profile : Profile k) (hn : ∀ a, (profile a).total = 1)
    (policy : CutPolicy k) (hp : policy.Legal profile) (qh : QueryHistory k)
    (s : ℝ) (hs : 0 ≤ s) (j : Cell m) :
    selectedLaw m s hs (selectCell hk kind i x policy qh ⁻¹' {j}) =
      ENNReal.ofReal (((targetLaw kind profile i).real (GridCells.ownedCell x j) + s) /
        CellSampling.normalizer (m + 1) s) := by
  rw [← Measure.map_apply (measurable_selectCell hk kind i x policy qh) (measurableSet_singleton j)]
  let f := cutPoint hk kind i policy qh
  let cell := GridCells.cellIndex x
  have hf := measurable_cutPoint hk kind i policy qh
  have hc := GridCells.measurable_cellIndex x
  change CellSampling.suggestionLaw GridStage.pairLaw (uniformCellLaw m) (cell ∘ f) s hs {j} = _
  rw [CellSampling.smoothed_cell_law _ _ _ (hc.comp hf) (uniformCell_real m), preimage_comp,
    ← map_measureReal_apply hf (hc (measurableSet_singleton j)),
    cutPoint_law hk kind i profile hn policy hp qh]
  exact congrArg (fun t : Set Point => ENNReal.ofReal
    (((targetLaw kind profile i).real t + s) / CellSampling.normalizer (m + 1) s))
    (GridCells.cellIndex_fiber x j)

private theorem offer_none_fiber {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (policy : CutPolicy k) (qh : QueryHistory k) :
    {z : Choices m | offer hk kind i x policy qh z = none} = {false} ×ˢ univ := by
  ext ⟨a, rest⟩
  cases a <;> simp [offer]

private theorem offer_some_fiber {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (policy : CutPolicy k) (qh : QueryHistory k) (j : Cell m) :
    {z : Choices m | offer hk kind i x policy qh z = some j} =
      {true} ×ˢ (selectCell hk kind i x policy qh ⁻¹' {j}) := by
  ext ⟨a, rest⟩
  cases a <;> simp [offer]

theorem measurableSet_offer_fiber {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (policy : CutPolicy k) (qh : QueryHistory k) (o : Option (Cell m)) :
    MeasurableSet {z : Choices m | offer hk kind i x policy qh z = o} := by
  cases o with
  | none =>
    rw [offer_none_fiber]
    exact (measurableSet_singleton false).prod MeasurableSet.univ
  | some j =>
    rw [offer_some_fiber]
    exact (measurableSet_singleton true).prod
      (measurable_selectCell hk kind i x policy qh (measurableSet_singleton j))

/-- The decoded offer cylinders are product rectangles; the eval reply is irrelevant. -/
theorem offer_choice_law {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (profile : Profile k) (hn : ∀ a, (profile a).total = 1)
    (policy : CutPolicy k) (hp : policy.Legal profile) (qh : QueryHistory k)
    (p : Point) (s : ℝ) (hs : 0 ≤ s) :
    choicesLaw m p s hs {z | offer hk kind i x policy qh z = none} =
        ENNReal.ofReal (1 - p.val) ∧
      ∀ j, choicesLaw m p s hs {z | offer hk kind i x policy qh z = some j} =
        ENNReal.ofReal (p.val * (((targetLaw kind profile i).real (GridCells.ownedCell x j) + s) /
          CellSampling.normalizer (m + 1) s)) := by
  constructor
  · rw [offer_none_fiber, choicesLaw, Measure.prod_prod, measure_univ, mul_one, coin_false_mass]
  · intro j
    rw [offer_some_fiber, choicesLaw, Measure.prod_prod, coin_true_mass,
      selected_cell_law hk kind i x profile hn policy hp qh s hs j, ← ENNReal.ofReal_mul p.2.1]

/-- The reduced offer is measurable even without a measurable reply value. -/
theorem measurable_run_offer {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    (hk : 0 < k) (kind : Kind) (i : Agent k) (x : Fin m → Point)
    (policy : CutPolicy k) (eval : EvalQuery k → ℝ) (h : History k) (qh : QueryHistory k)
    (p : Point) (s : ℝ) (hs : 0 ≤ s) :
    Measurable (fun r : RawRanks =>
      (run hk kind i x policy eval h qh p s hs r).observation.map Prod.fst) := by
  apply measurable_to_countable'
  intro o
  simpa only [preimage, mem_singleton_iff, mem_ofPred_eq, run, execute_offer] using
    (measurable_decode m p s hs) (measurableSet_offer_fiber hk kind i x policy qh o)

/-- One-agent product law for the actual observed outcome on five fresh ranks. -/
theorem run_offer_law {k m : ℕ} (hk : 0 < k) (kind : Kind) (i : Agent k)
    (x : Fin m → Point) (profile : Profile k) (hn : ∀ a, (profile a).total = 1)
    (policy : CutPolicy k) (hp : policy.Legal profile) (eval : EvalQuery k → ℝ)
    (h : History k) (qh : QueryHistory k) (p : Point) (s : ℝ) (hs : 0 ≤ s) :
    rawLaw {r | (run hk kind i x policy eval h qh p s hs r).observation.map Prod.fst = none} =
        ENNReal.ofReal (1 - p.val) ∧
      ∀ j, rawLaw {r | (run hk kind i x policy eval h qh p s hs r).observation.map Prod.fst =
        some j} = ENNReal.ofReal (p.val * (((targetLaw kind profile i).real
          (GridCells.ownedCell x j) + s) / CellSampling.normalizer (m + 1) s)) := by
  have hl := offer_choice_law hk kind i x profile hn policy hp qh p s hs
  have hmap (o : Option (Cell m)) :
      rawLaw {r | (run hk kind i x policy eval h qh p s hs r).observation.map Prod.fst = o} =
        choicesLaw m p s hs {z | offer hk kind i x policy qh z = o} := by
    simp only [run, execute_offer]
    rw [← decode_law, Measure.map_apply (measurable_decode m p s hs)
      (measurableSet_offer_fiber hk kind i x policy qh o)]
    rfl
  exact ⟨(hmap none).trans hl.1, fun j => (hmap (some j)).trans (hl.2 j)⟩

end FairDivision.Cake.SuggestionStage
