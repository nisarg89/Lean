import FairDivision.Cake.Geometry.FiniteSorting
import FairDivision.Cake.Protocol.Calls
import FairDivision.Cake.Protocol.FreshTape
import FairDivision.Cake.Algorithms.RandomGrid
import RandomizedProportionalCake.Upper.TrialTest
import RandomizedProportionalCake.Upper.Thresholds
import RandomizedProportionalCake.Upper.RepairStage
import RandomizedProportionalCake.Upper.SuggestionSweep
import RandomizedProportionalCake.Upper.ProbeBatchReplay
import RandomizedProportionalCake.Upper.BurntListStage
import Mathlib.MeasureTheory.Function.Floor

/-! # Observation stages of a bounded round trial -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.TrialReplay

open FairDivision.Cake

open FairDivision.Cake.FiniteSorting

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

abbrev Grid (b : ℕ) := Fin (b + 1) → Point

def Grid.Valid {b : ℕ} (G : Grid b) : Prop :=
  G 0 = 0 ∧ G (Fin.last b) = 1 ∧ StrictMono G

def Grid.cell {b : ℕ} (G : Grid b) (j : Fin b) : Interval :=
  (G j.castSucc, G j.succ, true, decide (j.val + 1 = b))

def Grid.request {k b : ℕ} (G : Grid b) (i : Agent k) (j : Fin b) : EvalQuery k :=
  (i, G j.castSucc, G j.succ)

theorem Grid.request_legal {k b : ℕ} {G : Grid b} (hG : G.Valid) (i : Agent k) (j : Fin b) :
    (G.request i j).2.1 ≤ (G.request i j).2.2 :=
  (hG.2.2 Fin.castSucc_lt_succ).le

theorem measurable_grid_request {k b : ℕ} (j : Fin b) :
    Measurable (fun z : Grid b × Agent k => z.1.request z.2 j) :=
  measurable_snd.prodMk (((measurable_pi_apply j.castSucc).comp measurable_fst).prodMk
    ((measurable_pi_apply j.succ).comp measurable_fst))

def seenEvalSince {k : ℕ} (start h : History k) (request : EvalQuery k) (value : ℝ) : Prop :=
  ∃ j : Fin h.1, j.val < h.1 - start.1 ∧ h.2 j = .inl (request, value)

def runEval {k : ℕ} (profile : Profile k) (q : EvalQuery k) : ℝ :=
  (profile q.1).eval q.2.1 q.2.2

theorem runEval_nonneg {k : ℕ} (profile : Profile k) (q : EvalQuery k) :
    0 ≤ runEval profile q :=
  measureReal_nonneg

private def pushEval {k : ℕ} (profile : Profile k) (q : EvalQuery k)
    (past : History k × QueryHistory k) : History k × QueryHistory k :=
  let reply := runEval profile q
  (past.1.push (.inl (q, reply)), past.2.push (.inl (q, reply)))

/-- The reference row and the goods lists are finite evaluation blocks.
The answers are appended to the physical history and transcript at once. -/
def evalBlock {k b : ℕ} (profile : Profile k) (requests : Fin b → EvalQuery k)
    (start : History k × QueryHistory k) : ℕ → History k × QueryHistory k
  | 0 => start
  | t + 1 => if ht : t < b then
      pushEval profile (requests ⟨t, ht⟩) (evalBlock profile requests start t)
    else evalBlock profile requests start t

theorem evalBlock_counts {k b : ℕ} (profile : Profile k) (requests : Fin b → EvalQuery k)
    (start : History k × QueryHistory k) (t : ℕ) (ht : t ≤ b) :
    (evalBlock profile requests start t).1.1 = start.1.1 + t ∧
      (evalBlock profile requests start t).2.1 = start.2.1 + t := by
  induction t with
  | zero => simp [evalBlock]
  | succ t ih =>
    have hlt : t < b := ht
    obtain ⟨hh, hq⟩ := ih hlt.le
    simp [evalBlock, hlt, pushEval, History.push, QueryHistory.push, hh, hq, Nat.add_assoc]

/-- At each recorded evaluation the quote comes from the request at that
index. The rank bound rules out an evaluation in the frozen entry history. -/
theorem evalBlock_seen {k b : ℕ} (profile : Profile k) (requests : Fin b → EvalQuery k)
    (start : History k × QueryHistory k) (t : ℕ) (ht : t ≤ b) (j : Fin b) (hj : j.val < t) :
    seenEvalSince start.1 (evalBlock profile requests start t).1 (requests j)
      (runEval profile (requests j)) := by
  induction t with
  | zero => exact False.elim ((Nat.not_lt_zero _) hj)
  | succ t ih =>
    have hlt : t < b := ht
    have hh := (evalBlock_counts profile requests start t hlt.le).1
    simp only [evalBlock, dite_eq_left hlt, pushEval]
    by_cases he : j.val = t
    · have hj' : j = ⟨t, hlt⟩ := Fin.ext he
      subst j
      refine ⟨⟨0, by simp [History.push]⟩, ?_, rfl⟩
      change 0 < (evalBlock profile requests start t).1.1 + 1 - start.1.1
      omega
    · have hjt : j.val < t := by omega
      obtain ⟨s, hs, hvalue⟩ := ih hlt.le hjt
      refine ⟨s.succ, ?_, ?_⟩
      · change s.val + 1 < (evalBlock profile requests start t).1.1 + 1 - start.1.1
        omega
      · simpa only [History.push, Fin.cons_succ] using hvalue

/-- Replay an evaluation block inside any history-only program that follows
its schedule there. No choice of cut rule or random draws affects the block. -/
theorem evalBlock_replayed {k b : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (requests : Fin b → EvalQuery k)
    (start : History k × QueryHistory k) (seed : Seed) (draws : ℕ)
    (hnext : ∀ t : Fin b,
      p.next (evalBlock profile requests start t.val).1 = .inl (.inl (requests t)))
    (t : ℕ) (ht : t ≤ b) :
    p.runFrom profile policy seed (.running start.1 start.2 draws) t =
      .running (evalBlock profile requests start t).1 (evalBlock profile requests start t).2
        draws := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < b := ht
    rw [Protocol.runFrom, ih hlt.le, Protocol.advance, hnext ⟨t, hlt⟩]
    simp [evalBlock, hlt, pushEval, runEval]

def referenceAgent {k : ℕ} (hk : 0 < k) (r : Point) : Agent k := UniformChoice.bin k hk r

theorem measurable_referenceAgent {k : ℕ} (hk : 0 < k) : Measurable (referenceAgent hk) :=
  UniformChoice.measurable_bin k hk

theorem referenceAgent_uniform {k : ℕ} (hk : 0 < k) :
    (volume : Measure Point).map (referenceAgent hk) = uniformOn (univ : Set (Agent k)) :=
  GridStage.agent_bin_law hk

def referenceRequests {k b : ℕ} (G : Grid b) (hk : 0 < k) (rank : Point) : Fin b → EvalQuery k :=
  G.request (referenceAgent hk rank)

theorem measurable_referenceRequests {k b : ℕ} (hk : 0 < k) :
    Measurable (fun z : Grid b × Point => referenceRequests z.1 hk z.2) := by
  apply Measurable.of_eval
  intro j
  exact (measurable_grid_request j).comp
    (measurable_fst.prodMk ((measurable_referenceAgent hk).comp measurable_snd))

/-- The goods trial uses `ceil(2γ z_j/a)+1` measured candidates per cell. -/
def goodsListSize {b : ℕ} (γ a : ℝ) (z : Fin b → ℝ) (j : Fin b) : ℕ :=
  ⌈2 * γ * z j / a⌉₊ + 1

theorem goodsListSize_pos {b : ℕ} (γ a : ℝ) (z : Fin b → ℝ) (j : Fin b) :
    0 < goodsListSize γ a z j :=
  Nat.zero_lt_succ _

theorem goodsListSize_mass_le {b : ℕ} (γ a : ℝ) (z : Fin b → ℝ) (j : Fin b) :
    2 * γ * z j / a ≤ (goodsListSize γ a z j : ℝ) := by
  have hc := Nat.le_ceil (2 * γ * z j / a)
  unfold goodsListSize
  push_cast
  linarith

theorem goodsListSize_budget {k : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    {w : Agent k → ℝ} {a : ℝ} (hw : TrialTest.WeightsValid w a)
    (z : Fin (p.cells k) → ℝ) (hz : ∀ j, 0 ≤ z j) (hzsum : ∑ j, z j = 1) :
    ((∑ j, goodsListSize p.γ a z j : ℕ) : ℝ) ≤ 4 * p.γ * k + 2 * (p.cells k : ℝ) := by
  have hka : 1 ≤ 2 * (k : ℝ) * a := by
    have hs : (∑ i, w i) ≤ ∑ _i : Agent k, 2 * a :=
      Finset.sum_le_sum fun i _ => (hw.2.2 i).2
    rw [hw.2.1] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hratio : 2 * p.γ / a ≤ 4 * p.γ * k := by
    apply (div_le_iff₀ hw.1).2
    have hs := mul_le_mul_of_nonneg_left hka (show 0 ≤ 2 * p.γ by positivity [hp.gamma_pos])
    nlinarith
  calc
    ((∑ j, goodsListSize p.γ a z j : ℕ) : ℝ) =
        ∑ j, (goodsListSize p.γ a z j : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ j, (2 * p.γ / a * z j + 2) := by
      apply Finset.sum_le_sum
      intro j _
      have hc := Nat.ceil_lt_add_one
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp.gamma_pos.le)
          (hz j)) hw.1.le)
      unfold goodsListSize
      push_cast
      have he : 2 * p.γ * z j / a = 2 * p.γ / a * z j := by ring
      linarith
    _ = 2 * p.γ / a + 2 * (p.cells k : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzsum, mul_one]
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := by linarith

theorem goodsListSize_caps {k : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2 * p.g ≤ k) {w : Agent k → ℝ} {a : ℝ} (hw : TrialTest.WeightsValid w a)
    (z : Fin (p.cells k) → ℝ) (hz : ∀ j, 0 ≤ z j) (hzsum : ∑ j, z j = 1) :
    (∑ j, goodsListSize p.γ a z j) ≤ k ∧
    (∑ j, goodsListSize p.γ a z j) ≤ ⌈4 * p.γ * (k : ℝ) + 2 * (p.cells k : ℝ)⌉₊ ∧
    ((∑ j, goodsListSize p.γ a z j : ℕ) : ℝ) ≤
      min (Parameters.δ * k / 2) ((k : ℝ) / 20) := by
  have hbudget := goodsListSize_budget p hp hw z hz hzsum
  have hsmall := hbudget.trans (Parameters.trial_bounds p hp hk).goods_list_cap
  refine ⟨?_, ?_, hsmall⟩
  · exact_mod_cast ((hsmall.trans (min_le_right _ _)).trans
      (show (k : ℝ) / 20 ≤ k by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  · exact_mod_cast (hbudget.trans (Nat.le_ceil _))


theorem measurable_goodsListSize {b : ℕ} (γ : ℝ) :
    Measurable (fun x : ℝ × (Fin b → ℝ) => goodsListSize γ x.1 x.2) := by
  apply Measurable.of_eval
  intro j
  have hz : Measurable (fun x : ℝ × (Fin b → ℝ) => x.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (((measurable_const.mul hz).div measurable_fst).nat_ceil).add measurable_const

private def sizeAt {b : ℕ} (sz : Fin b → ℕ) (t : ℕ) : ℕ :=
  if h : t < b then sz ⟨t, h⟩ else 0

/-- Zero-based offset of the cell's first listed agent in the input order. -/
def goodsListOffset {b : ℕ} (sz : Fin b → ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, sizeAt sz s

theorem goodsListOffset_mono {b : ℕ} (sz : Fin b → ℕ) : Monotone (goodsListOffset sz) := by
  intro s t h
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem goodsListOffset_succ {b : ℕ} (sz : Fin b → ℕ) (j : Fin b) :
    goodsListOffset sz (j.val + 1) = goodsListOffset sz j.val + sz j := by
  rw [goodsListOffset, Finset.sum_range_succ]
  simp [goodsListOffset, sizeAt, j.isLt]

theorem goodsListOffset_end {b : ℕ} (sz : Fin b → ℕ) :
    goodsListOffset sz b = ∑ j, sz j := by
  rw [goodsListOffset, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp [sizeAt, j.isLt]

/-- The globally distinct initial candidates are used in increasing agent order. -/
def goodsListAgent {k b : ℕ} (sz : Fin b → ℕ) (fit : (∑ j, sz j) ≤ k) (j : Fin b) :
    Fin (sz j) ↪ Agent k where
  toFun a := ⟨goodsListOffset sz j.val + a.val, by
    have he := goodsListOffset_succ sz j
    have hm := goodsListOffset_mono sz j.isLt
    change goodsListOffset sz (j.val + 1) ≤ goodsListOffset sz b at hm
    rw [he, goodsListOffset_end] at hm
    have ha := a.isLt
    omega⟩
  inj' a c h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def goodsList {k b : ℕ} (sz : Fin b → ℕ) (fit : (∑ j, sz j) ≤ k) (j : Fin b) :
    Finset (Agent k) :=
  Finset.univ.map (goodsListAgent sz fit j)

theorem goodsList_card {k b : ℕ} (sz : Fin b → ℕ) (fit : (∑ j, sz j) ≤ k) (j : Fin b) :
    (goodsList sz fit j).card = sz j := by
  simp [goodsList]

theorem goodsList_pairwise {k b : ℕ} (sz : Fin b → ℕ) (fit : (∑ j, sz j) ≤ k) :
    Pairwise (Function.onFun Disjoint (goodsList sz fit)) := by
  have separated (i j : Fin b) (hij : i < j) : Disjoint (goodsList sz fit i) (goodsList sz fit j) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨p, _, hp⟩ := Finset.mem_map.1 ha
    obtain ⟨q, _, hq⟩ := Finset.mem_map.1 hb
    have h := congrArg Fin.val (hp.trans hq.symm)
    change goodsListOffset sz i.val + p.val = goodsListOffset sz j.val + q.val at h
    have hi := p.isLt
    have hmono := goodsListOffset_mono sz (Nat.succ_le_of_lt hij)
    rw [goodsListOffset_succ] at hmono
    omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact separated i j h
  · exact (separated j i h).symm

def goodsListRequest {k b : ℕ} (G : Grid b) (sz : Fin b → ℕ)
    (fit : (∑ j, sz j) ≤ k) (j : Fin b) : Fin (sz j) → EvalQuery k :=
  fun a => G.request (goodsListAgent sz fit j a) j

theorem goodsListRequest_legal {k b : ℕ} {G : Grid b} (hG : G.Valid)
    (sz : Fin b → ℕ) (fit : (∑ j, sz j) ≤ k) (j : Fin b) (a : Fin (sz j)) :
    (goodsListRequest G sz fit j a).2.1 ≤ (goodsListRequest G sz fit j a).2.2 :=
  G.request_legal hG _ _

theorem sampledGrid_valid {m : ℕ} (x : Fin m → Point) (hx : GridStage.GoodRaw x) :
    Grid.Valid (b := m + 1) (GridCells.grid x) :=
  ⟨GridCells.grid_zero x, GridCells.grid_last x, GridCells.strictMono_grid x hx.1 hx.2⟩

/-- This complete table is for the proof. Each measured entry will use the
same number because the physical closed query differs only at endpoints. -/
def gridMassTable {k m : ℕ} (profile : Profile k) (x : Fin m → Point)
    (hn : ∀ i, (profile i).total = 1) : Thresholds.MassTable k (m + 1) where
  mass i j := (profile i).measure.real (GridCells.ownedCell x j)
  nonneg _ _ := measureReal_nonneg
  row_total i := by
    have hpair : Pairwise (Function.onFun Disjoint (GridCells.ownedCell x)) := by
      intro j l hjl
      rw [Function.onFun, Set.disjoint_left]
      intro y hj hl
      obtain ⟨_, _, huniq⟩ := GridCells.ownedCell_partition x y
      exact hjl ((huniq j hj).trans (huniq l hl).symm)
    have hcover : (⋃ j, GridCells.ownedCell x j) = univ := by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨j, hj, _⟩ := GridCells.ownedCell_partition x y
      exact mem_iUnion.2 ⟨j, hj⟩
    rw [← measureReal_iUnion_fintype hpair (GridCells.measurableSet_ownedCell x)
      (fun _ => measure_ne_top _ _), hcover]
    exact hn i

theorem gridMassTable_eval {k m : ℕ} (profile : Profile k) (x : Fin m → Point)
    (hn : ∀ i, (profile i).total = 1) (i : Agent k) (j : Fin (m + 1)) :
    runEval profile (Grid.request (GridCells.grid x) i j) =
      (gridMassTable profile x hn).mass i j :=
  congrArg ENNReal.toReal (GridCells.measure_closedCell_eq_ownedCell (profile i).measure x j)

/-- The reference computation starts with one uniform draw followed by one
evaluation per cell. The draw remains private from the cut policy. -/
def referenceStart {k : ℕ} (start : History k × QueryHistory k) (rank : Point) :
    History k × QueryHistory k :=
  (start.1.push (.inr (.inr rank)), start.2)

theorem reference_replayed {k b : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (G : Grid b) (hk : 0 < k)
    (start : History k × QueryHistory k) (seed : Seed) (draws : ℕ)
    (hdraw : p.next start.1 = .inr (.inl ()))
    (hnext : ∀ t : Fin b,
      p.next (evalBlock profile (referenceRequests G hk (seed draws))
        (referenceStart start (seed draws)) t.val).1 =
        .inl (.inl (referenceRequests G hk (seed draws) t)))
    (t : ℕ) (ht : t ≤ b) :
    let out := evalBlock profile (referenceRequests G hk (seed draws))
      (referenceStart start (seed draws)) t
    p.runFrom profile policy seed (.running start.1 start.2 draws) (1 + t) =
      .running out.1 out.2 (draws + 1) := by
  induction t with
  | zero => simp [Protocol.runFrom, Protocol.advance, hdraw, evalBlock, referenceStart]
  | succ t ih =>
    have hlt : t < b := ht
    change p.advance profile policy seed
      (p.runFrom profile policy seed (.running start.1 start.2 draws) (1 + t)) = _
    rw [ih hlt.le, Protocol.advance, hnext ⟨t, hlt⟩]
    simp [evalBlock, hlt, pushEval, runEval]


/-- Read a history at a chronological position. Earlier values are unchanged
by extension, even though the underlying model stores the latest value first. -/
def observedEvent {k : ℕ} (h : History k) (t : ℕ) : Event k :=
  if ht : t < h.1 then h.2 ⟨h.1 - 1 - t, by omega⟩ else .inr (.inr 0)

theorem observedEvent_push_old {k : ℕ} (h : History k) (e : Event k) (t : ℕ) (ht : t < h.1) :
    observedEvent (h.push e) t = observedEvent h t := by
  have ht' : t < (h.push e).1 := by change t < h.1 + 1; omega
  rw [observedEvent, dite_eq_left ht', observedEvent, dite_eq_left ht]
  have he : (⟨(h.push e).1 - 1 - t, by omega⟩ : Fin (h.push e).1) =
      (⟨h.1 - 1 - t, by omega⟩ : Fin h.1).succ := by
    apply Fin.ext
    change (h.1 + 1) - 1 - t = (h.1 - 1 - t) + 1
    omega
  rw [he]
  simp only [History.push, Fin.cons_succ]

theorem observedEvent_push_new {k : ℕ} (h : History k) (e : Event k) :
    observedEvent (h.push e) h.1 = e := by
  have ht : h.1 < (h.push e).1 := Nat.lt_succ_self _
  rw [observedEvent, dite_eq_left ht]
  have he : (⟨(h.push e).1 - 1 - h.1, by omega⟩ : Fin (h.push e).1) =
      (0 : Fin (h.1 + 1)) := Fin.ext (by simp [History.push])
  rw [he]
  rfl

theorem measurable_observedEvent {k : ℕ} :
    Measurable (fun z : ℕ × History k => observedEvent z.2 z.1) := by
  apply Replay.measurable_prod_sigma
  intro m
  apply measurable_from_prod_countable_right
  intro t
  by_cases ht : t < m
  · simpa [observedEvent, ht] using
      (measurable_pi_apply (X := fun _ : Fin m => Event k) ⟨m - 1 - t, by omega⟩)
  · simp [observedEvent, ht]

def drawAt {k : ℕ} (h : History k) (t : ℕ) : Point :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id) (observedEvent h t)

def cutAt {k : ℕ} (h : History k) (t : ℕ) : Point :=
  Sum.elim (fun _ => 0) (Sum.elim Prod.snd (fun _ => 0)) (observedEvent h t)

def evalAt {k : ℕ} (h : History k) (t : ℕ) : ℝ :=
  Sum.elim Prod.snd (fun _ => 0) (observedEvent h t)

theorem measurable_drawAt {k : ℕ} : Measurable (fun z : ℕ × History k => drawAt z.2 z.1) :=
  (measurable_const.sumElim (measurable_const.sumElim measurable_id)).comp measurable_observedEvent

theorem measurable_cutAt {k : ℕ} : Measurable (fun z : ℕ × History k => cutAt z.2 z.1) :=
  (measurable_const.sumElim (measurable_snd.sumElim measurable_const)).comp measurable_observedEvent

theorem measurable_evalAt {k : ℕ} : Measurable (fun z : ℕ × History k => evalAt z.2 z.1) :=
  (measurable_snd.sumElim measurable_const).comp measurable_observedEvent

theorem measurable_historyLength {k : ℕ} :
    Measurable (fun h : History k => h.1) := by
  have hh : Measurable (fun z : Unit × History k => z.2.1) :=
    Replay.measurable_prod_sigma (fun _ => measurable_const)
  have hp : Measurable (fun h : History k => ((), h)) := measurable_const.prodMk measurable_id
  exact hh.comp hp

/-- Recover each paid grid cut from its fixed three-event frame. -/
def observedGridCuts {k : ℕ} (m : ℕ) (entry : ℕ) (h : History k) : Fin m → Point :=
  fun j => cutAt h (entry + 3 * j.val + 2)

theorem measurable_observedGridCuts {k : ℕ} (m : ℕ) :
    Measurable (fun z : ℕ × History k => observedGridCuts m z.1 z.2) := by
  apply Measurable.of_eval
  intro j
  have ht : Measurable (fun t : ℕ => t + 3 * j.val + 2) := measurable_of_countable _
  exact measurable_cutAt.comp ((ht.comp measurable_fst).prodMk measurable_snd)

theorem observedGridCuts_trace {k : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (m : ℕ) (rank : Fin m → GridStage.Ranks) :
    observedGridCuts m h.1 (GridStage.trace hk policy h qh m rank).history =
      (GridStage.trace hk policy h qh m rank).raw := by
  induction m with
  | zero => ext i; exact i.elim0
  | succ m ih =>
    let tr := GridStage.trace hk policy h qh m (Fin.init rank)
    have hsize : tr.history.1 = h.1 + 3 * m := (GridStage.trace_counts ..).2
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [observedGridCuts, GridStage.trace, GridStage.appendSample, Fin.snoc_last]
      change cutAt ((GridStage.recordDraws tr.history (rank (Fin.last m))).push _) _ = _
      have he : h.1 + 3 * (Fin.last m).val + 2 =
          (GridStage.recordDraws tr.history (rank (Fin.last m))).1 := by
        simp [GridStage.recordDraws, History.push, hsize, Nat.add_assoc]
      simp only [cutAt, he, observedEvent_push_new, Sum.elim_inr, Sum.elim_inl]
    · have hi : h.1 + 3 * i.castSucc.val + 2 < tr.history.1 := by
        change h.1 + 3 * i.val + 2 < tr.history.1
        rw [hsize]
        have hi := i.isLt
        omega
      have hobs : cutAt tr.history (h.1 + 3 * i.val + 2) = tr.raw i :=
        congrFun (ih (Fin.init rank)) i
      simp only [observedGridCuts, GridStage.trace, GridStage.appendSample, Fin.snoc_castSucc]
      change cutAt ((GridStage.recordDraws tr.history (rank (Fin.last m))).push _)
        (h.1 + 3 * i.castSucc.val + 2) = _
      unfold cutAt GridStage.recordDraws
      rw [observedEvent_push_old, observedEvent_push_old, observedEvent_push_old]
      · exact hobs
      · exact hi
      · exact hi.trans (Nat.lt_succ_self _)
      · exact hi.trans (Nat.lt_succ_of_lt (Nat.lt_succ_self _))


theorem measurableSet_goodRaw {m : ℕ} :
    MeasurableSet {x : Fin m → Point | GridStage.GoodRaw x} := by
  have heq : {x : Fin m → Point | GridStage.GoodRaw x} =
      (⋂ (i : Fin m) (j : Fin m) (_ : i ≠ j), {x | x i ≠ x j}) ∩
        (⋂ i : Fin m, {x | (0 : Point) < x i} ∩ {x | x i < 1}) := by
    ext x
    simp only [GridStage.GoodRaw, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr ⟨fun hf _ _ hij h => hij (hf h),
      fun h i j he => by by_contra hne; exact h i j hne he⟩
      Iff.rfl
  rw [heq]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl).inter ?_
  exact MeasurableSet.iInter fun i =>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

def frontStop {k : ℕ} : Step k :=
  .inr (.inr ⟨0, Fin.elim0⟩)

private def gridCutRequestAt {k : ℕ} (hk : 0 < k) (h : History k)
    (frameStart : ℕ) : CutQuery k :=
  GridStage.request hk (drawAt h frameStart, drawAt h (frameStart + 1))

private def observedReferenceRequest {k : ℕ} (hk : 0 < k) (m : ℕ) (entry : ℕ)
    (h : History k) (j : Fin (m + 1)) : EvalQuery k :=
  referenceRequests (GridCells.grid (observedGridCuts m entry h)) hk
    (drawAt h (entry + 3 * m)) j

/-- A left result hands off to initial-list construction. A rejected grid
returns the stop token after recording every grid cut. -/
def frontActionAt {k : ℕ} (hk : 0 < k) (m t entry : ℕ) (h : History k) : Unit ⊕ Step k :=
  if t < 3 * m then
    if t % 3 = 2 then .inr (.inl (.inr (gridCutRequestAt hk h (entry + 3 * (t / 3)))))
    else .inr (.inr (.inl ()))
  else if GridStage.GoodRaw (observedGridCuts m entry h) then
    if t = 3 * m then .inr (.inr (.inl ()))
    else if hj : t - (3 * m + 1) < m + 1 then
      .inr (.inl (.inl (observedReferenceRequest hk m entry h ⟨t - (3 * m + 1), hj⟩)))
    else .inl ()
  else .inr frontStop

theorem measurable_frontActionAt {k : ℕ} (hk : 0 < k) (m t : ℕ) :
    Measurable (fun z : ℕ × History k => frontActionAt hk m t z.1 z.2) := by
  by_cases ht : t < 3 * m
  · by_cases hc : t % 3 = 2
    · let atFrame (z : ℕ × History k) := (z.1 + 3 * (t / 3), z.2)
      have hf : Measurable atFrame :=
        ((measurable_of_countable (fun l : ℕ => l + 3 * (t / 3))).comp measurable_fst).prodMk
          measurable_snd
      have hs : Measurable (fun z : ℕ × History k => (z.1 + 1, z.2)) :=
        ((measurable_of_countable (fun l : ℕ => l + 1)).comp measurable_fst).prodMk measurable_snd
      have hr := (GridStage.measurable_request hk).comp
        ((measurable_drawAt.comp hf).prodMk (measurable_drawAt.comp (hs.comp hf)))
      simpa [frontActionAt, ht, hc, gridCutRequestAt, atFrame, Function.comp_def] using
        measurable_inr.comp (measurable_inl.comp (measurable_inr.comp hr))
    · simp [frontActionAt, ht, hc]
  · simp only [frontActionAt, ht, ite_false]
    apply Measurable.ite (measurableSet_goodRaw.preimage (measurable_observedGridCuts m))
    · by_cases he : t = 3 * m
      · simp [he]
      · by_cases hj : t - (3 * m + 1) < m + 1
        · let j : Fin (m + 1) := ⟨t - (3 * m + 1), hj⟩
          have hg := GridCells.measurable_grid.comp (measurable_observedGridCuts (k := k) m)
          have hf : Measurable (fun z : ℕ × History k => (z.1 + 3 * m, z.2)) :=
            ((measurable_of_countable (fun l : ℕ => l + 3 * m)).comp measurable_fst).prodMk
              measurable_snd
          have hq := ((measurable_pi_apply j).comp (measurable_referenceRequests hk)).comp
            (hg.prodMk (measurable_drawAt.comp hf))
          simpa [he, hj, j, observedReferenceRequest, Function.comp_def] using
            measurable_inr.comp (measurable_inl.comp (measurable_inl.comp hq))
        · simp [he, hj]
    · exact measurable_const

def frontAction {k : ℕ} (hk : 0 < k) (m entry : ℕ) (h : History k) : Unit ⊕ Step k :=
  frontActionAt hk m (h.1 - entry) entry h

theorem measurable_frontAction {k : ℕ} (hk : 0 < k) (m : ℕ) :
    Measurable (fun z : ℕ × History k => frontAction hk m z.1 z.2) := by
  have hf : Measurable (fun z : ℕ × (ℕ × History k) =>
      frontActionAt hk m z.1 z.2.1 z.2.2) :=
    measurable_from_prod_countable_right (measurable_frontActionAt hk m)
  have ht : Measurable (fun z : ℕ × History k => z.2.1 - z.1) :=
    (measurable_of_countable (fun z : ℕ × ℕ => z.1 - z.2)).comp
      ((measurable_historyLength.comp measurable_snd).prodMk measurable_fst)
  exact hf.comp (ht.prodMk measurable_id)


theorem frontAction_gridFrame {k : ℕ} (hk : 0 < k) (m entry j : ℕ) (hj : j < m)
    (h : History k) (hsize : h.1 = entry + 3 * j) (r : GridStage.Ranks) :
    frontAction hk m entry h = .inr (.inr (.inl ())) ∧
    frontAction hk m entry (h.push (.inr (.inr r.1))) = .inr (.inr (.inl ())) ∧
    frontAction hk m entry (GridStage.recordDraws h r) =
      .inr (.inl (.inr (GridStage.request hk r))) := by
  have ht₀ : h.1 - entry = 3 * j := by omega
  have ht₁ : (h.push (.inr (.inr r.1))).1 - entry = 3 * j + 1 := by
    change h.1 + 1 - entry = _
    omega
  have ht₂ : (GridStage.recordDraws h r).1 - entry = 3 * j + 2 := by
    change h.1 + 1 + 1 - entry = _
    omega
  have hlt₀ : 3 * j < 3 * m := by omega
  have hlt₁ : 3 * j + 1 < 3 * m := by omega
  have hlt₂ : 3 * j + 2 < 3 * m := by omega
  have hmod₂ : (3 * j + 2) % 3 = 2 := by omega
  have hbase : entry + 3 * ((3 * j + 2) / 3) = h.1 := by omega
  refine ⟨by simp [frontAction, ht₀, frontActionAt, hlt₀],
    by simp [frontAction, ht₁, frontActionAt, hlt₁], ?_⟩
  have hr₀ : drawAt (GridStage.recordDraws h r) h.1 = r.1 := by
    unfold drawAt GridStage.recordDraws
    rw [observedEvent_push_old _ _ _ (Nat.lt_succ_self h.1), observedEvent_push_new]
    rfl
  have hr₁ : drawAt (GridStage.recordDraws h r) (h.1 + 1) = r.2 := by
    unfold drawAt GridStage.recordDraws
    change Sum.elim _ _ (observedEvent
      ((h.push (.inr (.inr r.1))).push (.inr (.inr r.2)))
      (h.push (.inr (.inr r.1))).1) = _
    rw [observedEvent_push_new]
    rfl
  simp [frontAction, ht₂, frontActionAt, hlt₂, hmod₂, gridCutRequestAt, hbase, hr₀, hr₁]

/-- Dispatch a later phase only after the initial sampler and reference row. -/
def frontNext {k : ℕ} (hk : 0 < k) (m entry : ℕ) (later : History k → Step k)
    (h : History k) : Step k :=
  (frontAction hk m entry h).elim (fun _ => later h) id

def frontProtocol {k : ℕ} (hk : 0 < k) (m entry : ℕ) (later : History k → Step k)
    (hlater : Measurable later) : Protocol k where
  next := frontNext hk m entry later
  measurable_next := by
    have hcase : Measurable (fun z : History k × (Unit ⊕ Step k) =>
        z.2.elim (fun _ => later z.1) id) :=
      Replay.measurable_prod_sum (hlater.comp measurable_fst) measurable_snd
    have hfront : Measurable (fun h : History k => frontAction hk m entry h) :=
      (measurable_frontAction hk m).comp (measurable_const.prodMk measurable_id)
    exact hcase.comp (measurable_id.prodMk hfront)

/-- The actual front controller executes the paid grid cuts even on tapes
whose grid will be rejected. Its draw cursor is exactly two per cut. -/
theorem frontProtocol_replay_grid {k : ℕ} (hk : 0 < k) (m : ℕ)
    (later : History k → Step k) (hlater : Measurable later) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (draws : ℕ) :
    let tr := GridStage.trace hk policy h qh m (GridStage.rankBlock seed draws m)
    (frontProtocol hk m h.1 later hlater).runFrom profile policy seed
      (.running h qh draws) (3 * m) = .running tr.history tr.transcript (draws + 2 * m) := by
  apply GridStage.replay_grid
  intro j hj
  let tr := GridStage.trace hk policy h qh j (GridStage.rankBlock seed draws j)
  have hsize : tr.history.1 = h.1 + 3 * j := (GridStage.trace_counts ..).2
  obtain ⟨h₀, h₁, h₂⟩ := frontAction_gridFrame hk m h.1 j hj tr.history hsize
    (GridStage.rankPair seed (draws + 2 * j))
  dsimp only [tr] at h₀ h₁ h₂
  exact ⟨by simp [frontProtocol, frontNext, h₀],
    by simp [frontProtocol, frontNext, h₁],
    by simp [frontProtocol, frontNext, h₂]⟩

theorem frontAction_after_grid {k : ℕ} (hk : 0 < k) (m entry : ℕ)
    (h : History k) (hsize : h.1 = entry + 3 * m) :
    frontAction hk m entry h =
      if GridStage.GoodRaw (observedGridCuts m entry h) then .inr (.inr (.inl ()))
      else .inr frontStop := by
  have ht : h.1 - entry = 3 * m := by omega
  simp [frontAction, ht, frontActionAt]

private theorem observedGridCuts_push_after {k : ℕ} (m entry : ℕ) (h : History k)
    (hsize : entry + 3 * m ≤ h.1) (e : Event k) :
    observedGridCuts m entry (h.push e) = observedGridCuts m entry h := by
  funext j
  have hj := j.isLt
  have hj' : entry + 3 * j.val + 2 < h.1 := by omega
  simp only [observedGridCuts, cutAt, observedEvent_push_old h e _ hj']


theorem observedEvent_evalBlock {k b : ℕ} (profile : Profile k)
    (requests : Fin b → EvalQuery k) (start : History k × QueryHistory k)
    (t : ℕ) (ht : t ≤ b) (j : Fin b) (hj : j.val < t) :
    observedEvent (evalBlock profile requests start t).1 (start.1.1 + j.val) =
      .inl (requests j, runEval profile (requests j)) := by
  induction t with
  | zero => exact False.elim ((Nat.not_lt_zero _) hj)
  | succ t ih =>
    have hlt : t < b := ht
    have hh := (evalBlock_counts profile requests start t hlt.le).1
    simp only [evalBlock, dite_eq_left hlt, pushEval]
    by_cases he : j.val = t
    · have hfin : j = ⟨t, hlt⟩ := Fin.ext he
      subst j
      rw [← hh, observedEvent_push_new]
    · have hj' : j.val < t := by omega
      rw [observedEvent_push_old _ _ _ (by rw [hh]; omega)]
      exact ih hlt.le hj'

/-- Read the complete reference row from its fixed chronological positions. -/
def observedReferenceMass {k : ℕ} (m entry : ℕ) (h : History k) (j : Fin (m + 1)) : ℝ :=
  evalAt h (entry + 3 * m + 1 + j.val)

theorem measurable_observedReferenceMass {k : ℕ} (m : ℕ) :
    Measurable (fun z : ℕ × History k => observedReferenceMass m z.1 z.2) := by
  apply Measurable.of_eval
  intro j
  have ht : Measurable (fun t : ℕ => t + 3 * m + 1 + j.val) := measurable_of_countable _
  exact measurable_evalAt.comp ((ht.comp measurable_fst).prodMk measurable_snd)

theorem frontAction_reference_request {k : ℕ} (hk : 0 < k) (m entry : ℕ)
    (h : History k) (j : Fin (m + 1)) (hsize : h.1 = entry + 3 * m + 1 + j.val)
    (hgood : GridStage.GoodRaw (observedGridCuts m entry h)) :
    frontAction hk m entry h = .inr (.inl (.inl (observedReferenceRequest hk m entry h j))) := by
  have ht : h.1 - entry = 3 * m + 1 + j.val := by omega
  have hm : ¬3 * m + 1 + j.val < 3 * m := by omega
  have hne : 3 * m + 1 + j.val ≠ 3 * m := by omega
  have hj : 3 * m + 1 + j.val - (3 * m + 1) = j.val := by omega
  simp [frontAction, ht, frontActionAt, hm, hgood, hne, hj, j.isLt]

private theorem referenceBlock_preserves_grid {k : ℕ} (hk : 0 < k) (m entry : ℕ)
    (profile : Profile k) (h : History k) (qh : QueryHistory k)
    (hsize : h.1 = entry + 3 * m) (rank : Point) (t : ℕ) (ht : t ≤ m + 1) :
    let G := GridCells.grid (observedGridCuts m entry h)
    let st := referenceStart (h, qh) rank
    let out := evalBlock profile (referenceRequests G hk rank) st t
    observedGridCuts m entry out.1 = observedGridCuts m entry h ∧
      drawAt out.1 (entry + 3 * m) = rank := by
  dsimp only
  induction t with
  | zero =>
    simp only [evalBlock, referenceStart]
    constructor
    · exact observedGridCuts_push_after m entry h hsize.ge _
    · rw [← hsize]
      simp [drawAt, observedEvent_push_new]
  | succ t ih =>
    have hlt : t < m + 1 := ht
    have hprev := ih hlt.le
    let st := referenceStart (h, qh) rank
    let G := GridCells.grid (observedGridCuts m entry h)
    let requests := referenceRequests G hk rank
    let mid := evalBlock profile requests st t
    have hmid : mid.1.1 = entry + 3 * m + 1 + t := by
      have hc := (evalBlock_counts profile requests st t hlt.le).1
      simpa [mid, st, referenceStart, History.push, hsize] using hc
    simp only [evalBlock, dite_eq_left hlt, pushEval]
    change observedGridCuts m entry (mid.1.push _) = _ ∧
      drawAt (mid.1.push _) (entry + 3 * m) = rank
    constructor
    · rw [observedGridCuts_push_after _ _ _ (by omega)]
      exact hprev.1
    · unfold drawAt at hprev ⊢
      rw [observedEvent_push_old _ _ _ (by omega)]
      exact hprev.2

/-- The reached reference stage executes exactly one draw and the scheduled
physical evaluations. The handoff cannot change the recorded grid or row. -/
theorem frontProtocol_replay_reference {k : ℕ} (hk : 0 < k) (m entry : ℕ)
    (later : History k → Step k) (hlater : Measurable later) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (draws : ℕ)
    (hsize : h.1 = entry + 3 * m) (hgood : GridStage.GoodRaw (observedGridCuts m entry h)) :
    let G := GridCells.grid (observedGridCuts m entry h)
    let rank := seed draws
    let requests := referenceRequests G hk rank
    let out := evalBlock profile requests (referenceStart (h, qh) rank) (m + 1)
    (frontProtocol hk m entry later hlater).runFrom profile policy seed (.running h qh draws)
        (1 + (m + 1)) = .running out.1 out.2 (draws + 1) ∧
      ∀ j, observedReferenceMass m entry out.1 j = runEval profile (requests j) := by
  let G := GridCells.grid (observedGridCuts m entry h)
  let rank := seed draws
  let requests := referenceRequests G hk rank
  let st := referenceStart (h, qh) rank
  let p := frontProtocol hk m entry later hlater
  have hdraw : p.next h = .inr (.inl ()) := by
    simp [p, frontProtocol, frontNext, frontAction_after_grid hk m entry h hsize, hgood]
  have hnext (j : Fin (m + 1)) : p.next (evalBlock profile requests st j.val).1 =
      .inl (.inl (requests j)) := by
    let mid := evalBlock profile requests st j.val
    have hmid : mid.1.1 = entry + 3 * m + 1 + j.val := by
      have hc := (evalBlock_counts profile requests st j.val j.isLt.le).1
      simpa [mid, st, referenceStart, History.push, hsize] using hc
    have hpres := referenceBlock_preserves_grid hk m entry profile h qh hsize rank j.val j.isLt.le
    change observedGridCuts m entry mid.1 = observedGridCuts m entry h ∧
      drawAt mid.1 (entry + 3 * m) = rank at hpres
    have hgood' : GridStage.GoodRaw (observedGridCuts m entry mid.1) := hpres.1 ▸ hgood
    change p.next mid.1 = _
    simp [p, frontProtocol, frontNext, frontAction_reference_request hk m entry mid.1 j hmid hgood',
      observedReferenceRequest, hpres.1, hpres.2, requests, G]
  refine ⟨reference_replayed p profile policy G hk (h, qh) seed draws hdraw hnext _ le_rfl, ?_⟩
  intro j
  have hv := observedEvent_evalBlock profile requests st (m + 1) le_rfl j j.isLt
  have hst : st.1.1 = entry + 3 * m + 1 := by simp [st, referenceStart, History.push, hsize]
  change evalAt (evalBlock profile requests st (m + 1)).1 (entry + 3 * m + 1 + j.val) =
    runEval profile (requests j)
  simp [evalAt, ← hst, hv]


theorem mem_goodsList_iff {k b : ℕ} (sz : Fin b → ℕ) (fit : (∑ j, sz j) ≤ k)
    (j : Fin b) (i : Agent k) :
    i ∈ goodsList sz fit j ↔ goodsListOffset sz j.val ≤ i.val ∧
      i.val < goodsListOffset sz (j.val + 1) := by
  rw [goodsListOffset_succ]
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.1 h
    have he : goodsListOffset sz j.val + a.val = i.val := congrArg Fin.val ha
    have hlt := a.isLt
    omega
  · rintro ⟨hlo, hhi⟩
    let a : Fin (sz j) := ⟨i.val - goodsListOffset sz j.val, by omega⟩
    refine Finset.mem_map.2 ⟨a, Finset.mem_univ _, Fin.ext ?_⟩
    change goodsListOffset sz j.val + (i.val - goodsListOffset sz j.val) = i.val
    omega

private theorem goods_offset_slot {b : ℕ} (sz : Fin b → ℕ) (index : ℕ)
    (hi : index < ∑ j, sz j) :
    ∃ j : Fin b, goodsListOffset sz j.val ≤ index ∧
      index < goodsListOffset sz (j.val + 1) := by
  classical
  have had : ∃ t : ℕ, index < goodsListOffset sz t :=
    ⟨b, by simpa only [goodsListOffset_end] using hi⟩
  let t := Nat.find had
  have ht : index < goodsListOffset sz t := Nat.find_spec had
  have htb : t ≤ b := Nat.find_min' had (by simpa only [goodsListOffset_end] using hi)
  have htpos : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    simp [hz, goodsListOffset] at ht
  let j : Fin b := ⟨t - 1, by omega⟩
  have hj : j.val + 1 = t := by dsimp [j]; omega
  refine ⟨j, le_of_not_gt (Nat.find_min had (show j.val < t by omega)), ?_⟩
  rwa [hj]

/-- The measured size vector alone decides the cell of each paid list query. -/
def goodsCellAt {b : ℕ} (sz : Fin b → ℕ) (index : ℕ) : Unit ⊕ Fin b :=
  if h : index < ∑ j, sz j then .inr (goods_offset_slot sz index h).choose else .inl ()

theorem goodsCellAt_spec {k b : ℕ} (sz : Fin b → ℕ) (fit : (∑ j, sz j) ≤ k)
    (i : Agent k) (hi : i.val < ∑ j, sz j) :
    ∃ j, goodsCellAt sz i.val = .inr j ∧ i ∈ goodsList sz fit j := by
  refine ⟨(goods_offset_slot sz i.val hi).choose, ?_, ?_⟩
  · simp [goodsCellAt, hi]
  · exact (mem_goodsList_iff sz fit _ _).2 (goods_offset_slot sz i.val hi).choose_spec

def goodsActionAt {k b : ℕ} (G : Grid b) (sz : Fin b → ℕ) (index : ℕ) :
    Unit ⊕ EvalQuery k :=
  if h : index < k then
    (goodsCellAt sz index).map id (G.request ⟨index, h⟩)
  else .inl ()

theorem measurable_goodsActionAt {k b : ℕ} :
    Measurable (fun z : Grid b × ((Fin b → ℕ) × ℕ) => goodsActionAt (k := k) z.1 z.2.1 z.2.2) := by
  apply measurable_from_prod_countable_left
  rintro ⟨sz, i⟩
  by_cases hi : i < k
  · cases hc : goodsCellAt sz i with
    | inl u => simp [goodsActionAt, hi, hc]
    | inr j =>
      have hreq : Measurable (fun G : Grid b => G.request (⟨i, hi⟩ : Agent k) j) :=
        (measurable_grid_request j).comp (measurable_id.prodMk measurable_const)
      simpa [goodsActionAt, hi, hc, Function.comp_def] using measurable_inr.comp hreq
  · simp [goodsActionAt, hi]

theorem goodsActionAt_spec {k b : ℕ} (G : Grid b) (hG : G.Valid) (sz : Fin b → ℕ)
    (fit : (∑ j, sz j) ≤ k) (i : ℕ) (hi : i < ∑ j, sz j) :
    ∃ j : Fin b, ∃ a : Agent k, a.val = i ∧ a ∈ goodsList sz fit j ∧
      goodsActionAt G sz i = .inr (G.request a j) ∧ (G.request a j).2.1 ≤ (G.request a j).2.2 := by
  let a : Agent k := ⟨i, hi.trans_le fit⟩
  obtain ⟨j, hj, hja⟩ := goodsCellAt_spec sz fit a hi
  refine ⟨j, a, rfl, hja, ?_, G.request_legal hG a j⟩
  have hlt : i < k := hi.trans_le fit
  have hj' : goodsCellAt sz i = .inr j := hj
  simp [goodsActionAt, hlt, hj', a]


/-- Physical list commands depend on the observed reference row. The first
potential list query is immediately after the reference block. -/
def goodsAction {k : ℕ} (γ a : ℝ) (m entry : ℕ) (h : History k) : Unit ⊕ EvalQuery k :=
  goodsActionAt (GridCells.grid (observedGridCuts m entry h))
    (goodsListSize γ a (observedReferenceMass m entry h))
    (h.1 - (entry + 3 * m + 1 + (m + 1)))

theorem measurable_goodsAction {k : ℕ} (γ : ℝ) (m : ℕ) :
    Measurable (fun z : ℝ × (ℕ × History k) => goodsAction γ z.1 m z.2.1 z.2.2) := by
  let X := ℝ × (ℕ × History k)
  have hgrid : Measurable (fun z : X => GridCells.grid (observedGridCuts m z.2.1 z.2.2)) :=
    (GridCells.measurable_grid.comp (measurable_observedGridCuts m)).comp measurable_snd
  have hmass : Measurable (fun z : X => observedReferenceMass m z.2.1 z.2.2) :=
    (measurable_observedReferenceMass m).comp measurable_snd
  have hsz := (measurable_goodsListSize γ).comp (measurable_fst.prodMk hmass)
  have htime : Measurable (fun z : X => z.2.2.1 - (z.2.1 + 3 * m + 1 + (m + 1))) :=
    (measurable_of_countable (fun ns : ℕ × ℕ => ns.1 - (ns.2 + 3 * m + 1 + (m + 1)))).comp
      ((measurable_historyLength.comp measurable_snd.snd).prodMk measurable_snd.fst)
  exact measurable_goodsActionAt.comp (hgrid.prodMk (hsz.prodMk htime))

def goodsNext {k : ℕ} (γ a : ℝ) (m entry : ℕ) (later : History k → Step k)
    (h : History k) : Step k :=
  (goodsAction γ a m entry h).elim (fun _ => later h) (fun q => .inl (.inl q))

theorem measurable_goodsNext {k : ℕ} (γ a : ℝ) (m entry : ℕ) (later : History k → Step k)
    (hlater : Measurable later) : Measurable (goodsNext γ a m entry later) := by
  have hcase : Measurable (fun z : History k × (Unit ⊕ EvalQuery k) =>
      z.2.elim (fun _ => later z.1) (fun q => .inl (.inl q))) :=
    Replay.measurable_prod_sum (hlater.comp measurable_fst)
      (measurable_inl.comp (measurable_inl.comp measurable_snd))
  have hs : Measurable (fun h : History k => goodsAction γ a m entry h) :=
    (measurable_goodsAction γ m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact hcase.comp (measurable_id.prodMk hs)

private theorem observedReferenceMass_push_after {k : ℕ} (m entry : ℕ) (h : History k)
    (hsize : entry + 3 * m + 1 + (m + 1) ≤ h.1) (e : Event k) :
    observedReferenceMass m entry (h.push e) = observedReferenceMass m entry h := by
  funext j
  have ht : entry + 3 * m + 1 + j.val < h.1 := by have := j.isLt; omega
  simp only [observedReferenceMass, evalAt, observedEvent_push_old h e _ ht]

theorem frontAction_handoff {k : ℕ} (hk : 0 < k) (m entry : ℕ) (h : History k)
    (hsize : entry + 3 * m + 1 + (m + 1) ≤ h.1)
    (hgood : GridStage.GoodRaw (observedGridCuts m entry h)) :
    frontAction hk m entry h = .inl () := by
  have ha : ¬h.1 - entry < 3 * m := by omega
  have hb : h.1 - entry ≠ 3 * m := by omega
  have hc : ¬h.1 - entry - (3 * m + 1) < m + 1 := by omega
  simp [frontAction, frontActionAt, ha, hb, hc, hgood]

private theorem goodsBlock_preserves_front {k : ℕ} (m entry : ℕ) (profile : Profile k)
    (start : History k × QueryHistory k)
    (hsize : entry + 3 * m + 1 + (m + 1) ≤ start.1.1)
    {size : ℕ} (requests : Fin size → EvalQuery k) (t : ℕ) (ht : t ≤ size) :
    let out := (evalBlock profile requests start t).1
    observedGridCuts m entry out = observedGridCuts m entry start.1 ∧
      observedReferenceMass m entry out = observedReferenceMass m entry start.1 := by
  dsimp only
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have hlt : t < size := ht
    have hp := ih hlt.le
    have hs := (evalBlock_counts profile requests start t hlt.le).1
    simp only [evalBlock, dite_eq_left hlt, pushEval]
    rw [observedGridCuts_push_after _ _ _ (by omega)]
    rw [observedReferenceMass_push_after _ _ _ (by omega)]
    exact hp

/-- The goods list block replays exactly one evaluation per planned agent,
whose index fixes the query order. The decoded grid and reference remain intact. -/
theorem frontProtocol_replay_goods {k : ℕ} (hk : 0 < k) (γ a : ℝ) (m entry : ℕ)
    (later : History k → Step k) (hlater : Measurable later) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (start : History k × QueryHistory k) (draws : ℕ)
    (hsize : start.1.1 = entry + 3 * m + 1 + (m + 1))
    (hgood : GridStage.GoodRaw (observedGridCuts m entry start.1))
    (hfit : (∑ j, goodsListSize γ a (observedReferenceMass m entry start.1) j) ≤ k) :
    let G := GridCells.grid (observedGridCuts m entry start.1)
    let sizes := goodsListSize γ a (observedReferenceMass m entry start.1)
    let total := ∑ j, sizes j
    ∃ requests : Fin total → EvalQuery k,
      (∀ (i : Fin total), ∃ j : Fin (m + 1), ∃ ag : Agent k,
        ag.val = i.val ∧ ag ∈ goodsList sizes hfit j ∧ requests i = Grid.request G ag j) ∧
      ∀ t ≤ total,
        let out := evalBlock profile requests start t
        (frontProtocol hk m entry (goodsNext γ a m entry later)
          (measurable_goodsNext γ a m entry later hlater)).runFrom profile policy seed
          (.running start.1 start.2 draws) t = .running out.1 out.2 draws := by
  dsimp only
  let G := GridCells.grid (observedGridCuts m entry start.1)
  let sizes := goodsListSize γ a (observedReferenceMass m entry start.1)
  let total := ∑ j, sizes j
  let program := frontProtocol hk m entry (goodsNext γ a m entry later)
    (measurable_goodsNext γ a m entry later hlater)
  have hs (i : Fin total) : ∃ j : Fin (m + 1), ∃ ag : Agent k, ag.val = i.val ∧
      ag ∈ goodsList sizes hfit j ∧ goodsActionAt G sizes i.val = .inr (Grid.request G ag j) := by
    obtain ⟨j, ag, he, hmem, hq, _⟩ :=
      goodsActionAt_spec G (sampledGrid_valid _ hgood) sizes hfit i.val i.isLt
    exact ⟨j, ag, he, hmem, hq⟩
  choose cell agent certified using hs
  let requests (i : Fin total) := Grid.request G (agent i) (cell i)
  have hnext (i : Fin total) :
      program.next (evalBlock profile requests start i.val).1 = .inl (.inl (requests i)) := by
    let h := (evalBlock profile requests start i.val).1
    have hlen : h.1 = start.1.1 + i.val := (evalBlock_counts profile requests start i.val i.isLt.le).1
    have hp := goodsBlock_preserves_front m entry profile start hsize.ge requests i.val i.isLt.le
    change observedGridCuts m entry h = observedGridCuts m entry start.1 ∧
      observedReferenceMass m entry h = observedReferenceMass m entry start.1 at hp
    have hgood' : GridStage.GoodRaw (observedGridCuts m entry h) := hp.1 ▸ hgood
    have hidx : h.1 - (entry + 3 * m + 1 + (m + 1)) = i.val := by omega
    have hf := frontAction_handoff hk m entry h (by omega) hgood'
    have hq : goodsActionAt G sizes i.val = .inr (requests i) := (certified i).2.2
    change program.next h = _
    simp only [program, frontProtocol, frontNext, hf, Sum.elim_inl, goodsNext, goodsAction, hp.1,
      hp.2, hidx]
    change (goodsActionAt G sizes i.val).elim _ _ = _
    simp [hq]
  exact ⟨requests, fun i => ⟨cell i, agent i, (certified i).1, (certified i).2.1, rfl⟩,
    fun t ht => evalBlock_replayed program profile policy requests start seed draws hnext t ht⟩


private def codeOption {A : Type*} : Option A → Unit ⊕ A
  | none => .inl ()
  | some a => .inr a

/-- Observable repair memory. It contains the reference and recorded list
values, along with the finite list roster. -/
abbrev RepairData (k b : ℕ) :=
  (Fin b → Finset (Agent k)) × ((Fin b → ℝ) × (Fin b → Agent k → ℝ))

def RepairData.state {k b : ℕ} (s : RepairData k b) : RepairStage.State k b :=
  ⟨s.1, s.2.1, s.2.2⟩

def repairData {k b : ℕ} (s : RepairStage.State k b) : RepairData k b :=
  (s.lists, s.reference, s.mass)

theorem measurable_prefixSum {b : ℕ} (t : ℕ) :
    Measurable (fun d : Fin b → ℝ => Rounding.prefixSum d t) := by
  unfold Rounding.prefixSum
  apply Finset.measurable_sum
  intro j _
  by_cases ht : j < b
  · simp only [Rounding.extend, dite_eq_left ht]
    exact measurable_pi_apply (⟨j, ht⟩ : Fin b)
  · simp only [Rounding.extend, dite_eq_right ht]
    exact measurable_const

private theorem measurable_repair_crossing {b : ℕ} :
    Measurable (fun z : (Fin b → ℝ) × Point => RepairStage.crossing z.1 z.2) := by
  apply measurable_finset_iff.2
  intro j
  apply measurableSet_setOfPred.1
  simp only [RepairStage.crossing, Finset.mem_filter, Finset.mem_univ, true_and]
  have htot : Measurable (fun z : (Fin b → ℝ) × Point => RepairStage.total z.1) := by
    have hm : Measurable (RepairStage.total : (Fin b → ℝ) → ℝ) :=
      Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
    exact hm.comp measurable_fst
  have hrank : Measurable (fun z : (Fin b → ℝ) × Point => z.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  exact measurableSet_lt (hrank.mul htot) ((measurable_prefixSum _).comp measurable_fst)

private theorem measurable_repair_positives {b : ℕ} :
    Measurable (RepairStage.positives : (Fin b → ℝ) → Finset (Fin b)) := by
  apply measurable_finset_iff.2
  intro j
  apply measurableSet_setOfPred.1
  simp only [RepairStage.positives, Finset.mem_filter, Finset.mem_univ, true_and]
  exact measurableSet_lt measurable_const (measurable_pi_apply j)

theorem measurable_repairChooseCell {b : ℕ} :
    Measurable (fun z : (Fin b → ℝ) × Point => codeOption (RepairStage.chooseCell z.1 z.2)) := by
  let decideCell (z : Finset (Fin b) × Finset (Fin b)) : Unit ⊕ Fin b :=
    if hc : z.1.Nonempty then .inr (z.1.min' hc)
    else if hp : z.2.Nonempty then .inr (z.2.max' hp)
    else .inl ()
  have hdecide := (measurable_of_countable decideCell).comp
    (measurable_repair_crossing.prodMk (measurable_repair_positives.comp measurable_fst))
  convert hdecide using 1
  ext ⟨d, u⟩
  by_cases h : (RepairStage.crossing d u).Nonempty
  · simp [RepairStage.chooseCell, decideCell, h, codeOption]
  · by_cases hp : (RepairStage.positives d).Nonempty <;>
      simp [RepairStage.chooseCell, decideCell, h, hp, codeOption]

private theorem measurable_repair_score (kind : Kind) : Measurable (RepairStage.score kind) := by
  cases kind
  · exact measurable_id
  · exact measurable_id.neg

private theorem measurable_repair_mass {k b : ℕ} (j : Fin b) (i : Agent k) :
    Measurable (fun s : RepairData k b => (s.state).mass j i) :=
  (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd.snd)

private theorem measurableSet_repair_list_mem {k b : ℕ} (j : Fin b) (i : Agent k) :
    MeasurableSet {s : RepairData k b | i ∈ (s.state).lists j} := by
  have hset : MeasurableSet {u : Finset (Agent k) | i ∈ u} := MeasurableSet.of_discrete
  exact hset.preimage ((measurable_pi_apply j).comp measurable_fst)

private theorem measurable_repairWorstSet {k b : ℕ} (kind : Kind) (j : Fin b) :
    Measurable (fun s : RepairData k b => RepairStage.worstSet kind s.state j) := by
  apply measurable_finset_iff.2
  intro i
  apply measurableSet_setOfPred.1
  simp only [RepairStage.worstSet, Finset.mem_filter]
  let member (l : Agent k) := {s : RepairData k b | l ∈ s.state.lists j}
  let lower (l : Agent k) := {s : RepairData k b |
    RepairStage.score kind (s.state.mass j i) ≤ RepairStage.score kind (s.state.mass j l)}
  have he : {s : RepairData k b | i ∈ s.state.lists j ∧
      ∀ l ∈ s.state.lists j, RepairStage.score kind (s.state.mass j i) ≤
        RepairStage.score kind (s.state.mass j l)} =
      member i ∩ (⋂ l, (member l)ᶜ ∪ lower l) := by
    ext s
    simp only [member, lower, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    exact and_congr_right (fun _ => forall_congr' fun _ => imp_iff_not_or)
  rw [he]
  apply (measurableSet_repair_list_mem j i).inter
  apply MeasurableSet.iInter
  intro l
  exact (measurableSet_repair_list_mem j l).compl.union
    (measurableSet_le ((measurable_repair_score kind).comp (measurable_repair_mass j i))
      ((measurable_repair_score kind).comp (measurable_repair_mass j l)))

local instance repair_sum_singletons {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] : MeasurableSingletonClass (A ⊕ B) :=
  ⟨fun x => by
    cases x with
    | inl x => simpa only [Set.image_singleton] using (measurableSet_singleton x).inl_image
    | inr x => simpa only [Set.image_singleton] using (measurableSet_singleton x).inr_image⟩

private theorem measurable_repairWorst {k b : ℕ} (kind : Kind) (j : Fin b) :
    Measurable (fun s : RepairData k b => codeOption (RepairStage.worst kind s.state j)) := by
  let decideWorst (s : Finset (Agent k)) : Unit ⊕ Agent k :=
    if h : s.Nonempty then .inr (s.max' h) else .inl ()
  have hf := (measurable_of_countable decideWorst).comp (measurable_repairWorstSet kind j)
  convert hf using 1
  funext s
  by_cases h : (RepairStage.worstSet kind s.state j).Nonempty <;>
    simp [RepairStage.worst, decideWorst, codeOption, h]

theorem measurable_repairDeficit {k b : ℕ} (kind : Kind) :
    Measurable (fun s : RepairData k b => RepairStage.deficit kind s.state) := by
  apply Measurable.of_eval
  intro j
  let lookup (z : RepairData k b × (Unit ⊕ Agent k)) :=
    z.2.elim (fun _ => 0) (fun i => RepairStage.score kind ((z.1.state).mass j i))
  have hlookup : Measurable lookup := by
    apply measurable_from_prod_countable_left
    intro z
    cases z with
    | inl u => exact measurable_const
    | inr i => exact (measurable_repair_score kind).comp (measurable_repair_mass j i)
  have hw := hlookup.comp (measurable_id.prodMk (measurable_repairWorst kind j))
  have href : Measurable (fun s : RepairData k b => RepairStage.score kind (s.state.reference j)) :=
    (measurable_repair_score kind).comp ((measurable_pi_apply j).comp measurable_snd.fst)
  have zero : Measurable (fun _ : RepairData k b => (0 : ℝ)) := measurable_const
  have hd := zero.max (href.sub hw)
  convert hd using 1
  funext s
  cases e : RepairStage.worst kind s.state j <;>
    simp [lookup, RepairStage.deficit, RepairStage.worstValue, codeOption, e, Function.comp_def]

private theorem measurable_repairUnlisted {k b : ℕ} :
    Measurable (fun s : RepairData k b => RepairStage.unlisted s.state) := by
  exact (measurable_of_countable (fun L : RepairStage.Lists k b =>
    Finset.univ \ Finset.univ.biUnion L)).comp measurable_fst

def repairOfferCode {k b : ℕ} (kind : Kind) (s : RepairData k b) (u v : Point) :
    Unit ⊕ (Fin b × Agent k) :=
  codeOption ((RepairStage.chooseOffer kind s.state u v).map fun o => (o.cell, o.agent))

theorem measurable_repairOfferCode {k b : ℕ} (kind : Kind) :
    Measurable (fun z : RepairData k b × (Point × Point) =>
      repairOfferCode kind z.1 z.2.1 z.2.2) := by
  let sample (z : Point × ((Unit ⊕ Fin b) × Finset (Agent k))) : Unit ⊕ (Fin b × Agent k) :=
    z.2.1.elim (fun _ => .inl ()) fun j =>
      if hp : z.2.2.Nonempty then .inr (j, UniformChoice.draw z.2.2 hp z.1) else .inl ()
  have hs : Measurable sample := by
    apply measurable_from_prod_countable_left
    rintro ⟨cell, pool⟩
    cases cell with
    | inl u => exact measurable_const
    | inr j =>
      by_cases hp : pool.Nonempty
      · simpa [sample, hp, Function.comp_def] using
          measurable_inr.comp (measurable_const.prodMk (UniformChoice.measurable_draw pool hp))
      · simp [sample, hp]
  let Z := RepairData k b × (Point × Point)
  have hu : Measurable (fun z : Z => z.2.1) := measurable_snd.fst
  have hv : Measurable (fun z : Z => z.2.2) := measurable_snd.snd
  have hstate : Measurable (fun z : Z => z.1) := measurable_fst
  have hchoice := measurable_repairChooseCell.comp
    (((measurable_repairDeficit kind).comp hstate).prodMk hu)
  have hpool := measurable_repairUnlisted.comp hstate
  have htotal := hs.comp (hv.prodMk (hchoice.prodMk hpool))
  convert htotal using 1
  ext ⟨s, u, v⟩
  cases e : RepairStage.chooseCell (RepairStage.deficit kind s.state) u with
  | none => simp [repairOfferCode, RepairStage.chooseOffer, e, sample, codeOption]
  | some j =>
    by_cases hp : (RepairStage.unlisted s.state).Nonempty <;>
      simp [repairOfferCode, RepairStage.chooseOffer, e, sample, codeOption, hp]


/-- Consuming a fixed private draw block does not advance the query transcript. -/
def fixedDrawHistory {k : ℕ} (h : History k) (seed : Seed) (d : ℕ) : ℕ → History k
  | 0 => h
  | t + 1 => (fixedDrawHistory h seed d t).push (.inr (.inr (seed (d + t))))

theorem fixedDrawHistory_length {k : ℕ} (h : History k) (seed : Seed) (d t : ℕ) :
    (fixedDrawHistory h seed d t).1 = h.1 + t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [fixedDrawHistory, History.push, ih, Nat.add_assoc]

theorem observedFixedDraw {k : ℕ} (h : History k) (seed : Seed) (d t i : ℕ)
    (hi : i < t) : drawAt (fixedDrawHistory h seed d t) (h.1 + i) = seed (d + i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    unfold drawAt at *
    have hlen := fixedDrawHistory_length h seed d t
    by_cases he : i = t
    · rw [he, ← hlen, fixedDrawHistory, observedEvent_push_new]
      rfl
    · have hi' : i < t := by omega
      rw [fixedDrawHistory, observedEvent_push_old
        (fixedDrawHistory h seed d t) _ _ (by omega)]
      exact ih hi'

def fixedDrawNext {k : ℕ} (entry size : ℕ) (later : History k → Step k) (h : History k) :
    Step k :=
  if h.1 < entry + size then .inr (.inl ()) else later h

def fixedDrawProtocol {k : ℕ} (entry size : ℕ) (later : History k → Step k)
    (hlater : Measurable later) : Protocol k where
  next := fixedDrawNext entry size later
  measurable_next := Measurable.ite
    (measurableSet_lt measurable_historyLength measurable_const) measurable_const hlater

theorem fixedDrawProtocol_replays {k : ℕ} (size : ℕ) (later : History k → Step k)
    (hlater : Measurable later) (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (h : History k) (qh : QueryHistory k) (d t : ℕ) (ht : t ≤ size) :
    (fixedDrawProtocol h.1 size later hlater).runFrom profile policy seed (.running h qh d) t =
      .running (fixedDrawHistory h seed d t) qh (d + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < size := ht
    rw [Protocol.runFrom, ih hlt.le]
    have h : (fixedDrawHistory h seed d t).1 < h.1 + size := by
      rw [fixedDrawHistory_length]
      omega
    simp [Protocol.advance, fixedDrawProtocol, fixedDrawNext, h, fixedDrawHistory, Nat.add_assoc]

def observedDrawBlock {k : ℕ} (size entry : ℕ) (h : History k) : Fin size → Point :=
  fun i => drawAt h (entry + i.val)

theorem measurable_observedDrawBlock {k : ℕ} (size : ℕ) :
    Measurable (fun z : ℕ × History k => observedDrawBlock size z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  have ht : Measurable (fun z : ℕ × History k => z.1 + i.val) :=
    (measurable_of_countable fun s : ℕ => s + i.val).comp measurable_fst
  exact measurable_drawAt.comp (ht.prodMk measurable_snd)

theorem observedDrawBlock_eq {k : ℕ} (h : History k) (seed : Seed) (d size : ℕ) :
    observedDrawBlock size h.1 (fixedDrawHistory h seed d size) =
      fun i : Fin size => seed (d + i.val) := by
  funext i
  exact observedFixedDraw h seed d size i.val i.isLt


private theorem measurable_repairReplace {k b : ℕ} (o : RepairStage.Offer k b) (old : Agent k) :
    Measurable (fun z : RepairData k b × ℝ =>
      repairData (RepairStage.replace z.1.state o old z.2)) := by
  have hl : Measurable (fun z : RepairData k b × ℝ =>
      Function.update z.1.1 o.cell (insert o.agent ((z.1.1 o.cell).erase old))) :=
    (measurable_of_countable fun lists : RepairStage.Lists k b =>
      Function.update lists o.cell (insert o.agent ((lists o.cell).erase old))).comp measurable_fst.fst
  have hr : Measurable (fun z : RepairData k b × ℝ => z.1.2.1) := measurable_fst.snd.fst
  have hm : Measurable (fun z : RepairData k b × ℝ =>
      Function.update z.1.2.2 o.cell (Function.update (z.1.2.2 o.cell) o.agent z.2)) := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    by_cases he : j = o.cell
    · subst j
      by_cases hi : i = o.agent
      · subst i
        simpa only [Function.update_self] using
          (measurable_snd : Measurable (Prod.snd : RepairData k b × ℝ → ℝ))
      · simpa only [Function.update_self, Function.update_of_ne hi, Function.comp_def,
          RepairData.state] using
          ((measurable_repair_mass o.cell i).comp (measurable_fst :
            Measurable (Prod.fst : RepairData k b × ℝ → RepairData k b)))
    · simpa only [Function.update_of_ne he, Function.comp_def, RepairData.state] using
        ((measurable_repair_mass j i).comp (measurable_fst :
          Measurable (Prod.fst : RepairData k b × ℝ → RepairData k b)))
  exact hl.prodMk (hr.prodMk hm)

def repairFinishCode {k b : ℕ} (kind : Kind) (o : Fin b × Agent k) (s : RepairData k b)
    (reply : ℝ) : RepairData k b :=
  repairData (RepairStage.finish kind s.state ⟨o.1, o.2⟩ reply)

theorem measurable_repairFinishCode {k b : ℕ} (kind : Kind) :
    Measurable (fun z : (Fin b × Agent k) × (RepairData k b × ℝ) =>
      repairFinishCode kind z.1 z.2.1 z.2.2) := by
  apply measurable_from_prod_countable_right
  intro o
  let X := RepairData k b × ℝ
  let chooseFinish (z : X × (Unit ⊕ Agent k)) : RepairData k b :=
    z.2.elim (fun _ => z.1.1) fun old =>
      if o.2 ∈ RepairStage.unlisted z.1.1.state ∧
        RepairStage.score kind (z.1.1.state.mass o.1 old) < RepairStage.score kind z.1.2 then
        repairData (RepairStage.replace z.1.1.state ⟨o.1, o.2⟩ old z.1.2)
      else z.1.1
  have hup : Measurable chooseFinish := by
    apply measurable_from_prod_countable_left
    intro c
    cases c with
    | inl u => exact measurable_fst
    | inr old =>
      have hmem : MeasurableSet {s : Finset (Agent k) | o.2 ∈ s} := MeasurableSet.of_discrete
      have hc : MeasurableSet {z : X | o.2 ∈ RepairStage.unlisted z.1.state} :=
        hmem.preimage (measurable_repairUnlisted.comp measurable_fst)
      have hscore (f : X → ℝ) (hf : Measurable f) :
          Measurable (fun z => RepairStage.score kind (f z)) :=
        (measurable_repair_score kind).comp hf
      have hs : MeasurableSet {z : X | RepairStage.score kind (z.1.state.mass o.1 old) <
          RepairStage.score kind z.2} := measurableSet_lt
        (hscore _ ((measurable_repair_mass o.1 old).comp measurable_fst))
        (hscore _ measurable_snd)
      exact Measurable.ite (hc.inter hs) (measurable_repairReplace _ old) measurable_fst
  have hw : Measurable (fun z : X => codeOption (RepairStage.worst kind z.1.state o.1)) :=
    (measurable_repairWorst kind o.1).comp measurable_fst
  have hm := hup.comp (measurable_id.prodMk hw)
  convert hm using 1
  funext z
  rcases z with ⟨s, v⟩
  have hd : repairData s.state = s := by rcases s with ⟨_, _, _⟩; rfl
  cases h : RepairStage.worst kind s.state o.1 with
  | none =>
    simp [repairFinishCode, RepairStage.finish, RepairStage.victim, chooseFinish, h, codeOption,
      hd]
  | some old =>
    by_cases hc : o.2 ∈ RepairStage.unlisted s.state ∧
      RepairStage.score kind (s.state.mass o.1 old) < RepairStage.score kind v <;>
      simp [repairFinishCode, RepairStage.finish, RepairStage.victim, chooseFinish, h, codeOption,
        hc, hd]


/-- A skipped attempt cannot resume later from the unchanged observed state. -/
theorem repairNoOffer_persists {k b : ℕ} (kind : Kind) (s : RepairStage.State k b)
    (u v u' v' : Point) (h : RepairStage.chooseOffer kind s u v = none) :
    RepairStage.chooseOffer kind s u' v' = none := by
  by_cases hp : (RepairStage.unlisted s).Nonempty
  · have hzero := (RepairStage.chooseOffer_none_iff kind s u v hp).1 h
    exact (RepairStage.chooseOffer_none_iff kind s u' v' hp).2 hzero
  · cases hc : RepairStage.chooseCell (RepairStage.deficit kind s) u' <;>
      simp [RepairStage.chooseOffer, hc, hp]


/-- The measured list state, public grid, and the private pairs for at most
`budget` attempts. The first coordinate counts evaluated attempts. -/
abbrev RepairWork (k b budget : ℕ) :=
  ℕ × (Grid b × ((Fin budget → Point × Point) × RepairData k b))

def RepairWork.offer {k b budget : ℕ} (s : RepairWork k b budget) (kind : Kind) :
    Unit ⊕ (Fin b × Agent k) :=
  if hi : s.1 < budget then
    let rank := s.2.2.1 ⟨s.1, hi⟩
    repairOfferCode kind s.2.2.2 rank.1 rank.2
  else .inl ()

theorem measurable_repairWork_offer {k b budget : ℕ} (kind : Kind) :
    Measurable (fun s : RepairWork k b budget => s.offer kind) := by
  apply measurable_from_prod_countable_right
  intro t
  by_cases ht : t < budget
  · let X := Grid b × ((Fin budget → Point × Point) × RepairData k b)
    have hD : Measurable (fun z : X => z.2.2) := measurable_snd.snd
    have hR : Measurable (fun z : X => z.2.1 ⟨t, ht⟩) :=
      (measurable_pi_apply (⟨t, ht⟩ : Fin budget)).comp measurable_snd.fst
    simpa [RepairWork.offer, ht, Function.comp_def] using
      (measurable_repairOfferCode kind).comp (hD.prodMk hR)
  · simp [RepairWork.offer, ht]

def RepairWork.action {k b budget : ℕ} (s : RepairWork k b budget) (kind : Kind) :
    Unit ⊕ EvalQuery k :=
  (s.offer kind).map id (fun o => Grid.request s.2.1 o.2 o.1)

theorem measurable_repairWork_action {k b budget : ℕ} (kind : Kind) :
    Measurable (fun s : RepairWork k b budget => s.action kind) := by
  let lift (z : Grid b × (Unit ⊕ (Fin b × Agent k))) :=
    z.2.map id (fun o => Grid.request z.1 o.2 o.1)
  have hLift : Measurable lift := by
    apply measurable_from_prod_countable_left
    intro o
    cases o with
    | inl u => exact measurable_const
    | inr o =>
      have hr : Measurable (fun G : Grid b => G.request o.2 o.1) :=
        (measurable_grid_request o.1).comp (measurable_id.prodMk measurable_const)
      exact measurable_inr.comp hr
  have hG : Measurable (fun s : RepairWork k b budget => s.2.1) := measurable_snd.fst
  exact hLift.comp (hG.prodMk (measurable_repairWork_offer kind))

theorem RepairWork.action_legal {k b budget : ℕ} (s : RepairWork k b budget) (kind : Kind)
    (hG : Grid.Valid s.2.1) {q : EvalQuery k} (hq : s.action kind = .inr q) :
    q.2.1 ≤ q.2.2 := by
  cases h : s.offer kind with
  | inl u => simp [RepairWork.action, h] at hq
  | inr o =>
    have he : Grid.request s.2.1 o.2 o.1 = q := by simpa [RepairWork.action, h] using hq
    exact he ▸ Grid.request_legal hG o.2 o.1

def RepairWork.respond {k b budget : ℕ} (s : RepairWork k b budget) (kind : Kind)
    (value : ℝ) : RepairWork k b budget :=
  (s.offer kind).elim (fun _ => s)
    (fun o => (s.1 + 1, s.2.1, s.2.2.1, repairFinishCode kind o s.2.2.2 value))

theorem measurable_repairWork_respond {k b budget : ℕ} (kind : Kind) :
    Measurable (fun z : RepairWork k b budget × ℝ => z.1.respond kind z.2) := by
  let X := RepairWork k b budget × ℝ
  let send (z : X × (Unit ⊕ (Fin b × Agent k))) : RepairWork k b budget :=
    z.2.elim (fun _ => z.1.1)
      (fun o => (z.1.1.1 + 1, z.1.1.2.1, z.1.1.2.2.1,
        repairFinishCode kind o z.1.1.2.2.2 z.1.2))
  have hSend : Measurable send := by
    apply measurable_from_prod_countable_left
    intro o
    cases o with
    | inl u => exact measurable_fst
    | inr o =>
      have ht : Measurable (fun z : X => z.1.1 + 1) :=
        (measurable_of_countable fun t : ℕ => t + 1).comp measurable_fst.fst
      have hg : Measurable (fun z : X => z.1.2.1) := measurable_fst.snd.fst
      have hb : Measurable (fun z : X => z.1.2.2.1) := measurable_fst.snd.snd.fst
      have hm : Measurable (fun z : X => z.1.2.2.2) := measurable_fst.snd.snd.snd
      have hargs : Measurable (fun z : X => (o, (z.1.2.2.2, z.2))) :=
        measurable_const.prodMk (hm.prodMk measurable_snd)
      have hf := (measurable_repairFinishCode (k := k) (b := b) kind).comp hargs
      have hd : Measurable (fun z : X => repairFinishCode kind o z.1.2.2.2 z.2) := by
        simpa only [Function.comp_def] using hf
      exact ht.prodMk (hg.prodMk (hb.prodMk hd))
  have hoff := (measurable_repairWork_offer kind).comp
    (measurable_fst : Measurable (Prod.fst : X → RepairWork k b budget))
  exact hSend.comp (measurable_id.prodMk hoff)

def repairStep {k b budget : ℕ} (kind : Kind)
    (z : RepairWork k b budget × Event k) : RepairWork k b budget :=
  z.2.elim (fun a => z.1.respond kind a.2) (fun _ => z.1)

theorem measurable_repairStep {k b budget : ℕ} (kind : Kind) :
    Measurable (repairStep (k := k) (b := b) (budget := budget) kind) :=
  Replay.measurable_prod_sum
    ((measurable_repairWork_respond kind).comp (measurable_fst.prodMk measurable_snd.snd))
    measurable_fst

/-- Each evaluation consumes one pair from the fixed private block. Handoff
uses the updated state, and all later events leave a handed-off state fixed. -/
def repairNext {k b budget : ℕ} (kind : Kind) (entry : ℕ) (initial : RepairWork k b budget)
    (later : RepairData k b × History k → Step k) (h : History k) : Step k :=
  let s := Calls.scan (repairStep kind) entry initial h
  (s.action kind).elim (fun _ => later (s.2.2.2, h)) (fun q => .inl (.inl q))

theorem measurable_repairNext {k b budget : ℕ} (kind : Kind)
    (later : RepairData k b × History k → Step k) (hlater : Measurable later) :
    Measurable (fun z : (ℕ × RepairWork k b budget) × History k =>
      repairNext kind z.1.1 z.1.2 later z.2) := by
  let X := RepairWork k b budget × History k
  have hcase : Measurable (fun z : X × (Unit ⊕ EvalQuery k) =>
      z.2.elim (fun _ => later (z.1.1.2.2.2, z.1.2)) (fun q => .inl (.inl q))) :=
    Replay.measurable_prod_sum
      (hlater.comp (measurable_fst.fst.snd.snd.snd.prodMk measurable_fst.snd))
      (measurable_inl.comp (measurable_inl.comp measurable_snd))
  have hscan := Calls.measurable_scan (repairStep kind)
    (measurable_repairStep (k := k) (b := b) (budget := budget) kind)
  exact hcase.comp ((hscan.prodMk measurable_snd).prodMk
    ((measurable_repairWork_action kind).comp hscan))

def repairProtocol {k b budget : ℕ} (kind : Kind) (entry : ℕ)
    (initial : RepairWork k b budget) (later : RepairData k b × History k → Step k)
    (hlater : Measurable later) : Protocol k where
  next := repairNext kind entry initial later
  measurable_next := by
    have hargs : Measurable (fun h : History k => ((entry, initial), h)) :=
      measurable_const.prodMk measurable_id
    exact (measurable_repairNext kind later hlater).comp hargs


private theorem RepairWork.respond_index {k b budget : ℕ} (s : RepairWork k b budget)
    (kind : Kind) (v : ℝ) {q : EvalQuery k} (hq : s.action kind = .inr q) :
    (s.respond kind v).1 = s.1 + 1 := by
  cases ho : s.offer kind with
  | inl u => simp [RepairWork.action, ho] at hq
  | inr o => simp [RepairWork.respond, ho]

private theorem RepairWork.respond_grid {k b budget : ℕ} (s : RepairWork k b budget)
    (kind : Kind) (v : ℝ) : (s.respond kind v).2.1 = s.2.1 := by
  cases ho : s.offer kind <;> simp [RepairWork.respond, ho]

structure RepairTrace (k b budget : ℕ) where
  work : RepairWork k b budget
  history : History k
  transcript : QueryHistory k
  paid : ℕ

/-- Analysis trace of the actual bounded repair commands. Reaching a state
with no offer leaves all subsequent attempts idle. -/
def repairTrace {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (initial : RepairWork k b budget) (h : History k) (qh : QueryHistory k) :
    ℕ → RepairTrace k b budget
  | 0 => ⟨initial, h, qh, 0⟩
  | t + 1 =>
    let prev := repairTrace kind profile initial h qh t
    match prev.work.action kind with
    | .inl _ => prev
    | .inr request =>
      let reply := runEval profile request
      ⟨prev.work.respond kind reply, prev.history.push (.inl (request, reply)),
        prev.transcript.push (.inl (request, reply)), prev.paid + 1⟩

theorem repairTrace_counts {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (initial : RepairWork k b budget) (h : History k) (qh : QueryHistory k) (t : ℕ) :
    let tr := repairTrace kind profile initial h qh t
    tr.paid ≤ t ∧ tr.history.1 = h.1 + tr.paid ∧ tr.transcript.1 = qh.1 + tr.paid ∧
      tr.work.1 = initial.1 + tr.paid ∧ tr.work.2.1 = initial.2.1 := by
  induction t with
  | zero => simp [repairTrace]
  | succ t ih =>
    let prev := repairTrace kind profile initial h qh t
    have hp : prev.paid ≤ t ∧ prev.history.1 = h.1 + prev.paid ∧
        prev.transcript.1 = qh.1 + prev.paid ∧ prev.work.1 = initial.1 + prev.paid ∧
        prev.work.2.1 = initial.2.1 := ih
    cases ha : prev.work.action kind with
    | inl u =>
      simpa [repairTrace, prev, ha] using
        And.intro (hp.1.trans (Nat.le_succ t)) hp.2
    | inr q =>
      have hincr := prev.work.respond_index kind (runEval profile q) ha
      have hG := prev.work.respond_grid kind (runEval profile q)
      simp only [repairTrace]
      change (let out : RepairTrace k b budget := match prev.work.action kind with
        | .inl _ => prev
        | .inr req =>
          let r := runEval profile req
          ⟨prev.work.respond kind r, prev.history.push (.inl (req, r)),
            prev.transcript.push (.inl (req, r)), prev.paid + 1⟩
        out.paid ≤ t + 1 ∧ out.history.1 = h.1 + out.paid ∧
        out.transcript.1 = qh.1 + out.paid ∧ out.work.1 = initial.1 + out.paid ∧
        out.work.2.1 = initial.2.1)
      simp [ha, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, History.push,
        QueryHistory.push, Nat.add_assoc, hincr, hG]

private theorem repairTrace_paid_if_active {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (initial : RepairWork k b budget) (h : History k) (qh : QueryHistory k) (t : ℕ)
    {req : EvalQuery k} (hactive : (repairTrace kind profile initial h qh t).work.action kind =
      .inr req) : (repairTrace kind profile initial h qh t).paid = t := by
  induction t generalizing req with
  | zero => rfl
  | succ t ih =>
    let prev := repairTrace kind profile initial h qh t
    cases hq : prev.work.action kind with
    | inl u =>
      have he : repairTrace kind profile initial h qh (t + 1) = prev := by
        show (match prev.work.action kind with
          | .inl _ => prev
          | .inr q => _) = prev
        rw [hq]
      rw [he, hq] at hactive
      contradiction
    | inr q =>
      have hp : prev.paid = t := ih hq
      change (match prev.work.action kind with | .inl _ => prev | .inr q => _).paid = _
      rw [hq]
      exact congrArg Nat.succ hp

theorem repairTrace_handoff {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (initial : RepairWork k b budget) (h : History k) (qh : QueryHistory k) :
    (repairTrace kind profile initial h qh budget).work.action kind = .inl () := by
  let tr := repairTrace kind profile initial h qh budget
  cases he : tr.work.action kind with
  | inl u => cases u; rfl
  | inr req =>
    have hp : tr.paid = budget := repairTrace_paid_if_active kind profile initial h qh _ he
    have hc : tr.work.1 = initial.1 + tr.paid := (repairTrace_counts kind profile initial h qh _).2.2.2.1
    have hnot : ¬tr.work.1 < budget := by omega
    simp [RepairWork.action, RepairWork.offer, hnot] at he


/-- The physical replay reaches each analysis trace after precisely the
evaluations it counted. The complete cut transcript survives each advance. -/
theorem repairProtocol_replays {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ)
    (initial : RepairWork k b budget) (later : RepairData k b × History k → Step k)
    (hlater : Measurable later) (t : ℕ) :
    let p := repairProtocol kind h.1 initial later hlater
    let tr := repairTrace kind profile initial h qh t
    p.runFrom profile policy seed (.running h qh d) tr.paid =
        .running tr.history tr.transcript d ∧
      Calls.scan (repairStep kind) h.1 initial tr.history = tr.work := by
  dsimp only
  induction t with
  | zero =>
    exact ⟨rfl, Calls.scan_of_le _ _ _ _ le_rfl⟩
  | succ t ih =>
    let p := repairProtocol kind h.1 initial later hlater
    let prev := repairTrace kind profile initial h qh t
    have hprev : p.runFrom profile policy seed (.running h qh d) prev.paid =
        .running prev.history prev.transcript d ∧
      Calls.scan (repairStep kind) h.1 initial prev.history = prev.work := ih
    cases he : prev.work.action kind with
    | inl u =>
      have heq : repairTrace kind profile initial h qh (t + 1) = prev := by
        dsimp only [repairTrace]
        dsimp only [prev] at he
        rw [he]
      rw [heq]
      exact hprev
    | inr req =>
      let v := runEval profile req
      let next : RepairTrace k b budget :=
        ⟨prev.work.respond kind v, prev.history.push (.inl (req, v)),
          prev.transcript.push (.inl (req, v)), prev.paid + 1⟩
      have heq : repairTrace kind profile initial h qh (t + 1) = next := by
        dsimp only [repairTrace]
        dsimp only [prev] at he
        rw [he]
      rw [heq]
      have hp : p.next prev.history = .inl (.inl req) := by
        simp [p, repairProtocol, repairNext, hprev.2, he]
      constructor
      · change p.runFrom profile policy seed (.running h qh d) (prev.paid + 1) = _
        rw [Protocol.runFrom, hprev.1, Protocol.advance, hp]
        rfl
      · have hsize : h.1 ≤ prev.history.1 := by
          have hcount : prev.history.1 = h.1 + prev.paid :=
            (repairTrace_counts kind profile initial h qh t).2.1
          omega
        change Calls.scan (repairStep kind) h.1 initial
          (prev.history.push (.inl (req, v))) = _
        rw [Calls.scan_push _ _ _ _ _ hsize, hprev.2]
        rfl

theorem repairProtocol_handoff {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ)
    (initial : RepairWork k b budget) (later : RepairData k b × History k → Step k)
    (hlater : Measurable later) :
    let p := repairProtocol kind h.1 initial later hlater
    let tr := repairTrace kind profile initial h qh budget
    tr.paid ≤ budget ∧
      p.runFrom profile policy seed (.running h qh d) tr.paid =
        .running tr.history tr.transcript d ∧
      p.next tr.history = later (tr.work.2.2.2, tr.history) := by
  have hr := repairProtocol_replays kind profile policy seed h qh d initial later hlater budget
  have hcount := (repairTrace_counts kind profile initial h qh budget).1
  refine ⟨hcount, hr.1, ?_⟩
  simp [repairProtocol, repairNext, hr.2, repairTrace_handoff]

def repairPairs {budget : ℕ} (r : Fin (2 * budget) → Point) (j : Fin budget) : Point × Point :=
  (r ⟨2 * j.val, by have := j.isLt; omega⟩, r ⟨2 * j.val + 1, by have := j.isLt; omega⟩)

theorem measurable_repairPairs {budget : ℕ} :
    Measurable (repairPairs : (Fin (2 * budget) → Point) → Fin budget → Point × Point) := by
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (2 * budget))).prodMk
    (measurable_pi_apply (⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (2 * budget)))

theorem observedRepairPairs {k : ℕ} (h : History k) (seed : Seed) (d budget : ℕ) :
    repairPairs (observedDrawBlock (2 * budget) h.1 (fixedDrawHistory h seed d (2 * budget))) =
      GridStage.rankBlock seed d budget := by
  rw [observedDrawBlock_eq]
  funext j
  simp [repairPairs, GridStage.rankBlock, GridStage.rankPair, Nat.add_assoc]


theorem measurable_joint_cellIndex {m : ℕ} :
    Measurable (fun z : (Fin m → Point) × Point => GridCells.cellIndex z.1 z.2) := by
  let below := fun z : (Fin m → Point) × Point => Finset.univ.filter fun i => z.1 i ≤ z.2
  have hbelow : Measurable below := by
    apply measurable_finset_iff.2
    intro j
    apply measurableSet_setOfPred.1
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_le ((measurable_pi_apply j).comp measurable_fst) measurable_snd
  let cell (S : Finset (Fin m)) : Fin (m + 1) :=
    ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
  exact (measurable_of_countable cell).comp hbelow

private theorem measurable_suggestionFlip :
    Measurable (fun z : Point × Point => SuggestionStage.flip z.1 z.2) := by
  apply measurable_to_countable'
  intro b
  have hlt : MeasurableSet {z : Point × Point | z.2 < z.1} :=
    measurableSet_lt measurable_snd measurable_fst
  cases b
  · convert hlt.compl using 1
    ext z
    simp [SuggestionStage.flip]
  · convert hlt using 1
    ext z
    simp [SuggestionStage.flip]

def suggestionChoice {m : ℕ} (p c : Point) (r : SuggestionSweep.FourRanks) :
    SuggestionStage.Choices m :=
  (SuggestionStage.flip p r.1, SuggestionStage.flip c r.2.1, r.2.2,
    UniformChoice.bin (m + 1) (Nat.succ_pos m) r.2.2.1)

theorem suggestionChoice_eq {m : ℕ} (p : Point) (s : ℝ) (hs : 0 ≤ s)
    (r : SuggestionSweep.FourRanks) :
    suggestionChoice (m := m) p (CellSampling.cutProbability (m + 1) s hs) r =
      SuggestionStage.decode m p s hs (SuggestionSweep.inflate r) := rfl

theorem measurable_suggestionChoice {m : ℕ} :
    Measurable (fun z : (Point × Point) × SuggestionSweep.FourRanks =>
      suggestionChoice (m := m) z.1.1 z.1.2 z.2) :=
  (measurable_suggestionFlip.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((measurable_suggestionFlip.comp (measurable_fst.snd.prodMk measurable_snd.snd.fst)).prodMk
      (measurable_snd.snd.snd.prodMk
        ((UniformChoice.measurable_bin (m + 1) (Nat.succ_pos m)).comp
          measurable_snd.snd.snd.fst)))

private theorem measurable_suggestionCutRequest {k : ℕ} (hk : 0 < k) (kind : Kind) :
    Measurable (fun z : Agent k × GridStage.Ranks =>
      SuggestionStage.cutRequest hk kind z.1 z.2) := by
  cases kind
  · exact measurable_fst.prodMk (measurable_const.prodMk
      (measurable_subtype_coe.comp measurable_snd.snd))
  · exact (GridStage.measurable_request hk).comp measurable_snd

abbrev SuggestionInput (k m : ℕ) :=
  (Fin m → Point) × (Agent k × SuggestionStage.Choices m)

/-- An agent whose participation rank passed needs one evaluation and can
first request a cut. Only the cut reply in the actual history selects an
evaluated cell in the cut branch. -/
def suggestionNext {k m : ℕ} (hk : 0 < k) (kind : Kind) (inpt : SuggestionInput k m)
    (entry : ℕ) (later : History k → Step k) (h : History k) : Step k :=
  let (x, i, c) := inpt
  if c.1 then
    if c.2.1 then
      if h.1 = entry then .inl (.inr (SuggestionStage.cutRequest hk kind i c.2.2.1))
      else if h.1 = entry + 1 then
        .inl (.inl (SuggestionStage.evalRequest x i (GridCells.cellIndex x (cutAt h entry))))
      else later h
    else if h.1 = entry then .inl (.inl (SuggestionStage.evalRequest x i c.2.2.2))
    else later h
  else later h

theorem measurable_suggestionNext {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (later : History k → Step k) (hlater : Measurable later) :
    Measurable (fun z : ℕ × (SuggestionInput k m × History k) =>
      suggestionNext hk kind z.2.1 z.1 later z.2.2) := by
  apply measurable_from_prod_countable_right
  intro entry
  let X := SuggestionInput k m × History k
  have hx : Measurable (fun z : X => z.1.1) := measurable_fst.fst
  have hi : Measurable (fun z : X => z.1.2.1) := measurable_fst.snd.fst
  have hc : Measurable (fun z : X => z.1.2.2) := measurable_fst.snd.snd
  have hh : Measurable (fun z : X => z.2) := measurable_snd
  have hn : Measurable (fun z : X => z.2.1) := measurable_historyLength.comp hh
  have hcut := (measurable_suggestionCutRequest hk kind).comp
    (hi.prodMk hc.snd.snd.fst)
  have hpoint : Measurable (fun z : X => cutAt z.2 entry) :=
    measurable_cutAt.comp (measurable_const.prodMk hh)
  have hcell := measurable_joint_cellIndex.comp (hx.prodMk hpoint)
  have heval : Measurable (fun z : Grid (m + 1) × (Agent k × Fin (m + 1)) =>
      z.1.request z.2.1 z.2.2) := by
    apply measurable_from_prod_countable_left
    intro a
    exact (measurable_grid_request a.2).comp
      (measurable_id.prodMk (measurable_const (a := a.1)))
  have hgrid : Measurable (fun z : X => GridCells.grid z.1.1) :=
    GridCells.measurable_grid.comp hx
  have he₁ := heval.comp (hgrid.prodMk (hi.prodMk hcell))
  have he₂ := heval.comp (hgrid.prodMk (hi.prodMk hc.snd.snd.snd))
  have hl := hlater.comp hh
  change Measurable (fun z : X =>
    if z.1.2.2.1 then
      if z.1.2.2.2.1 then
        if z.2.1 = entry then .inl (.inr (SuggestionStage.cutRequest hk kind z.1.2.1
          z.1.2.2.2.2.1))
        else if z.2.1 = entry + 1 then .inl (.inl (SuggestionStage.evalRequest z.1.1 z.1.2.1
          (GridCells.cellIndex z.1.1 (cutAt z.2 entry))))
        else later z.2
      else if z.2.1 = entry then .inl (.inl (SuggestionStage.evalRequest z.1.1 z.1.2.1
        z.1.2.2.2.2.2))
      else later z.2
    else later z.2)
  exact (Measurable.ite (by simpa using measurableSet_eq_fun hc.fst measurable_const)
    (Measurable.ite (by simpa using measurableSet_eq_fun hc.snd.fst measurable_const)
      (Measurable.ite (measurableSet_eq_fun hn measurable_const)
        (measurable_inl.comp (measurable_inr.comp hcut))
        (Measurable.ite (measurableSet_eq_fun hn measurable_const)
          (measurable_inl.comp (measurable_inl.comp he₁)) hl))
      (Measurable.ite (measurableSet_eq_fun hn measurable_const)
        (measurable_inl.comp (measurable_inl.comp he₂)) hl)) hl)

def suggestionProtocol {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (inpt : SuggestionInput k m) (entry : ℕ) (later : History k → Step k)
    (hlater : Measurable later) : Protocol k where
  next := suggestionNext hk kind inpt entry later
  measurable_next :=
    (measurable_suggestionNext hk kind later hlater).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))


def suggestionCost {m : ℕ} (c : SuggestionStage.Choices m) : ℕ :=
  if c.1 then if c.2.1 then 2 else 1 else 0

/-- Every suggestion command has the physical transcript of `execute`.
The private ranks were already obtained by the caller. -/
theorem suggestionProtocol_replays {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (x : Fin m → Point) (i : Agent k) (c : SuggestionStage.Choices m)
    (profile : Profile k) (policy : CutPolicy k) (seed : Seed)
    (h : History k) (qh : QueryHistory k) (d : ℕ)
    (later : History k → Step k) (hlater : Measurable later) :
    let p := suggestionProtocol hk kind (x, i, c) h.1 later hlater
    let out := SuggestionStage.execute hk kind i x policy (runEval profile) h qh c
    p.runFrom profile policy seed (.running h qh d) (suggestionCost c) =
      .running out.history out.transcript d ∧ p.next out.history = later out.history := by
  dsimp only
  let p := suggestionProtocol hk kind (x, i, c) h.1 later hlater
  by_cases hp : c.1 = true
  · by_cases hc : c.2.1 = true
    · let q := SuggestionStage.cutRequest hk kind i c.2.2.1
      let y := policy.reply (qh, q)
      let e : Event k := .inr (.inl (q, y))
      let j := GridCells.cellIndex x y
      let request := SuggestionStage.evalRequest x i j
      let value := runEval profile request
      have hn₀ : p.next h = .inl (.inr q) := by
        simp [p, suggestionProtocol, suggestionNext, hp, hc, q]
      have hcut : cutAt (h.push e) h.1 = y := by
        simp [cutAt, observedEvent_push_new, e]
      have hn₁ : p.next (h.push e) = .inl (.inl request) := by
        simp [p, suggestionProtocol, suggestionNext, hp, hc, History.push, request, j]
        change SuggestionStage.evalRequest x i (GridCells.cellIndex x (cutAt (h.push e) h.1)) =
          SuggestionStage.evalRequest x i (GridCells.cellIndex x y)
        rw [hcut]
      have hr₁ : p.runFrom profile policy seed (.running h qh d) 1 =
          .running (h.push e) (qh.push (.inr (q, y))) d := by
        rw [Protocol.runFrom, Protocol.runFrom, Protocol.advance, hn₀]
      have hr₂ : p.runFrom profile policy seed (.running h qh d) 2 =
          .running ((h.push e).push (.inl (request, value)))
            ((qh.push (.inr (q, y))).push (.inl (request, value))) d := by
        rw [Protocol.runFrom, hr₁, Protocol.advance, hn₁]
        rfl
      have he : SuggestionStage.execute hk kind i x policy (runEval profile) h qh c =
          ⟨(h.push e).push (.inl (request, value)),
            (qh.push (.inr (q, y))).push (.inl (request, value)), some (j, value)⟩ := by
        simp [SuggestionStage.execute, hp, hc]
        rfl
      rw [he]
      refine ⟨by simpa [suggestionCost, hp, hc] using hr₂, ?_⟩
      change p.next ((h.push e).push (.inl (request, value))) = _
      have hn₂ : ((h.push e).push (.inl (request, value))).1 = h.1 + 2 := rfl
      simp [p, suggestionProtocol, suggestionNext, hp, hc, hn₂]
    · let j := c.2.2.2
      let request := SuggestionStage.evalRequest x i j
      let value := runEval profile request
      let e : Event k := .inl (request, value)
      have hn₀ : p.next h = .inl (.inl request) := by
        simp [p, suggestionProtocol, suggestionNext, hp, hc, request, j]
      have hr : p.runFrom profile policy seed (.running h qh d) 1 =
          .running (h.push e) (qh.push (.inl (request, value))) d := by
        rw [Protocol.runFrom, Protocol.runFrom, Protocol.advance, hn₀]
        rfl
      have he : SuggestionStage.execute hk kind i x policy (runEval profile) h qh c =
          ⟨h.push e, qh.push (.inl (request, value)), some (j, value)⟩ := by
        simp [SuggestionStage.execute, hp, hc]
        rfl
      rw [he]
      refine ⟨by simpa [suggestionCost, hp, hc] using hr, ?_⟩
      have hn₁ : (h.push e).1 = h.1 + 1 := rfl
      change p.next (h.push e) = _
      simp [p, suggestionProtocol, suggestionNext, hp, hc, hn₁]
  · simp [suggestionCost, SuggestionStage.execute, hp, suggestionProtocol, suggestionNext,
      Protocol.runFrom]


/-- Every listed entry refers to an actual evaluation after the trial entry. -/
def RepairData.Recorded {k b : ℕ} (s : RepairData k b) (G : Grid b)
    (entry : ℕ) (h : History k) : Prop :=
  ∀ j i, i ∈ s.1 j → ∃ t, entry ≤ t ∧ t < h.1 ∧
    observedEvent h t = .inl (G.request i j, s.2.2 j i)

private theorem RepairData.recorded_push {k b : ℕ} {s : RepairData k b} {G : Grid b}
    {entry : ℕ} {h : History k} (hr : s.Recorded G entry h) (e : Event k) :
    s.Recorded G entry (h.push e) := by
  intro j i hi
  obtain ⟨t, he, ht, hq⟩ := hr j i hi
  exact ⟨t, he, Nat.lt_succ_of_lt ht, (observedEvent_push_old h e t ht).trans hq⟩

theorem repairFinishCode_recorded {k b : ℕ} (kind : Kind) {s : RepairData k b}
    {G : Grid b} {entry : ℕ} {h : History k} (hh : entry ≤ h.1) (hr : s.Recorded G entry h)
    (j : Fin b) (i : Agent k) (v : ℝ) :
    (repairFinishCode kind (j, i) s v).Recorded G entry
      (h.push (.inl (G.request i j, v))) := by
  let o : RepairStage.Offer k b := ⟨j, i⟩
  let e : Event k := .inl (G.request i j, v)
  have hp := RepairData.recorded_push hr e
  have hdata : repairData s.state = s := by rcases s with ⟨_, _, _⟩; rfl
  have hout : repairFinishCode kind (j, i) s v = repairData (RepairStage.finish kind s.state o v) :=
    rfl
  rw [hout]
  cases he : RepairStage.victim kind s.state o v with
  | none => simpa [RepairStage.finish, he, hdata] using hp
  | some old =>
    simp only [RepairStage.finish, he, Option.elim_some]
    intro cell a ha
    by_cases hj : cell = j
    · subst cell
      by_cases hi : a = i
      · subst a
        have hval : (repairData (RepairStage.replace s.state o old v)).2.2 j i = v := by
          simp [repairData, RepairStage.replace, o]
        exact ⟨h.1, hh, Nat.lt_succ_self _, by
          rw [hval, observedEvent_push_new]⟩
      · have hmember : a ∈ insert i ((s.1 j).erase old) := by
          simpa [repairData, RepairStage.replace, RepairData.state, o] using ha
        have hkeep : a ∈ s.1 j := (Finset.mem_erase.mp
          ((Finset.mem_insert.mp hmember).resolve_left hi)).2
        have hval : (repairData (RepairStage.replace s.state o old v)).2.2 j a = s.2.2 j a := by
          simp [repairData, RepairStage.replace, RepairData.state, o, hi]
        rw [hval]
        exact hp j a hkeep
    · have hmember : a ∈ s.1 cell := by
        simpa [repairData, RepairStage.replace, RepairData.state, o, hj] using ha
      have hval : (repairData (RepairStage.replace s.state o old v)).2.2 cell a = s.2.2 cell a := by
        simp [repairData, RepairStage.replace, RepairData.state, o, hj]
      rw [hval]
      exact hp cell a hmember

theorem repairTrace_preserves {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (M : Thresholds.MassTable k b) (r : Agent k)
    (initial : RepairWork k b budget) (h : History k) (qh : QueryHistory k) (entry : ℕ)
    (hh : entry ≤ h.1)
    (hM : ∀ j i, runEval profile (initial.2.1.request i j) = M.mass i j)
    (hv : initial.2.2.2.state.Valid) (ha : RepairStage.Agrees initial.2.2.2.state M r)
    (hr : initial.2.2.2.Recorded initial.2.1 entry h) (t : ℕ) :
    let tr := repairTrace kind profile initial h qh t
    let s := tr.work.2.2.2
    s.state.Valid ∧ RepairStage.Agrees s.state M r ∧ s.Recorded initial.2.1 entry tr.history ∧
      ∀ j, (s.1 j).card = (initial.2.2.2.1 j).card := by
  dsimp only
  induction t with
  | zero => exact ⟨hv, ha, hr, fun _ => rfl⟩
  | succ t ih =>
    let prev := repairTrace kind profile initial h qh t
    let s := prev.work.2.2.2
    have hprev : s.state.Valid ∧ RepairStage.Agrees s.state M r ∧
      s.Recorded initial.2.1 entry prev.history ∧ ∀ j, (s.1 j).card = (initial.2.2.2.1 j).card := ih
    have hcount := repairTrace_counts kind profile initial h qh t
    have hG : prev.work.2.1 = initial.2.1 := hcount.2.2.2.2
    have he : entry ≤ prev.history.1 := by
      have hsize : prev.history.1 = h.1 + prev.paid := hcount.2.1
      omega
    cases ho : prev.work.offer kind with
    | inl u =>
      have hskip : repairTrace kind profile initial h qh (t + 1) = prev := by
        show (match prev.work.action kind with
          | .inl _ => prev
          | .inr _ => _) = prev
        simp [RepairWork.action, ho]
      simpa only [hskip] using hprev
    | inr choice =>
      let q := initial.2.1.request choice.2 choice.1
      let v := runEval profile q
      let o : RepairStage.Offer k b := ⟨choice.1, choice.2⟩
      let data := repairFinishCode kind choice s v
      have hout : (repairTrace kind profile initial h qh (t + 1)).work.2.2.2 = data ∧
          (repairTrace kind profile initial h qh (t + 1)).history = prev.history.push (.inl (q, v)) := by
        have hstep : prev.work.action kind = .inr q := by
          simp [RepairWork.action, ho, q, hG]
        show (let out : RepairTrace k b budget := match prev.work.action kind with
          | .inl _ => prev
          | .inr req =>
            let reply := runEval profile req
            ⟨prev.work.respond kind reply, prev.history.push (.inl (req, reply)),
              prev.transcript.push (.inl (req, reply)), prev.paid + 1⟩
          out.work.2.2.2 = data ∧ out.history = prev.history.push (.inl (q, v)))
        simp [hstep, RepairWork.respond, ho, data, s, v]
      have hstate : data.state = RepairStage.finish kind s.state o v := by
        change (repairData (RepairStage.finish kind s.state o v)).state = _
        rcases RepairStage.finish kind s.state o v with ⟨_, _, _⟩
        rfl
      have hv' := RepairStage.finish_progress kind s.state (fun _ => 0) o v hprev.1
      have ha' := RepairStage.finish_agrees kind hprev.2.1 o v (hM choice.1 choice.2)
      have hr' := repairFinishCode_recorded kind he hprev.2.2.1 choice.1 choice.2 v
      rw [hout.1, hout.2]
      refine ⟨hstate.symm ▸ hv'.1, hstate.symm ▸ ha', hr', fun j => ?_⟩
      exact (show (data.state.lists j).card = (s.state.lists j).card from
        hstate.symm ▸ hv'.2.1 j).trans (hprev.2.2.2 j)

/-- The initial goods table contains only the evaluations from the
reference row and the contiguous list block. -/
def goodsDataWith {k b : ℕ} (sizes : Fin b → ℕ) (row : Fin b → ℝ)
    (start : ℕ) (h : History k) : RepairData k b :=
  if fit : (∑ j, sizes j) ≤ k then
    (goodsList sizes fit, row,
      fun j i => if i ∈ goodsList sizes fit j then evalAt h (start + i.val) else 0)
  else (fun _ => ∅, row, fun _ _ => 0)

theorem measurable_goodsDataWith {k b : ℕ} :
    Measurable (fun z : (Fin b → ℕ) × ((Fin b → ℝ) × (ℕ × History k)) =>
      goodsDataWith z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply measurable_from_prod_countable_right
  intro sizes
  let X := (Fin b → ℝ) × (ℕ × History k)
  by_cases fit : (∑ j, sizes j) ≤ k
  · have hm : Measurable (fun (z : X) j i =>
        if i ∈ goodsList sizes fit j then evalAt z.2.2 (z.2.1 + i.val) else 0) := by
      apply Measurable.of_eval
      intro j
      apply Measurable.of_eval
      intro i
      by_cases hi : i ∈ goodsList sizes fit j
      · simp only [ite_eq_left hi]
        exact measurable_evalAt.comp
          (((measurable_of_countable fun a : ℕ => a + i.val).comp measurable_snd.fst).prodMk
            measurable_snd.snd)
      · simp only [ite_eq_right hi]
        exact measurable_const
    have hL : Measurable (fun _ : X => goodsList sizes fit) := measurable_const
    simpa only [goodsDataWith, dite_eq_left fit] using hL.prodMk (measurable_fst.prodMk hm)
  · have hL : Measurable (fun (_ : X) (_ : Fin b) => (∅ : Finset (Agent k))) :=
      measurable_const
    have hm : Measurable (fun (_ : X) (_ : Fin b) (_ : Agent k) => (0 : ℝ)) :=
      measurable_const
    simpa only [goodsDataWith, dite_eq_right fit] using hL.prodMk (measurable_fst.prodMk hm)

def observedGoodsData {k : ℕ} (γ a : ℝ) (m entry : ℕ) (h : History k) :
    RepairData k (m + 1) :=
  let z := observedReferenceMass m entry h
  goodsDataWith (goodsListSize γ a z) z (entry + 3 * m + 1 + (m + 1)) h

set_option maxHeartbeats 1600000 in
-- Typeclass inference assembles the measurable product of the finite observed table.
theorem measurable_observedGoodsData {k : ℕ} (γ : ℝ) (m : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k => observedGoodsData γ z.1.1 m z.1.2 z.2) := by
  let X := (ℝ × ℕ) × History k
  have hz : Measurable (fun z : X => observedReferenceMass m z.1.2 z.2) :=
    (measurable_observedReferenceMass m).comp (measurable_fst.snd.prodMk measurable_snd)
  have hsize : Measurable (fun z : X => goodsListSize γ z.1.1
      (observedReferenceMass m z.1.2 z.2)) :=
    (measurable_goodsListSize γ).comp (measurable_fst.fst.prodMk hz)
  have hentry : Measurable (fun z : X => z.1.2 + 3 * m + 1 + (m + 1)) :=
    (measurable_of_countable (fun t : ℕ => t + 3 * m + 1 + (m + 1))).comp measurable_fst.snd
  have hargs : Measurable (fun z : X =>
      (goodsListSize γ z.1.1 (observedReferenceMass m z.1.2 z.2),
        observedReferenceMass m z.1.2 z.2, z.1.2 + 3 * m + 1 + (m + 1), z.2)) :=
    hsize.prodMk (hz.prodMk (hentry.prodMk measurable_snd))
  exact (measurable_goodsDataWith (k := k) (b := m + 1)).comp hargs

/-- The specified globally ordered list request reads precisely the cell row
of the listed agent at her index in the block. -/
theorem goodsDataWith_from_block {k b : ℕ} (profile : Profile k) (G : Grid b)
    (M : Thresholds.MassTable k b) (ref : Agent k) (sizes : Fin b → ℕ)
    (fit : (∑ j, sizes j) ≤ k) (start : History k × QueryHistory k)
    (requests : Fin (∑ j, sizes j) → EvalQuery k)
    (certified : ∀ i, ∃ j : Fin b, ∃ ag : Agent k, ag.val = i.val ∧
      ag ∈ goodsList sizes fit j ∧ requests i = G.request ag j)
    (hM : ∀ j i, runEval profile (G.request i j) = M.mass i j) :
    let out := (evalBlock profile requests start (∑ j, sizes j)).1
    let S := goodsDataWith sizes (M.mass ref) start.1.1 out
    S.state = RepairStage.project M (goodsList sizes fit) ref ∧
      S.Recorded G start.1.1 out := by
  dsimp only
  let total := ∑ j, sizes j
  let out := (evalBlock profile requests start total).1
  have hlen : out.1 = start.1.1 + total :=
    (evalBlock_counts profile requests start total le_rfl).1
  have recorded (j : Fin b) (i : Agent k) (hi : i ∈ goodsList sizes fit j) :
      i.val < total ∧ observedEvent out (start.1.1 + i.val) =
        .inl (G.request i j, M.mass i j) := by
    have hr := (mem_goodsList_iff sizes fit j i).1 hi
    have hend : goodsListOffset sizes (j.val + 1) ≤ goodsListOffset sizes b :=
      goodsListOffset_mono sizes (Nat.succ_le_of_lt j.isLt)
    rw [goodsListOffset_end] at hend
    have hi' : i.val < total := by omega
    let n : Fin total := ⟨i.val, hi'⟩
    obtain ⟨j', ag, hidx, hm', hq⟩ := certified n
    have ha : ag = i := Fin.ext hidx
    subst ag
    have hj : j' = j := by
      by_contra hne
      exact (Finset.disjoint_left.mp (goodsList_pairwise sizes fit hne) hm' hi).elim
    subst j'
    refine ⟨hi', ?_⟩
    have he := observedEvent_evalBlock profile requests start total le_rfl n hi'
    rwa [hq, hM] at he
  have mass (j : Fin b) (i : Agent k) (hi : i ∈ goodsList sizes fit j) :
      evalAt out (start.1.1 + i.val) = M.mass i j := by
    simp [evalAt, (recorded j i hi).2]
  constructor
  · simp only [goodsDataWith, dite_eq_left fit, RepairData.state, RepairStage.project]
    congr 1
    funext j i
    by_cases hi : i ∈ goodsList sizes fit j
    · simpa [hi] using mass j i hi
    · simp [hi]
  · intro j i hi
    have hmem : i ∈ goodsList sizes fit j := by simpa [goodsDataWith, fit] using hi
    have he := recorded j i hmem
    refine ⟨start.1.1 + i.val, by omega, ?_, ?_⟩
    · change start.1.1 + i.val < out.1
      rw [hlen]
      omega
    simp only [goodsDataWith, dite_eq_left fit, ite_eq_left hmem]
    rw [mass j i hmem]
    exact he.2


private theorem measurable_suggestionCost {m : ℕ} :
    Measurable (suggestionCost : SuggestionStage.Choices m → ℕ) := by
  let cost : Bool × Bool → ℕ := fun b => if b.1 then if b.2 then 2 else 1 else 0
  exact (measurable_of_countable cost).comp (measurable_fst.prodMk measurable_snd.fst)

abbrev SuggestionSeriesInput (k m : ℕ) :=
  (Fin m → Point) × (Agent k → SuggestionStage.Choices m)

/-- The command for the current member of the roster is determined by the
length of the recorded suffix and the participation and smoothing choices. -/
def suggestionSeriesNext {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (later : History k → Step k) :
    List (Agent k) → SuggestionSeriesInput k m → ℕ → History k → Step k
  | [], _, _, h => later h
  | i :: is, inp, entry, h =>
    let c := inp.2 i
    if h.1 < entry + suggestionCost c then
      suggestionNext hk kind (inp.1, i, c) entry later h
    else suggestionSeriesNext hk kind later is inp (entry + suggestionCost c) h

local instance {k : ℕ} : MeasurableSpace (List (Agent k)) := ⊤
local instance {k : ℕ} : DiscreteMeasurableSpace (List (Agent k)) :=
  inferInstanceAs (@DiscreteMeasurableSpace (List (Agent k)) ⊤)

theorem measurable_suggestionSeriesNext {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (later : History k → Step k) (hlater : Measurable later) :
    Measurable (fun z : List (Agent k) × (SuggestionSeriesInput k m × (ℕ × History k)) =>
      suggestionSeriesNext hk kind later z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply measurable_from_prod_countable_right
  intro is
  let X := SuggestionSeriesInput k m × (ℕ × History k)
  induction is with
  | nil => exact hlater.comp measurable_snd.snd
  | cons i is ih =>
    have hx : Measurable (fun z : X => z.1.1) := measurable_fst.fst
    have hc : Measurable (fun z : X => z.1.2 i) :=
      (measurable_pi_apply i).comp measurable_fst.snd
    have he : Measurable (fun z : X => z.2.1) := measurable_snd.fst
    have hh : Measurable (fun z : X => z.2.2) := measurable_snd.snd
    have hn := measurable_historyLength.comp hh
    have hb : Measurable (fun z : X => z.2.1 + suggestionCost (z.1.2 i)) :=
      (measurable_of_countable (fun a : ℕ × ℕ => a.1 + a.2)).comp
        (he.prodMk (measurable_suggestionCost.comp hc))
    have hslice := (measurable_suggestionNext hk kind later hlater).comp
      (he.prodMk ((hx.prodMk ((measurable_const (a := i)).prodMk hc)).prodMk hh))
    have hsweep := ih.comp (measurable_fst.prodMk (hb.prodMk hh))
    exact Measurable.ite (measurableSet_lt hn hb) hslice hsweep

def suggestionSeriesProtocol {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (later : History k → Step k) (hlater : Measurable later)
    (roster : List (Agent k)) (inp : SuggestionSeriesInput k m) (entry : ℕ) : Protocol k where
  next := suggestionSeriesNext hk kind later roster inp entry
  measurable_next :=
    (measurable_suggestionSeriesNext hk kind later hlater).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

def suggestionSeriesCost {k m : ℕ} (choice : Agent k → SuggestionStage.Choices m) :
    List (Agent k) → ℕ
  | [] => 0
  | i :: is => suggestionCost (choice i) + suggestionSeriesCost choice is

theorem suggestionSeriesCost_le {k m : ℕ} (choice : Agent k → SuggestionStage.Choices m)
    (is : List (Agent k)) : suggestionSeriesCost choice is ≤ 2 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hcost : suggestionCost (choice i) ≤ 2 := by
      unfold suggestionCost
      split_ifs <;> omega
    change suggestionCost (choice i) + suggestionSeriesCost choice is ≤ 2 * (is.length + 1)
    omega

/-- The comparison trace keeps the exact public query prefix and consumes
the preselected choices without any further tape reads. -/
def suggestionSeriesTrace {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (profile : Profile k) (policy : CutPolicy k) (inp : SuggestionSeriesInput k m) :
    List (Agent k) → History k × QueryHistory k → History k × QueryHistory k
  | [], hq => hq
  | i :: is, hq =>
    let one := SuggestionStage.execute hk kind i inp.1 policy (runEval profile)
      hq.1 hq.2 (inp.2 i)
    suggestionSeriesTrace hk kind profile policy inp is (one.history, one.transcript)

private theorem suggestionExecute_length {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (x : Fin m → Point) (i : Agent k) (c : SuggestionStage.Choices m)
    (profile : Profile k) (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) :
    (SuggestionStage.execute hk kind i x policy (runEval profile) h qh c).history.1 =
      h.1 + suggestionCost c := by
  by_cases hp : c.1 = true
  · by_cases hc : c.2.1 = true
    · simp only [suggestionCost, hp, hc, ite_true, SuggestionStage.execute]
      rfl
    · simp only [suggestionCost, hp, hc, ite_true, SuggestionStage.execute]
      rfl
  · simp [suggestionCost, SuggestionStage.execute, hp]

private theorem suggestionRun_intermediate {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (x : Fin m → Point) (i : Agent k) (c : SuggestionStage.Choices m)
    (profile : Profile k) (policy : CutPolicy k) (seed : Seed)
    (h : History k) (qh : QueryHistory k) (d : ℕ)
    (later : History k → Step k) (hlater : Measurable later)
    (t : ℕ) (ht : t < suggestionCost c) :
    ∃ hf qf,
      (suggestionProtocol hk kind (x, i, c) h.1 later hlater).runFrom
        profile policy seed (.running h qh d) t = .running hf qf d ∧ hf.1 = h.1 + t := by
  by_cases he : t = 0
  · subst t
    exact ⟨h, qh, rfl, rfl⟩
  have hp : c.1 = true := by
    by_contra hnone
    simp [suggestionCost, hnone] at ht
  have hc : c.2.1 = true := by
    by_contra hnone
    simp [suggestionCost, hp, hnone] at ht
    omega
  have htone : t = 1 := by
    simp [suggestionCost, hp, hc] at ht
    omega
  subst t
  let q := SuggestionStage.cutRequest hk kind i c.2.2.1
  let y := policy.reply (qh, q)
  refine ⟨h.push (.inr (.inl (q, y))), qh.push (.inr (q, y)), ?_, rfl⟩
  simp [suggestionProtocol, suggestionNext, hp, hc, Protocol.runFrom, Protocol.advance, q, y]

theorem runFrom_eq_of_next_eq {k : ℕ} (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (p q : Protocol k) (s : RunState k) (t : ℕ)
    (hstep : ∀ l < t, ∀ hf qf d, q.runFrom profile policy seed s l = .running hf qf d →
      p.next hf = q.next hf) :
    p.runFrom profile policy seed s t = q.runFrom profile policy seed s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Protocol.runFrom, Protocol.runFrom, ih
      (fun l hl => hstep l (by omega))]
    cases he : q.runFrom profile policy seed s t with
    | returned _ _ _ => rfl
    | running hf qf d =>
      simp only [Protocol.advance, hstep t (by omega) hf qf d he]

theorem trialRunFrom_add {k : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (s : RunState k) (a b : ℕ) :
    p.runFrom profile policy seed s (a + b) =
      p.runFrom profile policy seed (p.runFrom profile policy seed s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (p.advance profile policy seed) ih

theorem suggestionSeriesProtocol_replays {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (inp : SuggestionSeriesInput k m) (is : List (Agent k))
    (profile : Profile k) (policy : CutPolicy k) (seed : Seed)
    (h : History k) (qh : QueryHistory k) (d : ℕ)
    (later : History k → Step k) (hlater : Measurable later) :
    let p := suggestionSeriesProtocol hk kind later hlater is inp h.1
    let out := suggestionSeriesTrace hk kind profile policy inp is (h, qh)
    p.runFrom profile policy seed (.running h qh d) (suggestionSeriesCost inp.2 is) =
      .running out.1 out.2 d ∧ out.1.1 = h.1 + suggestionSeriesCost inp.2 is ∧
      out.2.1 = qh.1 + suggestionSeriesCost inp.2 is ∧
      p.next out.1 = later out.1 := by
  dsimp only
  induction is generalizing h qh with
  | nil =>
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i is ih =>
    let c := inp.2 i
    let one := SuggestionStage.execute hk kind i inp.1 policy (runEval profile) h qh c
    let p := suggestionSeriesProtocol hk kind later hlater (i :: is) inp h.1
    let pi := suggestionProtocol hk kind (inp.1, i, c) h.1 later hlater
    let tail := suggestionSeriesProtocol hk kind later hlater is inp one.history.1
    let s : RunState k := .running h qh d
    let s' : RunState k := .running one.history one.transcript d
    let a := suggestionCost c
    let b := suggestionSeriesCost inp.2 is
    let out := suggestionSeriesTrace hk kind profile policy inp is (one.history, one.transcript)
    have hlen : one.history.1 = h.1 + a :=
      suggestionExecute_length hk kind inp.1 i c profile policy h qh
    have hqlen : one.transcript.1 = qh.1 + a :=
      SuggestionStage.execute_queryCount hk kind i inp.1 policy (runEval profile) h qh c
    have hone : p.runFrom profile policy seed s a = s' := by
      rw [runFrom_eq_of_next_eq profile policy seed p pi s a]
      · exact (suggestionProtocol_replays hk kind inp.1 i c profile policy seed h qh d later hlater).1
      · intro t ht hf qf d' he
        obtain ⟨ha, qa, hr, hsize⟩ :=
          suggestionRun_intermediate hk kind inp.1 i c profile policy seed h qh d later hlater t ht
        rw [he] at hr
        cases hr
        have hbefore : hf.1 < h.1 + a := by omega
        simp [p, pi, suggestionSeriesProtocol, suggestionSeriesNext, suggestionProtocol, hbefore, a, c]
    have htail (hf : History k) (hafter : one.history.1 ≤ hf.1) : p.next hf = tail.next hf := by
      have hnot : ¬hf.1 < h.1 + a := by omega
      change (if hf.1 < h.1 + a then _ else
        suggestionSeriesNext hk kind later is inp (h.1 + a) hf) =
        suggestionSeriesNext hk kind later is inp one.history.1 hf
      rw [ite_eq_right hnot, hlen]
    have hlength_tail {u : ℕ} {hf : History k} {qf : QueryHistory k} {dt : ℕ}
        (he : tail.runFrom profile policy seed s' u = .running hf qf dt) :
        one.history.1 ≤ hf.1 := by
      induction u generalizing hf qf dt with
      | zero =>
        change RunState.running one.history one.transcript d = _ at he
        cases he
        exact le_rfl
      | succ u ihlen =>
        rw [Protocol.runFrom] at he
        generalize hg : tail.runFrom profile policy seed s' u = st at he
        cases st with
        | returned hx Dx qx => cases he
        | running hx qx dx =>
          have hprev := ihlen hg
          cases hn : tail.next hx with
          | inl rq =>
            cases rq <;>
              simp only [Protocol.advance, hn, RunState.running.injEq] at he <;>
              rcases he with ⟨rfl, _, _⟩ <;> exact hprev.trans (Nat.le_succ _)
          | inr cmd =>
            cases cmd
            · rename_i u
              cases u
              simp only [Protocol.advance, hn, RunState.running.injEq] at he
              rcases he with ⟨rfl, _, _⟩
              exact hprev.trans (Nat.le_succ _)
            · simp [Protocol.advance, hn] at he
    have ht := ih one.history one.transcript
    have ht' : tail.runFrom profile policy seed s' b = .running out.1 out.2 d ∧
      out.1.1 = one.history.1 + b ∧ out.2.1 = one.transcript.1 + b ∧
      tail.next out.1 = later out.1 := ht
    change p.runFrom profile policy seed s (a + b) = .running out.1 out.2 d ∧
      out.1.1 = h.1 + (a + b) ∧ out.2.1 = qh.1 + (a + b) ∧ p.next out.1 = later out.1
    refine ⟨?_, by omega, by omega, ?_⟩
    · rw [trialRunFrom_add, hone, runFrom_eq_of_next_eq profile policy seed p tail s' b]
      · exact ht'.1
      · intro u _ hf qf dt he
        exact htail hf (hlength_tail he)
    · exact (htail out.1 (by omega)).trans ht'.2.2.2


theorem measurable_probeDecision {h k : ℕ} (pick : Fin (4 * h) ↪ Agent k) (hp : 0 < h) :
    Measurable (fun z : (ℝ × ℝ) × (Fin (4 * h) → ℝ) =>
      decide (ProbeSelection.selectedCost z.2 (FiniteSorting.sortSlots z.2 pick) hp ≤
        ProbeSelection.threshold z.1.1 z.1.2 h)) := by
  let slot : Fin (4 * h) := ⟨h - 1, by omega⟩
  have hsel : Measurable (fun z : (ℝ × ℝ) × (Fin (4 * h) → ℝ) =>
      ProbeSelection.selectedCost z.2 (FiniteSorting.sortSlots z.2 pick) hp) := by
    have heval : Measurable (fun z : (Fin (4 * h) → ℝ) × Fin (4 * h) => z.1 z.2) := by
      apply measurable_from_prod_countable_left
      exact measurable_pi_apply
    exact heval.comp (measurable_snd.prodMk ((measurable_probeSortSlot pick slot).comp measurable_snd))
  have hmax : Measurable (fun z : (ℝ × ℝ) × (Fin (4 * h) → ℝ) =>
      ProbeSelection.threshold z.1.1 z.1.2 h) := by
    unfold ProbeSelection.threshold
    exact (measurable_fst.fst.mul measurable_const).div
      (measurable_const.mul measurable_fst.snd)
  have hpass := measurableSet_le hsel hmax
  apply measurable_to_countable'
  intro b
  cases b
  · convert hpass.compl using 1
    ext z
    simp
  · convert hpass using 1
    ext z
    simp

/-- Issue the announced finite batch in order, then continue from the actual
history including the whole block. -/
def evalBlockNext {k n : ℕ} (requests : Fin n → EvalQuery k) (entry : ℕ)
    (later : History k → Step k) (h : History k) : Step k :=
  if i : h.1 - entry < n then .inl (.inl (requests ⟨h.1 - entry, i⟩)) else later h

theorem measurable_evalBlockNext {k n : ℕ} (later : History k → Step k)
    (hlater : Measurable later) :
    Measurable (fun z : ℕ × ((Fin n → EvalQuery k) × History k) =>
      evalBlockNext z.2.1 z.1 later z.2.2) := by
  let X := (Fin n → EvalQuery k) × History k
  let choose (z : ℕ × X) : Step k :=
    if i : z.1 < n then .inl (.inl (z.2.1 ⟨z.1, i⟩)) else later z.2.2
  have hchoose : Measurable choose := by
    apply measurable_from_prod_countable_right
    intro i
    by_cases hi : i < n
    · simpa only [choose, dite_eq_left hi, Function.comp_def] using measurable_inl.comp
        (measurable_inl.comp ((measurable_pi_apply (⟨i, hi⟩ : Fin n)).comp
          (measurable_fst : Measurable (Prod.fst : X → (Fin n → EvalQuery k)))))
    · simpa only [choose, dite_eq_right hi, Function.comp_def] using
        hlater.comp (measurable_snd : Measurable (Prod.snd : X → History k))
  have hi : Measurable (fun z : ℕ × X => z.2.2.1 - z.1) :=
    (measurable_of_countable (fun t : ℕ × ℕ => t.1 - t.2)).comp
      ((measurable_historyLength.comp measurable_snd.snd).prodMk measurable_fst)
  exact hchoose.comp (hi.prodMk measurable_snd)

def evalBlockProtocol {k n : ℕ} (requests : Fin n → EvalQuery k) (entry : ℕ)
    (later : History k → Step k) (hlater : Measurable later) : Protocol k where
  next := evalBlockNext requests entry later
  measurable_next := (measurable_evalBlockNext later hlater).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem evalBlockProtocol_replays {k n : ℕ} (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (requests : Fin n → EvalQuery k) (d : ℕ) (start : History k × QueryHistory k)
    (later : History k → Step k) (hlater : Measurable later) :
    let p := evalBlockProtocol requests start.1.1 later hlater
    (∀ t ≤ n, p.runFrom profile policy seed (.running start.1 start.2 d) t =
      .running (evalBlock profile requests start t).1 (evalBlock profile requests start t).2 d) ∧
      p.next (evalBlock profile requests start n).1 = later (evalBlock profile requests start n).1 := by
  dsimp only
  let p := evalBlockProtocol requests start.1.1 later hlater
  have hn (j : Fin n) :
      p.next (evalBlock profile requests start j.val).1 = .inl (.inl (requests j)) := by
    have hlen := (evalBlock_counts profile requests start j.val j.isLt.le).1
    have hj : (evalBlock profile requests start j.val).1.1 - start.1.1 = j.val := by omega
    simp [p, evalBlockProtocol, evalBlockNext, hj, j.isLt]
  refine ⟨evalBlock_replayed p profile policy requests start seed d hn, ?_⟩
  have hn := (evalBlock_counts profile requests start n le_rfl).1
  simp [evalBlockProtocol, evalBlockNext, hn]

def probeRequests {k n : ℕ} (ctx : ProbeStage.Context k n)
    (ranks : ProbeBatchReplay.Ranks n) (j : Fin (4 * n)) : EvalQuery k :=
  (ctx.picked ranks j, ctx.left, ctx.right)

theorem measurable_probeRequests {k n : ℕ} (ctx : ProbeStage.Context k n) :
    Measurable (probeRequests ctx) := by
  apply Measurable.of_eval
  intro j
  exact (ProbeBatchReplay.measurable_picked ctx j).prodMk measurable_const

def observedBatchReplies {k n : ℕ} (h : History k) (entry : ℕ) (j : Fin n) : ℝ :=
  evalAt h (entry + j.val)

theorem measurable_observedBatchReplies {k n : ℕ} :
    Measurable (fun z : ℕ × History k => observedBatchReplies (n := n) z.2 z.1) := by
  apply Measurable.of_eval
  intro j
  exact measurable_evalAt.comp
    (((measurable_of_countable (fun t : ℕ => t + j.val)).comp measurable_fst).prodMk measurable_snd)

theorem observedBatchReplies_evalBlock {k n : ℕ} (profile : Profile k)
    (requests : Fin n → EvalQuery k) (start : History k × QueryHistory k) :
    observedBatchReplies (evalBlock profile requests start n).1 start.1.1 =
      fun j => runEval profile (requests j) := by
  funext j
  simp [observedBatchReplies, evalAt, observedEvent_evalBlock profile requests start n le_rfl
    j j.isLt]

theorem observedProbeBatch_eq {k n : ℕ} (ctx : ProbeStage.Context k n) (profile : Profile k)
    (ranks : ProbeBatchReplay.Ranks n) (start : History k × QueryHistory k) :
    let out := (evalBlock profile (probeRequests ctx ranks) start (4 * n)).1
    ProbeStage.execute ctx ranks (observedBatchReplies out start.1.1) =
      ProbeBatchReplay.run ctx (fun i => (profile i).eval ctx.left ctx.right) ranks := by
  dsimp only
  rw [observedBatchReplies_evalBlock]
  rfl


theorem suggestionSeriesTrace_append {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (profile : Profile k) (policy : CutPolicy k) (inp : SuggestionSeriesInput k m)
    (xs ys : List (Agent k)) (hq : History k × QueryHistory k) :
    suggestionSeriesTrace hk kind profile policy inp (xs ++ ys) hq =
      suggestionSeriesTrace hk kind profile policy inp ys
        (suggestionSeriesTrace hk kind profile policy inp xs hq) := by
  induction xs generalizing hq with
  | nil => rfl
  | cons i xs ih => exact ih _

/-- Private ranks and the position of their recording do not change the
queries or the observed cell and reply once the choices have been fixed. -/
theorem suggestionExecute_same_query_prefix {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (i : Agent k) (x : Fin m → Point) (policy : CutPolicy k) (eval : EvalQuery k → ℝ)
    (h h' : History k) (qh : QueryHistory k) (choice : SuggestionStage.Choices m) :
    let a := SuggestionStage.execute hk kind i x policy eval h qh choice
    let b := SuggestionStage.execute hk kind i x policy eval h' qh choice
    a.transcript = b.transcript ∧ a.observation = b.observation := by
  by_cases ha : choice.1
  · by_cases hb : choice.2.1
    · simp only [SuggestionStage.execute, ite_eq_left ha, ite_eq_left hb]
      exact ⟨rfl, rfl⟩
    · simp only [SuggestionStage.execute, ite_eq_left ha, ite_eq_right hb]
      exact ⟨rfl, rfl⟩
  · simp [SuggestionStage.execute, ha]

/-- The fixed private block gives exactly the public query prefix generated
by the one-member-at-a-time suggestion analysis. -/
theorem suggestionSeriesTrace_eq_sweep {k m n : ℕ} (profile : Profile k)
    (cfg : SuggestionSweep.Config k m) (heval : cfg.eval = runEval profile)
    (h : History k) (qh : QueryHistory k) (h' : History k)
    (roster : Fin n → Agent k) (ranks : Fin n → SuggestionSweep.FourRanks)
    (choices : Agent k → SuggestionStage.Choices m)
    (hchoices : ∀ j, choices (roster j) = SuggestionSweep.choices cfg (ranks j)) :
    (suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy (cfg.grid, choices)
      (List.ofFn roster) (h, qh)).2 =
    (SuggestionSweep.trace cfg h' qh n roster ranks).transcript := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let r := Fin.last n
    let xs := List.ofFn (Fin.init roster)
    let p := suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy
      (cfg.grid, choices) xs (h, qh)
    let pref := SuggestionSweep.trace cfg h' qh n (Fin.init roster) (Fin.init ranks)
    have hp : p.2 = pref.transcript :=
      ih (Fin.init roster) (Fin.init ranks) (fun j => hchoices j.castSucc)
    have hrs : List.ofFn roster = xs ++ [roster r] := by
      simp only [List.ofFn_succ', List.concat_eq_append, xs, r, Fin.init_def]
    rw [hrs, suggestionSeriesTrace_append]
    change (SuggestionStage.execute cfg.positive cfg.kind (roster r) cfg.grid cfg.policy
      (runEval profile) p.1 p.2 (choices (roster r))).transcript =
      (SuggestionSweep.one cfg (roster r) pref.history pref.transcript (ranks r)).transcript
    rw [hp, hchoices, ← heval]
    exact (suggestionExecute_same_query_prefix _ _ _ _ _ _ _ _ _ _).1


def suggestionQuads {n : ℕ} (r : Fin (4 * n) → Point) (j : Fin n) :
    SuggestionSweep.FourRanks :=
  (r ⟨4 * j.val, by have := j.isLt; omega⟩,
    r ⟨4 * j.val + 1, by have := j.isLt; omega⟩,
    r ⟨4 * j.val + 2, by have := j.isLt; omega⟩,
    r ⟨4 * j.val + 3, by have := j.isLt; omega⟩)

theorem measurable_suggestionQuads {n : ℕ} :
    Measurable (suggestionQuads : (Fin (4 * n) → Point) → Fin n → SuggestionSweep.FourRanks) := by
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply (⟨4 * j.val, by have := j.isLt; omega⟩ : Fin (4 * n))).prodMk
    ((measurable_pi_apply (⟨4 * j.val + 1, by have := j.isLt; omega⟩ : Fin (4 * n))).prodMk
      ((measurable_pi_apply (⟨4 * j.val + 2, by have := j.isLt; omega⟩ : Fin (4 * n))).prodMk
        (measurable_pi_apply (⟨4 * j.val + 3, by have := j.isLt; omega⟩ : Fin (4 * n)))))

theorem observedSuggestionQuads {k : ℕ} (h : History k) (seed : Seed) (d n : ℕ) :
    suggestionQuads (observedDrawBlock (4 * n) h.1 (fixedDrawHistory h seed d (4 * n))) =
      SuggestionSweep.rankBlock seed d n := by
  rw [observedDrawBlock_eq]
  funext j
  simp [suggestionQuads, SuggestionSweep.rankBlock, Nat.add_assoc]

/-- Recover a suggestion from its actual observed replies, or the
nonparticipation decision from the supplied ranks. -/
def suggestionRead {k m : ℕ} (x : Fin m → Point) (c : SuggestionStage.Choices m)
    (entry : ℕ) (h : History k) : Unit ⊕ (Fin (m + 1) × ℝ) :=
  if c.1 then
    if c.2.1 then .inr (GridCells.cellIndex x (cutAt h entry), evalAt h (entry + 1))
    else .inr (c.2.2.2, evalAt h entry)
  else .inl ()

theorem measurable_suggestionRead {k m : ℕ} :
    Measurable (fun z : ((Fin m → Point) × SuggestionStage.Choices m) × (ℕ × History k) =>
      suggestionRead z.1.1 z.1.2 z.2.1 z.2.2) := by
  let X := ((Fin m → Point) × SuggestionStage.Choices m) × (ℕ × History k)
  have hc : Measurable (fun z : X => z.1.2) := measurable_fst.snd
  have hargs : Measurable (fun z : X => z.2) := measurable_snd
  have hj := measurable_joint_cellIndex.comp
    (measurable_fst.fst.prodMk (measurable_cutAt.comp hargs))
  have hs : Measurable (fun z : X => (z.2.1 + 1, z.2.2)) :=
    ((measurable_of_countable (fun t : ℕ => t + 1)).comp measurable_snd.fst).prodMk
      measurable_snd.snd
  have h₁ := measurable_evalAt.comp hs
  have h₂ := measurable_evalAt.comp hargs
  exact Measurable.ite (by simpa using measurableSet_eq_fun hc.fst measurable_const)
    (Measurable.ite (by simpa using measurableSet_eq_fun hc.snd.fst measurable_const)
      (measurable_inr.comp (hj.prodMk h₁))
      (measurable_inr.comp (hc.snd.snd.snd.prodMk h₂))) measurable_const

theorem suggestionRead_of_execution {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (i : Agent k) (x : Fin m → Point) (policy : CutPolicy k) (eval : EvalQuery k → ℝ)
    (h : History k) (qh : QueryHistory k) (c : SuggestionStage.Choices m) :
    let step := SuggestionStage.execute hk kind i x policy eval h qh c
    suggestionRead x c h.1 step.history = codeOption step.observation := by
  dsimp only
  by_cases hp : c.1 = true
  · by_cases hc : c.2.1 = true
    · let q := SuggestionStage.cutRequest hk kind i c.2.2.1
      let y := SuggestionStage.cutPoint hk kind i policy qh c.2.2.1
      let f : Event k := .inr (.inl (q, y))
      let j := GridCells.cellIndex x y
      let req := SuggestionStage.evalRequest x i j
      let e : Event k := .inl (req, eval req)
      simp only [SuggestionStage.execute, suggestionRead, ite_eq_left hp, ite_eq_left hc]
      change Sum.inr (GridCells.cellIndex x (cutAt ((h.push f).push e) h.1),
        evalAt ((h.push f).push e) (h.1 + 1)) = Sum.inr (j, eval req)
      have hcut : cutAt ((h.push f).push e) h.1 = y := by
        have hs : h.1 < (h.push f).1 := Nat.lt_succ_self h.1
        simp [cutAt, observedEvent_push_old (h.push f) e h.1 hs, observedEvent_push_new, f]
      have heval : evalAt ((h.push f).push e) (h.1 + 1) = eval req := by
        change evalAt ((h.push f).push e) (h.push f).1 = _
        simp [evalAt, observedEvent_push_new, e]
      rw [hcut, heval]
    · let j := c.2.2.2
      let req := SuggestionStage.evalRequest x i j
      let e : Event k := .inl (req, eval req)
      simp only [SuggestionStage.execute, suggestionRead, ite_eq_left hp, ite_eq_right hc]
      change Sum.inr (j, evalAt (h.push e) h.1) = Sum.inr (j, eval req)
      simp [evalAt, observedEvent_push_new, e]
  · simp [SuggestionStage.execute, suggestionRead, hp, codeOption]

theorem suggestionRead_push_after {k m : ℕ} (x : Fin m → Point)
    (c : SuggestionStage.Choices m) (entry : ℕ) (h : History k) (e : Event k)
    (hsize : entry + suggestionCost c ≤ h.1) :
    suggestionRead x c entry (h.push e) = suggestionRead x c entry h := by
  by_cases hp : c.1 = true
  · by_cases hc : c.2.1 = true
    · have hcut : entry < h.1 := by simp [suggestionCost, hp, hc] at hsize; omega
      have heval : entry + 1 < h.1 := by simp [suggestionCost, hp, hc] at hsize; omega
      simp [suggestionRead, hp, hc, cutAt, evalAt, observedEvent_push_old h e _ hcut,
        observedEvent_push_old h e _ heval]
    · have heval : entry < h.1 := by simp [suggestionCost, hp, hc] at hsize; omega
      simp [suggestionRead, hp, hc, evalAt, observedEvent_push_old h e _ heval]
  · simp [suggestionRead, hp]


/-- The measured record for an agent is read at her fixed paid-query offset
in the chosen roster. An agent absent from the roster has no suggestion. -/
def suggestionSeriesRead {k m : ℕ} (input : SuggestionSeriesInput k m)
    (agent : Agent k) (h : History k) :
    List (Agent k) → ℕ → Unit ⊕ (Fin (m + 1) × ℝ)
  | [], _ => .inl ()
  | i :: is, entry =>
    if agent = i then suggestionRead input.1 (input.2 i) entry h
    else suggestionSeriesRead input agent h is (entry + suggestionCost (input.2 i))

theorem measurable_suggestionSeriesRead {k m : ℕ} (roster : List (Agent k))
    (agent : Agent k) :
    Measurable (fun z : SuggestionSeriesInput k m × (ℕ × History k) =>
      suggestionSeriesRead z.1 agent z.2.2 roster z.2.1) := by
  let X := SuggestionSeriesInput k m × (ℕ × History k)
  induction roster with
  | nil => exact measurable_const
  | cons i is ih =>
    have hc : Measurable (fun z : X => z.1.2 i) :=
      (measurable_pi_apply i).comp measurable_fst.snd
    by_cases he : agent = i
    · simpa only [suggestionSeriesRead, ite_eq_left he, Function.comp_def] using
        measurable_suggestionRead.comp ((measurable_fst.fst.prodMk hc).prodMk measurable_snd)
    · have ht : Measurable (fun z : X => z.2.1 + suggestionCost (z.1.2 i)) :=
        (measurable_of_countable (fun t : ℕ × ℕ => t.1 + t.2)).comp
          (measurable_snd.fst.prodMk (measurable_suggestionCost.comp hc))
      simpa only [suggestionSeriesRead, ite_eq_right he, Function.comp_def] using
        ih.comp (measurable_fst.prodMk (ht.prodMk measurable_snd.snd))

theorem suggestionSeriesRead_absent {k m : ℕ} (input : SuggestionSeriesInput k m)
    (agent : Agent k) (h : History k) (roster : List (Agent k)) (entry : ℕ)
    (ha : agent ∉ roster) : suggestionSeriesRead input agent h roster entry = .inl () := by
  induction roster generalizing entry with
  | nil => rfl
  | cons i is ih =>
    have hne : agent ≠ i := fun he => ha (List.mem_cons.mpr (.inl he))
    have hnot : agent ∉ is := fun hi => ha (List.mem_cons.mpr (.inr hi))
    simp [suggestionSeriesRead, hne, ih _ hnot]

theorem suggestionSeriesRead_append {k m : ℕ} (input : SuggestionSeriesInput k m)
    (agent : Agent k) (h : History k) (xs ys : List (Agent k)) (entry : ℕ) :
    suggestionSeriesRead input agent h (xs ++ ys) entry =
      if agent ∈ xs then suggestionSeriesRead input agent h xs entry
      else suggestionSeriesRead input agent h ys (entry + suggestionSeriesCost input.2 xs) := by
  induction xs generalizing entry with
  | nil => simp [suggestionSeriesCost]
  | cons i is ih =>
    by_cases he : agent = i
    · simp [suggestionSeriesRead, he]
    · simp [suggestionSeriesRead, he, ih, suggestionSeriesCost, Nat.add_assoc]

theorem suggestionSeriesRead_push_after {k m : ℕ} (input : SuggestionSeriesInput k m)
    (agent : Agent k) (h : History k) (e : Event k) (roster : List (Agent k)) (entry : ℕ)
    (hsize : entry + suggestionSeriesCost input.2 roster ≤ h.1) :
    suggestionSeriesRead input agent (h.push e) roster entry =
      suggestionSeriesRead input agent h roster entry := by
  induction roster generalizing entry with
  | nil => rfl
  | cons i is ih =>
    have hs : entry + (suggestionCost (input.2 i) + suggestionSeriesCost input.2 is) ≤ h.1 :=
      hsize
    by_cases he : agent = i
    · simp only [suggestionSeriesRead, ite_eq_left he]
      exact suggestionRead_push_after _ _ _ _ _ (by omega)
    · simp only [suggestionSeriesRead, ite_eq_right he]
      exact ih _ (by omega)

private theorem suggestionSeriesRead_execute_after {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (input : SuggestionSeriesInput k m) (i agent : Agent k) (history : History k)
    (qh : QueryHistory k) (policy : CutPolicy k) (eval : EvalQuery k → ℝ)
    (roster : List (Agent k)) (entry : ℕ)
    (hsize : entry + suggestionSeriesCost input.2 roster ≤ history.1) :
    let out := SuggestionStage.execute hk kind i input.1 policy eval history qh (input.2 i)
    suggestionSeriesRead input agent out.history roster entry =
      suggestionSeriesRead input agent history roster entry := by
  dsimp only
  let c := input.2 i
  let q := SuggestionStage.cutRequest hk kind i c.2.2.1
  let y := SuggestionStage.cutPoint hk kind i policy qh c.2.2.1
  by_cases ha : c.1 = true
  · by_cases hb : c.2.1 = true
    · let e : Event k := .inr (.inl (q, y))
      let q' := SuggestionStage.evalRequest input.1 i (GridCells.cellIndex input.1 y)
      let value := eval q'
      have he₀ : entry + suggestionSeriesCost input.2 roster ≤ (history.push e).1 :=
        hsize.trans (Nat.le_succ _)
      change suggestionSeriesRead input agent
        (SuggestionStage.execute hk kind i input.1 policy eval history qh c).history roster entry = _
      simp only [SuggestionStage.execute, ite_eq_left ha, ite_eq_left hb]
      change suggestionSeriesRead input agent ((history.push e).push (.inl (q', value)))
        roster entry = _
      exact (suggestionSeriesRead_push_after input agent _ _ roster entry he₀).trans
        (suggestionSeriesRead_push_after input agent _ _ roster entry hsize)
    · let q' := SuggestionStage.evalRequest input.1 i c.2.2.2
      change suggestionSeriesRead input agent
        (SuggestionStage.execute hk kind i input.1 policy eval history qh c).history roster entry = _
      simp only [SuggestionStage.execute, ite_eq_left ha, ite_eq_right hb]
      change suggestionSeriesRead input agent (history.push (.inl (q', eval q'))) roster entry = _
      exact suggestionSeriesRead_push_after input agent _ _ roster entry hsize
  · change suggestionSeriesRead input agent
      (SuggestionStage.execute hk kind i input.1 policy eval history qh c).history roster entry = _
    simp only [SuggestionStage.execute, ite_eq_right ha]

/-- For each roster member, the measured decoder on the actual terminal
history yields the observation in the analytical independent-ranks sweep. -/
theorem suggestionSeriesRead_eq_sweep {k m n : ℕ} (profile : Profile k)
    (cfg : SuggestionSweep.Config k m) (heval : cfg.eval = runEval profile)
    (h : History k) (qh : QueryHistory k) (h' : History k)
    (roster : Fin n → Agent k) (hinj : Function.Injective roster)
    (ranks : Fin n → SuggestionSweep.FourRanks)
    (choices : Agent k → SuggestionStage.Choices m)
    (hchoices : ∀ j, choices (roster j) = SuggestionSweep.choices cfg (ranks j))
    (j : Fin n) :
    let inp := (cfg.grid, choices)
    let hf := (suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy inp
      (List.ofFn roster) (h, qh)).1
    suggestionSeriesRead inp (roster j) hf (List.ofFn roster) h.1 =
      codeOption ((SuggestionSweep.trace cfg h' qh n roster ranks).observed j) := by
  dsimp only
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let last := Fin.last n
    let xs := List.ofFn (Fin.init roster)
    let inp : SuggestionSeriesInput k m := (cfg.grid, choices)
    let pre := suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy inp xs (h, qh)
    let aux := SuggestionSweep.trace cfg h' qh n (Fin.init roster) (Fin.init ranks)
    let one := SuggestionStage.execute cfg.positive cfg.kind (roster last) cfg.grid cfg.policy
      (runEval profile) pre.1 pre.2 (choices (roster last))
    have hp : pre.2 = aux.transcript :=
      suggestionSeriesTrace_eq_sweep profile cfg heval h qh h' (Fin.init roster)
        (Fin.init ranks) choices (fun a => hchoices a.castSucc)
    have hpre_len : pre.1.1 = h.1 + suggestionSeriesCost choices xs :=
      (suggestionSeriesProtocol_replays cfg.positive cfg.kind inp xs profile cfg.policy
        (fun _ => 0) h qh 0 (fun _ => .inr (.inl ())) measurable_const).2.1
    have hroster : List.ofFn roster = xs ++ [roster last] := by
      simp only [List.ofFn_succ', List.concat_eq_append, xs, last, Fin.init_def]
    have hout : (suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy inp
        (List.ofFn roster) (h, qh)).1 = one.history := by
      rw [hroster, suggestionSeriesTrace_append]
      rfl
    rw [hout, hroster, suggestionSeriesRead_append]
    refine Fin.lastCases ?_ (fun a => ?_) j
    · have hmissing : roster last ∉ xs := by
        intro hm
        obtain ⟨a, ha⟩ := List.mem_ofFn.mp hm
        have hab : a.castSucc = last := hinj ha
        have hm : a.val = n := congrArg Fin.val hab
        omega
      simp only [ite_eq_right (show roster (Fin.last n) ∉ xs from hmissing)]
      rw [← hpre_len]
      have hf : suggestionSeriesRead inp (roster last) one.history [roster last] pre.1.1 =
          codeOption one.observation := by
        simp only [suggestionSeriesRead, ite_true]
        exact suggestionRead_of_execution cfg.positive cfg.kind (roster last) cfg.grid cfg.policy
          (runEval profile) pre.1 pre.2 (choices (roster last))
      change suggestionSeriesRead inp (roster last) one.history [roster last] pre.1.1 =
        codeOption (Fin.snoc (α := fun _ : Fin (n + 1) => Option (Fin (m + 1) × ℝ)) aux.observed
          (SuggestionSweep.one cfg (roster last) aux.history aux.transcript (ranks last)).observation
          last)
      rw [hf, Fin.snoc_last]
      congr 1
      change (SuggestionStage.execute cfg.positive cfg.kind (roster last) cfg.grid cfg.policy
        (runEval profile) pre.1 pre.2 (choices (roster last))).observation = _
      rw [hp, hchoices, ← heval]
      exact (suggestionExecute_same_query_prefix _ _ _ _ _ _ _ _ _ _).2
    · have hmem : roster a.castSucc ∈ xs := List.mem_ofFn.mpr ⟨a, rfl⟩
      simp only [ite_eq_left hmem]
      have hread := suggestionSeriesRead_execute_after cfg.positive cfg.kind inp (roster last)
        (roster a.castSucc) pre.1 pre.2 cfg.policy (runEval profile) xs h.1 hpre_len.ge
      change suggestionSeriesRead inp (roster a.castSucc) one.history xs h.1 =
        codeOption (Fin.snoc (α := fun _ : Fin (n + 1) => Option (Fin (m + 1) × ℝ)) aux.observed
          (SuggestionSweep.one cfg (roster last) aux.history aux.transcript (ranks last)).observation
          a.castSucc)
      rw [hread, Fin.snoc_castSucc]
      exact ih (Fin.init roster) (fun a b he => Fin.castSucc_inj.mp (hinj he))
        (Fin.init ranks) (fun i => hchoices i.castSucc) a


/-- Locate an agent in the measured lists. On a valid list family this is
the unique cell in which she is listed, when there is one. -/
def listedCell {k b : ℕ} (L : RepairStage.Lists k b) (i : Agent k) : Unit ⊕ Fin b :=
  let occupied := Finset.univ.filter fun j => i ∈ L j
  if h : occupied.Nonempty then .inr (occupied.min' h) else .inl ()

theorem listedCell_of_mem {k b : ℕ} {s : RepairData k b} (hs : s.state.Valid)
    {i : Agent k} {j : Fin b} (hi : i ∈ s.1 j) :
    listedCell s.1 i = .inr j := by
  let occupied := Finset.univ.filter fun l => i ∈ s.1 l
  have he : occupied = {j} := by
    ext l
    simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      by_contra hj
      exact Finset.disjoint_left.1 (hs.2 l j hj) hl hi
    · rintro rfl
      exact hi
  unfold listedCell
  change (if h : occupied.Nonempty then (Sum.inr (occupied.min' h) : Unit ⊕ Fin b)
    else .inl ()) = Sum.inr j
  rw [he]
  simp

theorem listedCell_eq_absent {k b : ℕ} (L : RepairStage.Lists k b) (i : Agent k)
    (hi : ∀ j, i ∉ L j) : listedCell L i = .inl () := by
  have he : (Finset.univ.filter fun j : Fin b => i ∈ L j) = ∅ := by
    ext j
    simp [hi]
  simp [listedCell, he]

def candidateFromStages {k b : ℕ} (s : RepairData k b)
    (suggested : Agent k → Unit ⊕ (Fin b × ℝ)) (i : Agent k) : Unit ⊕ (Fin b × ℝ) :=
  (listedCell s.1 i).elim (fun _ => suggested i) (fun j => .inr (j, s.2.2 j i))

theorem measurable_candidateFromStages {k b : ℕ} (i : Agent k) :
    Measurable (fun z : RepairData k b × (Agent k → Unit ⊕ (Fin b × ℝ)) =>
      candidateFromStages z.1 z.2 i) := by
  let X := RepairData k b × (Agent k → Unit ⊕ (Fin b × ℝ))
  have hl : Measurable (fun z : X => listedCell z.1.1 i) :=
    (measurable_of_countable fun L : RepairStage.Lists k b => listedCell L i).comp measurable_fst.fst
  let read (z : X × (Unit ⊕ Fin b)) : Unit ⊕ (Fin b × ℝ) :=
    z.2.elim (fun _ => z.1.2 i) (fun j => .inr (j, z.1.1.2.2 j i))
  have hmiss : Measurable (fun z : X × Unit => z.1.2 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd
  have hfound : Measurable (fun z : X × Fin b =>
      (Sum.inr (z.2, z.1.1.2.2 z.2 i) : Unit ⊕ (Fin b × ℝ))) := by
    apply measurable_from_prod_countable_left
    intro j
    exact measurable_inr.comp (measurable_const.prodMk
      ((measurable_repair_mass j i).comp (measurable_fst : Measurable (Prod.fst : X → _))))
  have hm : Measurable read := Replay.measurable_prod_sum hmiss hfound
  exact hm.comp (measurable_id.prodMk hl)

theorem candidateFromStages_listed {k b : ℕ} {s : RepairData k b} (hs : s.state.Valid)
    (suggested : Agent k → Unit ⊕ (Fin b × ℝ)) {i : Agent k} {j : Fin b} (hi : i ∈ s.1 j) :
    candidateFromStages s suggested i = .inr (j, s.2.2 j i) := by
  simp [candidateFromStages, listedCell_of_mem hs hi]

theorem candidateFromStages_unlisted {k b : ℕ} (s : RepairData k b)
    (suggested : Agent k → Unit ⊕ (Fin b × ℝ)) {i : Agent k} (hi : ∀ j, i ∉ s.1 j) :
    candidateFromStages s suggested i = suggested i := by
  simp [candidateFromStages, listedCell_eq_absent _ _ hi]


theorem repairTrace_keepsRanks {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (initial : RepairWork k b budget) (h : History k) (qh : QueryHistory k) (t : ℕ) :
    (repairTrace kind profile initial h qh t).work.2.2.1 = initial.2.2.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let prev := repairTrace kind profile initial h qh t
    change (match prev.work.action kind with
      | .inl _ => prev
      | .inr req => ⟨prev.work.respond kind (runEval profile req), _, _, _⟩).work.2.2.1 =
      initial.2.2.1
    cases ha : prev.work.action kind with
    | inl u => simpa only [ha] using ih
    | inr q =>
      simp only [RepairWork.respond]
      cases ho : prev.work.offer kind <;> simpa only [ho, Sum.elim_inl, Sum.elim_inr] using ih

/-- The iteration used in the drift analysis consumes one supplied rank pair
per logical attempt. After repair has no offer it leaves the state fixed. -/
def repairIdeal {k b budget : ℕ} (kind : Kind) (profile : Profile k) (G : Grid b)
    (ranks : Fin budget → Point × Point) (s : RepairStage.State k b) :
    ℕ → RepairStage.State k b
  | 0 => s
  | t + 1 =>
    let prev := repairIdeal kind profile G ranks s t
    if ht : t < budget then
      let r := ranks ⟨t, ht⟩
      (RepairStage.attempt kind prev G r.1 r.2 (runEval profile)).next
    else prev

theorem repairTrace_eq_ideal {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (G : Grid b) (ranks : Fin budget → Point × Point) (s : RepairData k b)
    (h : History k) (qh : QueryHistory k) (t : ℕ) (ht : t ≤ budget) :
    (repairTrace kind profile (0, G, ranks, s) h qh t).work.2.2.2.state =
      repairIdeal kind profile G ranks s.state t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let initial : RepairWork k b budget := (0, G, ranks, s)
    let prev := repairTrace kind profile initial h qh t
    let S := prev.work.2.2.2.state
    have hb : t < budget := ht
    have hstate : S = repairIdeal kind profile G ranks s.state t := ih hb.le
    have hc := repairTrace_counts kind profile initial h qh t
    have hindex : prev.work.1 = prev.paid := by simpa [initial] using hc.2.2.2.1
    have hgrid : prev.work.2.1 = G := hc.2.2.2.2
    have hranks : prev.work.2.2.1 = ranks := repairTrace_keepsRanks kind profile initial h qh t
    have hrun : prev.work.1 < budget := by
      rw [hindex]
      exact hc.1.trans_lt hb
    let r := ranks ⟨t, hb⟩
    let rp := ranks ⟨prev.work.1, hrun⟩
    have hoff : prev.work.offer kind =
        codeOption ((RepairStage.chooseOffer kind S rp.1 rp.2).map fun o => (o.cell, o.agent)) := by
      simp only [RepairWork.offer, dite_eq_left hrun, hranks]
      rfl
    have hnext : (repairTrace kind profile initial h qh (t + 1)).work.2.2.2.state =
        (RepairStage.attempt kind S G r.1 r.2 (runEval profile)).next := by
      cases he : RepairStage.chooseOffer kind S rp.1 rp.2 with
      | none =>
        have ha : prev.work.action kind = .inl () := by
          simp [RepairWork.action, hoff, he, codeOption]
        have hr := repairNoOffer_persists kind S rp.1 rp.2 r.1 r.2 he
        change (match prev.work.action kind with
          | .inl _ => prev
          | .inr req => _).work.2.2.2.state = _
        rw [ha]
        simp [RepairStage.attempt, hr, S]
      | some o =>
        have ho : prev.work.offer kind = .inr (o.cell, o.agent) := by
          simp [hoff, he, codeOption]
        let q := G.request o.agent o.cell
        have ha : prev.work.action kind = .inr q := by
          simp [RepairWork.action, ho, hgrid, q]
        have hp : prev.paid = t := repairTrace_paid_if_active kind profile initial h qh t ha
        have hrr : rp = r := by
          have hfinite : (⟨prev.work.1, hrun⟩ : Fin budget) = ⟨t, hb⟩ :=
            Fin.ext (hindex.trans hp)
          exact congrArg ranks hfinite
        have hchoice : RepairStage.chooseOffer kind S r.1 r.2 = some o := hrr ▸ he
        change (match prev.work.action kind with
          | .inl _ => prev
          | .inr req => _).work.2.2.2.state = _
        rw [ha]
        change (prev.work.respond kind (runEval profile q)).2.2.2.state = _
        simp only [RepairWork.respond, ho, Sum.elim_inr, RepairStage.attempt, hchoice]
        change (repairData (RepairStage.finish kind S
          ⟨o.cell, o.agent⟩ (runEval profile q))).state =
          RepairStage.finish kind S o (runEval profile (RepairStage.evalFor G o))
        have hrecode (T : RepairStage.State k b) : (repairData T).state = T := by
          cases T
          rfl
        cases o
        apply hrecode
    change (repairTrace kind profile initial h qh (t + 1)).work.2.2.2.state = _
    rw [hnext, repairIdeal, dite_eq_left hb, hstate]


/-- The closed list stage determines a single order on the unlisted agents. -/
def RepairData.unlistedRoster {k b : ℕ} (s : RepairData k b) : List (Agent k) :=
  (RepairStage.unlisted s.state).sort (· ≤ ·)

theorem RepairData.unlistedRoster_nodup {k b : ℕ} (s : RepairData k b) : s.unlistedRoster.Nodup :=
  Finset.sort_nodup _ _

theorem RepairData.unlistedRoster_length_le {k b : ℕ} (s : RepairData k b) :
    s.unlistedRoster.length ≤ k := by
  unfold RepairData.unlistedRoster
  rw [Finset.length_sort]
  simpa using Finset.card_le_univ (RepairStage.unlisted s.state)

theorem mem_unlistedRoster {k b : ℕ} {s : RepairData k b} {i : Agent k} :
    i ∈ s.unlistedRoster ↔ ∀ j, i ∉ s.1 j := by
  simp only [RepairData.unlistedRoster, Finset.mem_sort, RepairStage.unlisted, RepairStage.listed,
    Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists]
  simp [RepairData.state]

theorem measurable_unlistedRoster {k b : ℕ} :
    Measurable (RepairData.unlistedRoster : RepairData k b → List (Agent k)) := by
  exact (measurable_of_countable
    (fun u : Finset (Agent k) => u.sort (· ≤ ·))).comp measurable_repairUnlisted

def RepairData.unlistedEmbedding {k b : ℕ} (s : RepairData k b) :
    Fin s.unlistedRoster.length ↪ Agent k :=
  ⟨s.unlistedRoster.get, s.unlistedRoster_nodup.injective_get⟩

theorem ofFn_unlistedEmbedding {k b : ℕ} (s : RepairData k b) :
    List.ofFn s.unlistedEmbedding = s.unlistedRoster := List.ofFn_get _

/-- The arrays can reserve one rank block per possible roster entry. Only
the initial blocks corresponding to agents on the unlisted roster are used. -/
def suggestionRanksFor {k : ℕ} (roster : List (Agent k)) (i : Agent k)
    (r : Fin (4 * k) → Point) : SuggestionSweep.FourRanks :=
  if h : roster.idxOf i < k then suggestionQuads r ⟨roster.idxOf i, h⟩
  else (0, 0, 0, 0)

theorem measurable_suggestionRanksFor {k : ℕ} (i : Agent k) :
    Measurable (fun z : List (Agent k) × (Fin (4 * k) → Point) =>
      suggestionRanksFor z.1 i z.2) := by
  apply measurable_from_prod_countable_right
  intro roster
  by_cases h : roster.idxOf i < k
  · simp only [suggestionRanksFor, dite_eq_left h]
    exact (measurable_pi_apply (⟨roster.idxOf i, h⟩ : Fin k)).comp measurable_suggestionQuads
  · simp only [suggestionRanksFor, dite_eq_right h]
    exact measurable_const

theorem suggestionRanksFor_matches {k b : ℕ} (s : RepairData k b)
    (h : History k) (seed : Seed) (d : ℕ) (j : Fin s.unlistedRoster.length) :
    suggestionRanksFor s.unlistedRoster (s.unlistedEmbedding j)
      (observedDrawBlock (4 * k) h.1 (fixedDrawHistory h seed d (4 * k))) =
      SuggestionSweep.rankBlock seed d s.unlistedRoster.length j := by
  have hidx : s.unlistedRoster.idxOf (s.unlistedEmbedding j) = j.val :=
    s.unlistedRoster_nodup.idxOf_getElem j.val j.isLt
  have hj : j.val < k := j.isLt.trans_le s.unlistedRoster_length_le
  have hfit : s.unlistedRoster.idxOf (s.unlistedEmbedding j) < k := hidx.symm ▸ hj
  simp only [suggestionRanksFor, dite_eq_left hfit, observedSuggestionQuads,
    SuggestionSweep.rankBlock, hidx]

def suggestionSeriesInput {k m : ℕ} (x : Fin m → Point) (p c : Point)
    (roster : List (Agent k)) (r : Fin (4 * k) → Point) : SuggestionSeriesInput k m :=
  (x, fun i => suggestionChoice p c (suggestionRanksFor roster i r))

theorem measurable_suggestionSeriesInput {k m : ℕ} :
    Measurable (fun z : (Fin m → Point) ×
      ((Point × Point) × (List (Agent k) × (Fin (4 * k) → Point))) =>
      suggestionSeriesInput z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2) := by
  refine measurable_fst.prodMk (Measurable.of_eval ?_)
  intro i
  exact measurable_suggestionChoice.comp
    (measurable_snd.fst.prodMk ((measurable_suggestionRanksFor i).comp measurable_snd.snd))


/-- End of the completed initial goods lists, computed from the already
measured reference row. -/
def goodsListsEnd {k : ℕ} (γ a : ℝ) (m entry : ℕ) (h : History k) : ℕ :=
  entry + 3 * m + 1 + (m + 1) + ∑ j, goodsListSize γ a (observedReferenceMass m entry h) j

set_option maxHeartbeats 800000 in
-- Infer measurability on the reference vector and its derived finite list sizes.
theorem measurable_goodsListsEnd {k : ℕ} (γ : ℝ) (m : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k => goodsListsEnd γ z.1.1 m z.1.2 z.2) := by
  let X := (ℝ × ℕ) × History k
  have hr : Measurable (fun z : X => observedReferenceMass m z.1.2 z.2) :=
    (measurable_observedReferenceMass m).comp (measurable_fst.snd.prodMk measurable_snd)
  have hs : Measurable (fun z : X => goodsListSize γ z.1.1
      (observedReferenceMass m z.1.2 z.2)) :=
    (measurable_goodsListSize γ).comp (measurable_fst.fst.prodMk hr)
  let finish (z : ℕ × (Fin (m + 1) → ℕ)) : ℕ :=
    z.1 + 3 * m + 1 + (m + 1) + ∑ j, z.2 j
  exact (measurable_of_countable finish).comp (measurable_fst.snd.prodMk hs)

theorem goodsListsEnd_push_after {k : ℕ} (γ a : ℝ) (m entry : ℕ)
    (h : History k) (e : Event k) (hend : goodsListsEnd γ a m entry h ≤ h.1) :
    goodsListsEnd γ a m entry (h.push e) = goodsListsEnd γ a m entry h := by
  have href : entry + 3 * m + 1 + (m + 1) ≤ h.1 :=
    (Nat.le_add_right _ _).trans hend
  simp only [goodsListsEnd, observedReferenceMass_push_after _ _ _ href]

theorem observedGoodsData_push_after {k : ℕ} (γ a : ℝ) (m entry : ℕ)
    (h : History k) (e : Event k) (hend : goodsListsEnd γ a m entry h ≤ h.1) :
    observedGoodsData γ a m entry (h.push e) = observedGoodsData γ a m entry h := by
  let tick := entry + 3 * m + 1 + (m + 1)
  let row := observedReferenceMass m entry h
  let sz := goodsListSize γ a row
  have htick : tick ≤ h.1 := (Nat.le_add_right _ _).trans hend
  simp only [observedGoodsData, observedReferenceMass_push_after _ _ _ htick]
  by_cases hfit : (∑ j, sz j) ≤ k
  · change goodsDataWith sz row tick (h.push e) = goodsDataWith sz row tick h
    simp only [goodsDataWith, dite_eq_left hfit, Prod.mk.injEq, true_and]
    funext j i
    by_cases hi : i ∈ goodsList sz hfit j
    · have hi' := (mem_goodsList_iff sz hfit j i).1 hi
      have hmono : goodsListOffset sz (j.val + 1) ≤ goodsListOffset sz (m + 1) :=
        goodsListOffset_mono sz (Nat.succ_le_of_lt j.isLt)
      rw [goodsListOffset_end] at hmono
      have hbound : tick + ∑ l, sz l ≤ h.1 := hend
      have hpoint : tick + i.val < h.1 := by omega
      simp only [ite_eq_left hi, evalAt, observedEvent_push_old h e _ hpoint]
    · simp only [ite_eq_right hi]
  · change goodsDataWith sz row tick (h.push e) = goodsDataWith sz row tick h
    simp only [goodsDataWith, dite_eq_right hfit]

theorem observedDrawBlock_push_after {k : ℕ} (size entry : ℕ) (h : History k)
    (e : Event k) (hend : entry + size ≤ h.1) :
    observedDrawBlock size entry (h.push e) = observedDrawBlock size entry h := by
  funext i
  have hi : entry + i.val < h.1 := by have := i.isLt; omega
  simp only [observedDrawBlock, drawAt, observedEvent_push_old h e _ hi]

/-- At the repair entry the observed initial lists and full private draw
block determine the actual repair start memory. -/
def goodsRepairStart {k : ℕ} (γ a : ℝ) (m entry budget : ℕ) (h : History k) :
    ℕ × RepairWork k (m + 1) budget :=
  let endLists := goodsListsEnd γ a m entry h
  (endLists + 2 * budget, 0, GridCells.grid (observedGridCuts m entry h),
    repairPairs (observedDrawBlock (2 * budget) endLists h), observedGoodsData γ a m entry h)

theorem measurable_goodsRepairStart {k : ℕ} (γ : ℝ) (m budget : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k => goodsRepairStart γ z.1.1 m z.1.2 budget z.2) := by
  let X := (ℝ × ℕ) × History k
  have he : Measurable (fun z : X => goodsListsEnd γ z.1.1 m z.1.2 z.2) :=
    measurable_goodsListsEnd γ m
  have hd : Measurable (fun z : X => goodsListsEnd γ z.1.1 m z.1.2 z.2 + 2 * budget) :=
    (measurable_of_countable (fun t : ℕ => t + 2 * budget)).comp he
  have hg : Measurable (fun z : X => GridCells.grid (observedGridCuts m z.1.2 z.2)) :=
    GridCells.measurable_grid.comp ((measurable_observedGridCuts m).comp
      (measurable_fst.snd.prodMk measurable_snd))
  have hb : Measurable (fun z : X =>
      repairPairs (observedDrawBlock (2 * budget) (goodsListsEnd γ z.1.1 m z.1.2 z.2) z.2)) :=
    measurable_repairPairs.comp ((measurable_observedDrawBlock _).comp
      (he.prodMk measurable_snd))
  have hi : Measurable (fun z : X => observedGoodsData γ z.1.1 m z.1.2 z.2) :=
    measurable_observedGoodsData γ m
  exact hd.prodMk (measurable_const.prodMk (hg.prodMk (hb.prodMk hi)))

theorem goodsRepairStart_push_after {k : ℕ} (γ a : ℝ) (m entry budget : ℕ)
    (h : History k) (e : Event k) (hend : (goodsRepairStart γ a m entry budget h).1 ≤ h.1) :
    goodsRepairStart γ a m entry budget (h.push e) = goodsRepairStart γ a m entry budget h := by
  have hb : goodsListsEnd γ a m entry h + 2 * budget ≤ h.1 := hend
  have he : goodsListsEnd γ a m entry h ≤ h.1 := (Nat.le_add_right _ _).trans hb
  have hn : entry + 3 * m ≤ h.1 := by
    have he' : entry + 3 * m + 1 + (m + 1) ≤ h.1 := (Nat.le_add_right _ _).trans he
    omega
  simp only [goodsRepairStart, goodsListsEnd_push_after _ _ _ _ _ _ he,
    observedGridCuts_push_after _ _ _ hn, observedDrawBlock_push_after _ _ _ _ hb,
    observedGoodsData_push_after _ _ _ _ _ _ he]


abbrev SuggestionPhaseInput (k m : ℕ) :=
  (ℕ × ((Fin m → Point) × RepairData k (m + 1))) × History k

def suggestionsInput {k m : ℕ} (p c : Point) (z : SuggestionPhaseInput k m) :
    List (Agent k) × SuggestionSeriesInput k m :=
  let roster := z.1.2.2.unlistedRoster
  let choices := suggestionSeriesInput z.1.2.1 p c roster (observedDrawBlock (4 * k) z.1.1 z.2)
  (roster, choices)

theorem measurable_suggestionsInput {k m : ℕ} (p c : Point) :
    Measurable (suggestionsInput (k := k) (m := m) p c) := by
  let X := SuggestionPhaseInput k m
  have hr : Measurable (fun z : X => z.1.2.2.unlistedRoster) :=
    measurable_unlistedRoster.comp measurable_fst.snd.snd
  have hd : Measurable (fun z : X => observedDrawBlock (4 * k) z.1.1 z.2) :=
    (measurable_observedDrawBlock _).comp (measurable_fst.fst.prodMk measurable_snd)
  exact hr.prodMk (measurable_suggestionSeriesInput.comp
    (measurable_fst.snd.fst.prodMk ((measurable_const (a := (p, c))).prodMk (hr.prodMk hd))))

/-- Draw a fixed private block first, then make the bounded suggestions
from the terminal list state. -/
def suggestionsNext {k m : ℕ} (hk : 0 < k) (kind : Kind) (p c : Point)
    (later : History k → Step k) (z : SuggestionPhaseInput k m) : Step k :=
  let entry := z.1.1 + 4 * k
  if z.2.1 < entry then .inr (.inl ())
  else
    let data := suggestionsInput p c z
    suggestionSeriesNext hk kind later data.1 data.2 entry z.2

theorem measurable_suggestionsNext {k m : ℕ} (hk : 0 < k) (kind : Kind) (p c : Point)
    {later : History k → Step k} (hlater : Measurable later) :
    Measurable (suggestionsNext (m := m) hk kind p c later) := by
  let X := SuggestionPhaseInput k m
  have he : Measurable (fun z : X => z.1.1 + 4 * k) :=
    (measurable_of_countable (fun n : ℕ => n + 4 * k)).comp measurable_fst.fst
  have hh : Measurable (fun z : X => z.2.1) := measurable_historyLength.comp measurable_snd
  have hs := measurable_suggestionsInput (k := k) (m := m) p c
  have hc := (measurable_suggestionSeriesNext hk kind later hlater).comp
    (hs.fst.prodMk (hs.snd.prodMk (he.prodMk measurable_snd)))
  exact Measurable.ite (measurableSet_lt hh he) measurable_const hc

def suggestionsRead {k m : ℕ} (p c : Point) (z : SuggestionPhaseInput k m) (i : Agent k) :
    Unit ⊕ (Fin (m + 1) × ℝ) :=
  let inp := suggestionsInput p c z
  suggestionSeriesRead inp.2 i z.2 inp.1 (z.1.1 + 4 * k)

theorem measurable_suggestionsRead {k m : ℕ} (p c : Point) (i : Agent k) :
    Measurable (fun z : SuggestionPhaseInput k m => suggestionsRead p c z i) := by
  let X := SuggestionPhaseInput k m
  have hread : Measurable (fun z : List (Agent k) × (SuggestionSeriesInput k m × (ℕ × History k)) =>
      suggestionSeriesRead z.2.1 i z.2.2.2 z.1 z.2.2.1) :=
    measurable_from_prod_countable_right (fun ls => measurable_suggestionSeriesRead ls i)
  have he : Measurable (fun z : X => z.1.1 + 4 * k) :=
    (measurable_of_countable (fun n : ℕ => n + 4 * k)).comp measurable_fst.fst
  have hs := measurable_suggestionsInput (k := k) (m := m) p c
  exact hread.comp (hs.fst.prodMk (hs.snd.prodMk (he.prodMk measurable_snd)))

def suggestCandidate {k m : ℕ} (p c : Point) (z : SuggestionPhaseInput k m) (i : Agent k) :
    Unit ⊕ (Fin (m + 1) × ℝ) :=
  candidateFromStages z.1.2.2 (suggestionsRead p c z) i

theorem measurable_suggestCandidate {k m : ℕ} (p c : Point) (i : Agent k) :
    Measurable (fun z : SuggestionPhaseInput k m => suggestCandidate p c z i) :=
  (measurable_candidateFromStages i).comp (measurable_fst.snd.snd.prodMk
    (Measurable.of_eval (measurable_suggestionsRead p c)))


/-- Read the repair result from the physical history after the fixed draw
block and evaluations. The index remains the total paid repair count. -/
def goodsRepairSnapshot {k : ℕ} (γ a : ℝ) (m entry budget : ℕ) (h : History k) :
    ℕ × RepairWork k (m + 1) budget :=
  let start := goodsRepairStart γ a m entry budget h
  (start.1, Calls.scan (repairStep .cake) start.1 start.2 h)

theorem measurable_goodsRepairSnapshot {k : ℕ} (γ : ℝ) (m budget : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k =>
      goodsRepairSnapshot γ z.1.1 m z.1.2 budget z.2) := by
  let X := (ℝ × ℕ) × History k
  have hs : Measurable (fun z : X => goodsRepairStart γ z.1.1 m z.1.2 budget z.2) :=
    measurable_goodsRepairStart γ m budget
  have hscan := Calls.measurable_scan (repairStep .cake)
    (measurable_repairStep (k := k) (b := m + 1) (budget := budget) .cake)
  exact hs.fst.prodMk (hscan.comp (hs.prodMk measurable_snd))

def goodsSuggestionPhase {k : ℕ} (γ a : ℝ) (m entry budget : ℕ) (h : History k) :
    SuggestionPhaseInput k m :=
  let state := goodsRepairSnapshot γ a m entry budget h
  ((state.1 + state.2.1, observedGridCuts m entry h, state.2.2.2.2), h)

theorem measurable_goodsSuggestionPhase {k : ℕ} (γ : ℝ) (m budget : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k =>
      goodsSuggestionPhase γ z.1.1 m z.1.2 budget z.2) := by
  let X := (ℝ × ℕ) × History k
  have hs : Measurable (fun z : X => goodsRepairSnapshot γ z.1.1 m z.1.2 budget z.2) :=
    measurable_goodsRepairSnapshot γ m budget
  have ht := (measurable_of_countable (fun a : ℕ × ℕ => a.1 + a.2)).comp
    (hs.fst.prodMk hs.snd.fst)
  have hg : Measurable (fun z : X => observedGridCuts m z.1.2 z.2) :=
    (measurable_observedGridCuts m).comp (measurable_fst.snd.prodMk measurable_snd)
  exact (ht.prodMk (hg.prodMk hs.snd.snd.snd.snd)).prodMk measurable_snd

def afterListsCommand {k : ℕ} (z : (ℕ × ℕ) × ((Unit ⊕ EvalQuery k) × Step k)) :
    Step k :=
  if z.1.1 < z.1.2 then .inr (.inl ())
  else z.2.1.elim (fun _ => z.2.2) (fun q => .inl (.inl q))

private theorem measurable_afterListsCommand {k : ℕ} :
    Measurable (afterListsCommand (k := k)) := by
  have hc : Measurable (fun z : Step k × (Unit ⊕ EvalQuery k) =>
      z.2.elim (fun _ => z.1) (fun q => .inl (.inl q))) :=
    Replay.measurable_prod_sum measurable_fst
      (measurable_inl.comp (measurable_inl.comp measurable_snd))
  exact Measurable.ite (measurableSet_lt measurable_fst.fst measurable_fst.snd) measurable_const
    (hc.comp (measurable_snd.snd.prodMk measurable_snd.fst))

private def goodsTrialTail {k : ℕ} (hk : 0 < k) (p c : Point) (γ a : ℝ) (m entry budget : ℕ)
    (h : History k) : Step k :=
  let state := goodsRepairSnapshot γ a m entry budget h
  let suggest := suggestionsNext hk .cake p c (fun _ => frontStop)
    (goodsSuggestionPhase γ a m entry budget h)
  afterListsCommand ((h.1, state.1), state.2.action .cake, suggest)

set_option maxHeartbeats 600000 in
-- The four varying command inputs use different products of stage data.
private theorem measurable_goodsTrialTail {k : ℕ} (hk : 0 < k) (p c : Point) (γ : ℝ)
    (m budget : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k => goodsTrialTail hk p c γ z.1.1 m z.1.2 budget z.2) := by
  let X := (ℝ × ℕ) × History k
  have hs : Measurable (fun z : X => goodsRepairSnapshot γ z.1.1 m z.1.2 budget z.2) :=
    measurable_goodsRepairSnapshot γ m budget
  have hh : Measurable (fun z : X => z.2.1) := measurable_historyLength.comp measurable_snd
  have ha : Measurable (fun z : X =>
      (goodsRepairSnapshot γ z.1.1 m z.1.2 budget z.2).2.action .cake) :=
    (measurable_repairWork_action (k := k) (b := m + 1) (budget := budget) .cake).comp hs.snd
  have hfn : Measurable (suggestionsNext (m := m) hk .cake p c (fun _ : History k => frontStop)) :=
    measurable_suggestionsNext hk .cake p c measurable_const
  have harg : Measurable (fun z : X => goodsSuggestionPhase γ z.1.1 m z.1.2 budget z.2) :=
    measurable_goodsSuggestionPhase γ m budget
  have hcmd : Measurable (fun z : X =>
      suggestionsNext hk .cake p c (fun _ : History k => frontStop)
        (goodsSuggestionPhase γ z.1.1 m z.1.2 budget z.2)) := hfn.comp harg
  exact (measurable_afterListsCommand (k := k)).comp
    ((hh.prodMk hs.fst).prodMk (ha.prodMk hcmd))

private def goodsTrialAfterFront {k : ℕ} (hk : 0 < k) (p c : Point) (γ a : ℝ)
    (m entry budget : ℕ) (h : History k) : Step k :=
  (goodsAction γ a m entry h).elim
    (fun _ => goodsTrialTail hk p c γ a m entry budget h)
    (fun q => .inl (.inl q))

set_option maxHeartbeats 1200000 in
-- Infer the product measurability instances for the jointly varying nested stage data.
private theorem measurable_goodsTrialAfterFront {k : ℕ} (hk : 0 < k) (p c : Point) (γ : ℝ)
    (m budget : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k =>
      goodsTrialAfterFront hk p c γ z.1.1 m z.1.2 budget z.2) := by
  let X := (ℝ × ℕ) × History k
  have haction : Measurable (fun z : X => goodsAction γ z.1.1 m z.1.2 z.2) :=
    (measurable_goodsAction γ m).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hread : Measurable (fun z : X × (Unit ⊕ EvalQuery k) => z.2.elim
      (fun _ => goodsTrialTail hk p c γ z.1.1.1 m z.1.1.2 budget z.1.2)
      (fun q => .inl (.inl q))) :=
    Replay.measurable_prod_sum
      ((measurable_goodsTrialTail hk p c γ m budget).comp measurable_fst)
      (measurable_inl.comp (measurable_inl.comp measurable_snd))
  exact hread.comp (measurable_id.prodMk haction)

/-- The goods observation controller combines grid, reference, initial
lists, repair, and suggestions using only the growing physical history. -/
def goodsTrialNext {k : ℕ} (hk : 0 < k) (p c : Point) (γ a : ℝ)
    (m entry budget : ℕ) (h : History k) : Step k :=
  (frontAction hk m entry h).elim
    (fun _ => goodsTrialAfterFront hk p c γ a m entry budget h)
    id

set_option maxHeartbeats 1200000 in
-- Infer the product measurability instances for the jointly varying nested stage data.
theorem measurable_goodsTrialNext {k : ℕ} (hk : 0 < k) (p c : Point) (γ : ℝ)
    (m budget : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k =>
      goodsTrialNext hk p c γ z.1.1 m z.1.2 budget z.2) := by
  let X := (ℝ × ℕ) × History k
  have hfront : Measurable (fun z : X => frontAction hk m z.1.2 z.2) :=
    (measurable_frontAction hk m).comp (measurable_fst.snd.prodMk measurable_snd)
  have hread : Measurable (fun z : X × (Unit ⊕ Step k) => z.2.elim
      (fun _ => goodsTrialAfterFront hk p c γ z.1.1.1 m z.1.1.2 budget z.1.2) id) :=
    Replay.measurable_prod_sum
      ((measurable_goodsTrialAfterFront hk p c γ m budget).comp measurable_fst) measurable_snd
  exact hread.comp (measurable_id.prodMk hfront)

def goodsObservation {k : ℕ} (hk : 0 < k) (p c : Point) (γ a : ℝ)
    (m entry budget : ℕ) : Protocol k where
  next := goodsTrialNext hk p c γ a m entry budget
  measurable_next := by
    have hargs : Measurable (fun h : History k => ((a, entry), h)) :=
      measurable_const.prodMk measurable_id
    exact (measurable_goodsTrialNext hk p c γ m budget).comp hargs

def goodsCandidate {k : ℕ} (p c : Point) (γ a : ℝ) (m entry budget : ℕ)
    (h : History k) (i : Agent k) : Unit ⊕ (Fin (m + 1) × ℝ) :=
  suggestCandidate p c (goodsSuggestionPhase γ a m entry budget h) i

set_option maxHeartbeats 1200000 in
-- Infer the product measurability instances for the jointly varying nested stage data.
theorem measurable_goodsCandidate {k : ℕ} (p c : Point) (γ : ℝ) (m budget : ℕ)
    (i : Agent k) :
    Measurable (fun z : (ℝ × ℕ) × History k =>
      goodsCandidate p c γ z.1.1 m z.1.2 budget z.2 i) :=
  (measurable_suggestCandidate p c i).comp (measurable_goodsSuggestionPhase γ m budget)


private def keptSlot {n : ℕ} (i : Fin n) : Fin (4 * n) :=
  ⟨i.val, by have := i.isLt; omega⟩

def probeKept {k n : ℕ} (picked : Fin (4 * n) ↪ Agent k) (v : Fin (4 * n) → ℝ) :
    Finset (Agent k) :=
  Finset.univ.image (fun i : Fin n => picked (FiniteSorting.sortSlots v picked (keptSlot i)))

theorem measurable_probeKept {k n : ℕ} (picked : Fin (4 * n) ↪ Agent k) :
    Measurable (probeKept picked) := by
  apply measurable_finset_iff.2
  intro a
  apply measurableSet_setOfPred.1
  have h (i : Fin n) : Measurable (fun v => picked (FiniteSorting.sortSlots v picked (keptSlot i))) :=
    (measurable_of_countable (fun j => picked j)).comp (measurable_probeSortSlot picked (keptSlot i))
  convert MeasurableSet.iUnion (fun i => (h i) (measurableSet_singleton a)) using 1
  ext v
  simp [probeKept]

theorem probeKept_eq_cheapest {k n : ℕ} (b : ProbeStage.Batch k n) :
    probeKept b.picked b.observed = BurntListStage.roster (BurntListStage.cheapest b) := by
  ext i
  simp [probeKept, BurntListStage.roster, BurntListStage.cheapest, ProbeStage.Batch.row,
    ProbeStage.Batch.query, ProbeStage.Batch.order, keptSlot]

def probeValue {k n : ℕ} (picked : Fin n ↪ Agent k) (v : Fin n → ℝ) (i : Agent k) : ℝ :=
  if h : ∃ j, picked j = i then v h.choose else 0

theorem measurable_probeValue {k n : ℕ} (picked : Fin n ↪ Agent k) (i : Agent k) :
    Measurable (fun v => probeValue picked v i) := by
  by_cases h : ∃ j, picked j = i
  · simpa only [probeValue, dite_eq_left h] using measurable_pi_apply h.choose
  · simp only [probeValue, dite_eq_right h]
    exact measurable_const

theorem probeValue_picked {k n : ℕ} (picked : Fin n ↪ Agent k) (v : Fin n → ℝ) (j : Fin n) :
    probeValue picked v (picked j) = v j := by
  have hex : ∃ j', picked j' = picked j := ⟨j, rfl⟩
  have hj : hex.choose = j := picked.injective hex.choose_spec
  rw [probeValue, dite_eq_left hex, hj]

theorem probeKept_recorded {k n : ℕ} (ctx : ProbeStage.Context k n)
    (rank : ProbeBatchReplay.Ranks n) (profile : Profile k)
    (entry : History k × QueryHistory k) :
    let q := probeRequests ctx rank
    let out := (evalBlock profile q entry (4 * n)).1
    let replies := observedBatchReplies (n := 4 * n) out entry.1.1
    ∀ i ∈ probeKept (ctx.picked rank) replies, ∃ j : Fin (4 * n),
      observedEvent out (entry.1.1 + j.val) =
        .inl ((i, ctx.left, ctx.right), probeValue (ctx.picked rank) replies i) := by
  dsimp only
  intro i hi
  obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hi
  let v := observedBatchReplies (n := 4 * n)
    (evalBlock profile (probeRequests ctx rank) entry (4 * n)).1 entry.1.1
  let a := FiniteSorting.sortSlots v (ctx.picked rank) (keptSlot j)
  have he : ctx.picked rank a = i := hj
  refine ⟨a, ?_⟩
  rw [observedEvent_evalBlock profile _ entry _ le_rfl a a.isLt, ← he, probeValue_picked]
  simp only [observedBatchReplies_evalBlock]
  rfl


private theorem goodsAction_after_lists {k : ℕ} (γ a : ℝ) (m entry : ℕ)
    (h : History k) (hend : goodsListsEnd γ a m entry h ≤ h.1) :
    goodsAction γ a m entry h = .inl () := by
  have hguard : ¬h.1 - (entry + 3 * m + 1 + (m + 1)) <
      ∑ j, goodsListSize γ a (observedReferenceMass m entry h) j := by
    unfold goodsListsEnd at hend
    omega
  unfold goodsAction goodsActionAt
  split_ifs with hi
  · simp [goodsCellAt, hguard]
  · rfl

private theorem goodsTrialNext_after_lists {k : ℕ} (hk : 0 < k) (p c : Point) (γ a : ℝ)
    (m entry budget : ℕ) (h : History k) (hend : goodsListsEnd γ a m entry h ≤ h.1)
    (hgood : GridStage.GoodRaw (observedGridCuts m entry h)) :
    goodsTrialNext hk p c γ a m entry budget h = goodsTrialTail hk p c γ a m entry budget h := by
  have hpre : entry + 3 * m + 1 + (m + 1) ≤ h.1 :=
    (Nat.le_add_right _ _).trans hend
  rw [goodsTrialNext, frontAction_handoff hk m entry h hpre hgood]
  change goodsNext γ a m entry (goodsTrialTail hk p c γ a m entry budget) h = _
  simp [goodsNext, goodsAction_after_lists γ a m entry h hend]

theorem repairStep_inactive {k b budget : ℕ} (kind : Kind)
    (work : RepairWork k b budget) (ha : work.action kind = .inl ()) (e : Event k) :
    repairStep kind (work, e) = work := by
  cases ho : work.offer kind with
  | inl u =>
    cases e <;> simp [repairStep, RepairWork.respond, ho]
  | inr o => simp [RepairWork.action, ho] at ha

theorem goodsRepairSnapshot_push_after_handoff {k : ℕ} (γ a : ℝ) (m entry budget : ℕ)
    (h : History k) (e : Event k)
    (hsize : (goodsRepairStart γ a m entry budget h).1 ≤ h.1)
    (hdone : ((goodsRepairSnapshot γ a m entry budget h).2).action .cake = .inl ()) :
    goodsRepairSnapshot γ a m entry budget (h.push e) =
      goodsRepairSnapshot γ a m entry budget h := by
  let start := goodsRepairStart γ a m entry budget h
  have he := goodsRepairStart_push_after γ a m entry budget h e hsize
  simp only [goodsRepairSnapshot, he]
  rw [Calls.scan_push _ _ _ _ _ hsize]
  exact congrArg (Prod.mk start.1) (repairStep_inactive .cake _ hdone e)

private theorem goodsSuggestionPhase_push_after_handoff {k : ℕ} (γ a : ℝ)
    (m entry budget : ℕ) (h : History k) (e : Event k)
    (hsize : (goodsRepairStart γ a m entry budget h).1 ≤ h.1)
    (hdone : ((goodsRepairSnapshot γ a m entry budget h).2).action .cake = .inl ()) :
    (goodsSuggestionPhase γ a m entry budget (h.push e)).1 =
      (goodsSuggestionPhase γ a m entry budget h).1 := by
  have hbefore : entry + 3 * m ≤ h.1 := by
    change goodsListsEnd γ a m entry h + 2 * budget ≤ h.1 at hsize
    unfold goodsListsEnd at hsize
    omega
  simp only [goodsSuggestionPhase, goodsRepairSnapshot_push_after_handoff _ _ _ _ _ _ _
    hsize hdone, observedGridCuts_push_after _ _ _ hbefore]

/-- A history property preserved by each pushed event holds at every
running state reached from an entry satisfying the property. -/
theorem trialRunFrom_history_invariant {k : ℕ} (program : Protocol k)
    (profile : Profile k) (policy : CutPolicy k) (seed : Seed)
    (P : History k → Prop) (h : History k) (qh : QueryHistory k) (d : ℕ)
    (hP : P h) (hpush : ∀ H e, P H → P (H.push e)) :
    ∀ t h' qh' d', program.runFrom profile policy seed (.running h qh d) t =
      .running h' qh' d' → P h' := by
  intro t
  induction t with
  | zero =>
    intro h' qh' d' hr
    change RunState.running h qh d = _ at hr
    cases hr
    exact hP
  | succ t ih =>
    intro h' qh' d' hr
    rw [Protocol.runFrom] at hr
    generalize hg : program.runFrom profile policy seed (.running h qh d) t = state at hr
    cases state with
    | returned ht D q => cases hr
    | running ht rt dt =>
      have hp := ih ht rt dt hg
      cases he : program.next ht with
      | inl req =>
        cases req <;> simp only [Protocol.advance, he, RunState.running.injEq] at hr <;>
          obtain ⟨rfl, _, _⟩ := hr <;> exact hpush _ _ hp
      | inr command =>
        cases command with
        | inl u =>
          cases u
          simp only [Protocol.advance, he, RunState.running.injEq] at hr
          obtain ⟨rfl, _, _⟩ := hr
          exact hpush _ _ hp
        | inr D => simp [Protocol.advance, he] at hr


private theorem fixedDrawHistory_goods_prefix {k : ℕ} (γ a : ℝ) (m entry : ℕ)
    (h : History k) (seed : Seed) (d t : ℕ)
    (hfixed : goodsListsEnd γ a m entry h ≤ h.1) :
    let hf := fixedDrawHistory h seed d t
    goodsListsEnd γ a m entry hf = goodsListsEnd γ a m entry h ∧
      observedGridCuts m entry hf = observedGridCuts m entry h ∧
      observedGoodsData γ a m entry hf = observedGoodsData γ a m entry h := by
  dsimp only
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    let pre := fixedDrawHistory h seed d t
    have he : goodsListsEnd γ a m entry pre ≤ pre.1 := by
      have hlen : pre.1 = h.1 + t := fixedDrawHistory_length h seed d t
      have hsame : goodsListsEnd γ a m entry pre = goodsListsEnd γ a m entry h := ih.1
      omega
    have hg : entry + 3 * m ≤ pre.1 := by
      unfold goodsListsEnd at he
      omega
    let e : Event k := .inr (.inr (seed (d + t)))
    exact ⟨(goodsListsEnd_push_after γ a m entry pre e he).trans ih.1,
      (observedGridCuts_push_after m entry pre hg e).trans ih.2.1,
      (observedGoodsData_push_after γ a m entry pre e he).trans ih.2.2⟩

/-- The actual goods trial first draws exactly the bounded repair block
after the initial lists, without adding anything to the public transcript. -/
theorem goodsObservation_replay_repair_draws {k : ℕ} (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (m entry budget : ℕ) (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (h : History k) (qh : QueryHistory k) (d t : ℕ)
    (hend : goodsListsEnd γ a m entry h = h.1)
    (hgood : GridStage.GoodRaw (observedGridCuts m entry h)) (ht : t ≤ 2 * budget) :
    (goodsObservation hk p c γ a m entry budget).runFrom profile policy seed
      (.running h qh d) t =
      .running (fixedDrawHistory h seed d t) qh (d + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let pre := fixedDrawHistory h seed d t
    have hlen : pre.1 = h.1 + t := fixedDrawHistory_length h seed d t
    have hprefix := fixedDrawHistory_goods_prefix γ a m entry h seed d t hend.le
    have hpre : goodsListsEnd γ a m entry pre = h.1 := hprefix.1.trans hend
    have hgood' : GridStage.GoodRaw (observedGridCuts m entry pre) := hprefix.2.1 ▸ hgood
    have htime : goodsListsEnd γ a m entry pre ≤ pre.1 := by omega
    have hbefore : pre.1 < (goodsRepairSnapshot γ a m entry budget pre).1 := by
      change pre.1 < goodsListsEnd γ a m entry pre + 2 * budget
      omega
    have hnext : (goodsObservation hk p c γ a m entry budget).next pre = .inr (.inl ()) := by
      change goodsTrialNext hk p c γ a m entry budget pre = _
      rw [goodsTrialNext_after_lists hk p c γ a m entry budget pre htime hgood']
      simp [goodsTrialTail, afterListsCommand, hbefore]
    rw [Protocol.runFrom, ih (by omega), Protocol.advance, hnext]
    rfl

theorem goodsRepairStart_replayed {k : ℕ} (γ a : ℝ) (m entry budget : ℕ)
    (h : History k) (seed : Seed) (d : ℕ) (hend : goodsListsEnd γ a m entry h = h.1) :
    goodsRepairStart γ a m entry budget (fixedDrawHistory h seed d (2 * budget)) =
      (h.1 + 2 * budget, 0, GridCells.grid (observedGridCuts m entry h),
        GridStage.rankBlock seed d budget, observedGoodsData γ a m entry h) := by
  have hf := fixedDrawHistory_goods_prefix γ a m entry h seed d (2 * budget) hend.le
  simp only [goodsRepairStart, hf.1, hf.2.1, hf.2.2, hend]
  rw [observedRepairPairs]


theorem repairTrace_history_invariant {k b budget : ℕ} (kind : Kind) (profile : Profile k)
    (start : RepairWork k b budget) (h : History k) (qh : QueryHistory k) (P : History k → Prop)
    (hbase : P h) (hpush : ∀ H e, P H → P (H.push e)) (t : ℕ) :
    P (repairTrace kind profile start h qh t).history := by
  induction t with
  | zero => exact hbase
  | succ t ih =>
    let pre := repairTrace kind profile start h qh t
    change P (match pre.work.action kind with
      | .inl _ => pre
      | .inr request => ⟨pre.work.respond kind (runEval profile request), _, _, _⟩).history
    cases ha : pre.work.action kind with
    | inl _ => simpa only [ha] using ih
    | inr q => simpa only [ha] using hpush pre.history (.inl (q, runEval profile q)) ih

/-- The joined goods controller makes the same paid repair evaluations as
the isolated measured repair stage. -/
theorem goodsObservation_replay_repairs {k : ℕ} (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (m entry budget : ℕ) (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (h : History k) (qh : QueryHistory k) (d t : ℕ)
    (hentry : (goodsRepairStart γ a m entry budget h).1 = h.1)
    (hgood : GridStage.GoodRaw (observedGridCuts m entry h)) :
    let initial := (goodsRepairStart γ a m entry budget h).2
    let out := repairTrace .cake profile initial h qh t
    (goodsObservation hk p c γ a m entry budget).runFrom profile policy seed
      (.running h qh d) out.paid = .running out.history out.transcript d ∧
    goodsRepairSnapshot γ a m entry budget out.history = (h.1, out.work) ∧
    goodsRepairStart γ a m entry budget out.history = goodsRepairStart γ a m entry budget h ∧
    observedGridCuts m entry out.history = observedGridCuts m entry h := by
  dsimp only
  let initial := (goodsRepairStart γ a m entry budget h).2
  let prog := goodsObservation hk p c γ a m entry budget
  let keep (H : History k) : Prop :=
    h.1 ≤ H.1 ∧ goodsRepairStart γ a m entry budget H = (h.1, initial) ∧
      observedGridCuts m entry H = observedGridCuts m entry h
  have hbase : keep h := ⟨le_rfl, Prod.ext hentry rfl, rfl⟩
  have hpush (H : History k) (e : Event k) (hp : keep H) : keep (H.push e) := by
    have ht : (goodsRepairStart γ a m entry budget H).1 ≤ H.1 := by rw [hp.2.1]; exact hp.1
    have hg : entry + 3 * m ≤ H.1 := by
      change goodsListsEnd γ a m entry H + 2 * budget ≤ H.1 at ht
      unfold goodsListsEnd at ht
      omega
    exact ⟨hp.1.trans (Nat.le_succ _),
      (goodsRepairStart_push_after γ a m entry budget H e ht).trans hp.2.1,
      (observedGridCuts_push_after m entry H hg e).trans hp.2.2⟩
  have hkept (n : ℕ) : keep (repairTrace .cake profile initial h qh n).history :=
    repairTrace_history_invariant .cake profile initial h qh keep hbase hpush n
  have hsnap (n : ℕ) :
      goodsRepairSnapshot γ a m entry budget
        (repairTrace .cake profile initial h qh n).history =
        (h.1, (repairTrace .cake profile initial h qh n).work) := by
    have ht := hkept n
    have rs := repairProtocol_replays .cake profile policy seed h qh d initial
      (fun _ => frontStop) measurable_const n
    exact congrArg (Prod.mk h.1) rs.2 |> fun hr => by
      simpa only [goodsRepairSnapshot, ht.2.1] using hr
  refine ⟨?_, hsnap t, (hkept t).2.1.trans hbase.2.1.symm, (hkept t).2.2⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    let pre := repairTrace .cake profile initial h qh t
    let hs : History k := pre.history
    cases he : pre.work.action .cake with
    | inl _ =>
      change prog.runFrom profile policy seed (.running h qh d)
        (match pre.work.action .cake with | .inl _ => pre | .inr _ => _).paid =
        .running (match pre.work.action .cake with | .inl _ => pre | .inr _ => _).history
          (match pre.work.action .cake with | .inl _ => pre | .inr _ => _).transcript d
      simpa only [he] using ih
    | inr q =>
      have hb := hkept t
      have hsnap' : goodsRepairSnapshot γ a m entry budget hs = (h.1, pre.work) := hsnap t
      have htime : goodsListsEnd γ a m entry hs ≤ hs.1 := by
        have hc : (goodsRepairStart γ a m entry budget hs).1 = h.1 :=
          congrArg Prod.fst hb.2.1
        change goodsListsEnd γ a m entry hs + 2 * budget = h.1 at hc
        have hearly : h.1 ≤ hs.1 := hb.1
        exact ((Nat.le_add_right _ _).trans_eq hc).trans hearly
      have hraw : GridStage.GoodRaw (observedGridCuts m entry hs) := hb.2.2 ▸ hgood
      have hn : prog.next hs = .inl (.inl q) := by
        change goodsTrialNext hk p c γ a m entry budget hs = _
        rw [goodsTrialNext_after_lists hk p c γ a m entry budget hs htime hraw]
        have hnot : ¬hs.1 < h.1 := Nat.not_lt.mpr hb.1
        simp [goodsTrialTail, afterListsCommand, hsnap', hnot, he]
      let out : RepairTrace k (m + 1) budget :=
        ⟨pre.work.respond .cake (runEval profile q), pre.history.push (.inl (q, runEval profile q)),
          pre.transcript.push (.inl (q, runEval profile q)), pre.paid + 1⟩
      have hout : repairTrace .cake profile initial h qh (t + 1) = out := by
        change (match pre.work.action .cake with | .inl _ => pre | .inr _ => _) = out
        rw [he]
      change prog.runFrom profile policy seed (.running h qh d)
          (repairTrace .cake profile initial h qh (t + 1)).paid = _
      rw [hout]
      change prog.runFrom profile policy seed (.running h qh d) (pre.paid + 1) = _
      rw [Protocol.runFrom, ih, Protocol.advance, hn]
      rfl


private def GoodsSuggestionAnchor (k m : ℕ) := ℕ × ((Fin m → Point) × RepairData k (m + 1))

private def ReadyForGoodsSuggestions {k : ℕ} (γ a : ℝ) (m entry budget : ℕ)
    (anchor : GoodsSuggestionAnchor k m) (h : History k) : Prop :=
  goodsListsEnd γ a m entry h ≤ h.1 ∧
  GridStage.GoodRaw (observedGridCuts m entry h) ∧
  (goodsRepairStart γ a m entry budget h).1 ≤ h.1 ∧
  (goodsRepairSnapshot γ a m entry budget h).2.action .cake = .inl () ∧
  (goodsSuggestionPhase γ a m entry budget h).1 = anchor

private theorem readyForGoodsSuggestions_push {k : ℕ} (γ a : ℝ) (m entry budget : ℕ)
    (anchor : GoodsSuggestionAnchor k m) (h : History k) (e : Event k)
    (hr : ReadyForGoodsSuggestions γ a m entry budget anchor h) :
    ReadyForGoodsSuggestions γ a m entry budget anchor (h.push e) := by
  obtain ⟨hl, hg, hs, hi, hc⟩ := hr
  have hpre : entry + 3 * m ≤ h.1 := by unfold goodsListsEnd at hl; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [goodsListsEnd_push_after _ _ _ _ _ _ hl]
    exact hl.trans (Nat.le_succ _)
  · rwa [observedGridCuts_push_after _ _ _ hpre]
  · rw [goodsRepairStart_push_after _ _ _ _ _ _ _ hs]
    exact hs.trans (Nat.le_succ _)
  · rwa [goodsRepairSnapshot_push_after_handoff _ _ _ _ _ _ _ hs hi]
  · rwa [goodsSuggestionPhase_push_after_handoff _ _ _ _ _ _ _ hs hi]

private theorem goodsObservation_suggestions_next {k : ℕ} (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (m entry budget : ℕ) (anchor : GoodsSuggestionAnchor k m) (h : History k)
    (hp : ReadyForGoodsSuggestions γ a m entry budget anchor h) :
    (goodsObservation hk p c γ a m entry budget).next h =
      suggestionsNext hk .cake p c (fun _ => frontStop) (anchor, h) := by
  obtain ⟨hl, hg, hs, hi, hc⟩ := hp
  change goodsTrialNext hk p c γ a m entry budget h = _
  rw [goodsTrialNext_after_lists hk p c γ a m entry budget h hl hg]
  have hn : ¬h.1 < (goodsRepairSnapshot γ a m entry budget h).1 := Nat.not_lt.mpr hs
  have he : goodsSuggestionPhase γ a m entry budget h = (anchor, h) :=
    Prod.ext hc rfl
  simp only [goodsTrialTail, afterListsCommand, hn, ite_false, hi, Sum.elim_inl, he]
  rfl

theorem suggestionsInput_push_after_draws {k m : ℕ} (p c : Point)
    (anchor : GoodsSuggestionAnchor k m) (h : History k) (e : Event k)
    (hdraw : anchor.1 + 4 * k ≤ h.1) :
    suggestionsInput p c (anchor, h.push e) = suggestionsInput p c (anchor, h) := by
  simp [suggestionsInput, observedDrawBlock_push_after _ _ _ _ hdraw]

/-- After repair, the joined goods controller consumes the private
suggestion block and executes the exact bounded suggestion sweep. -/
theorem goodsObservation_replay_suggestions_marked {k : ℕ} (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (m entry budget : ℕ) (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ)
    (hlists : goodsListsEnd γ a m entry h ≤ h.1)
    (hgrid : GridStage.GoodRaw (observedGridCuts m entry h))
    (hsize : (goodsRepairStart γ a m entry budget h).1 ≤ h.1)
    (hdone : (goodsRepairSnapshot γ a m entry budget h).2.action .cake = .inl ())
    (hstart : (goodsSuggestionPhase γ a m entry budget h).1.1 = h.1) :
    let anchor := (goodsSuggestionPhase γ a m entry budget h).1
    let hd := fixedDrawHistory h seed d (4 * k)
    let inp := suggestionsInput p c (anchor, hd)
    let out := suggestionSeriesTrace hk .cake profile policy inp.2 inp.1 (hd, qh)
    let prog := goodsObservation hk p c γ a m entry budget
    prog.runFrom profile policy seed (.running h qh d)
      (4 * k + suggestionSeriesCost inp.2.2 inp.1) =
        .running out.1 out.2 (d + 4 * k) ∧
      out.2.1 = qh.1 + suggestionSeriesCost inp.2.2 inp.1 ∧
      out.2.1 ≤ qh.1 + 2 * k ∧ prog.next out.1 = frontStop ∧
      goodsSuggestionPhase γ a m entry budget out.1 = (anchor, out.1) := by
  dsimp only
  let anchor := (goodsSuggestionPhase γ a m entry budget h).1
  let prep : Protocol k := fixedDrawProtocol h.1 (4 * k) (fun _ => frontStop) measurable_const
  let hd := fixedDrawHistory h seed d (4 * k)
  let inp := suggestionsInput p c (anchor, hd)
  let stage := suggestionSeriesProtocol hk .cake (fun _ => frontStop) measurable_const
    inp.1 inp.2 hd.1
  let out := suggestionSeriesTrace hk .cake profile policy inp.2 inp.1 (hd, qh)
  let prog := goodsObservation hk p c γ a m entry budget
  let count := suggestionSeriesCost inp.2.2 inp.1
  let start : RunState k := .running h qh d
  let mid : RunState k := .running hd qh (d + 4 * k)
  let term : RunState k := .running out.1 out.2 (d + 4 * k)
  let P : History k → Prop := ReadyForGoodsSuggestions γ a m entry budget anchor
  have hP : P h := ⟨hlists, hgrid, hsize, hdone, rfl⟩
  have hpush : ∀ H e, P H → P (H.push e) :=
    readyForGoodsSuggestions_push γ a m entry budget anchor
  have hpref (t : ℕ) (hw : t ≤ 4 * k) :
      prep.runFrom profile policy seed start t =
        .running (fixedDrawHistory h seed d t) qh (d + t) :=
    fixedDrawProtocol_replays (4 * k) (fun _ => frontStop) measurable_const
      profile policy seed h qh d t hw
  have hphase : prog.runFrom profile policy seed start (4 * k) = mid := by
    rw [runFrom_eq_of_next_eq profile policy seed prog prep start (4 * k)]
    · exact hpref _ le_rfl
    · intro t ht H Q dx he
      have hρ := trialRunFrom_history_invariant prep profile policy seed P h qh d
        hP hpush t H Q dx he
      have heq := hpref t ht.le
      rw [he] at heq
      have hhist : H = fixedDrawHistory h seed d t := (RunState.running.inj heq).1
      have ht' : H.1 < h.1 + 4 * k := by
        rw [hhist, fixedDrawHistory_length]
        omega
      have hbefore : H.1 < anchor.1 + 4 * k := by rw [show anchor.1 = h.1 from hstart]; exact ht'
      rw [goodsObservation_suggestions_next hk p c γ a m entry budget anchor H hρ]
      simp [suggestionsNext, hbefore, prep, fixedDrawProtocol, fixedDrawNext, ht']
  have hD : P hd := trialRunFrom_history_invariant prep profile policy seed P h qh d
    hP hpush _ _ _ _ (hpref _ le_rfl)
  have hlen : hd.1 = anchor.1 + 4 * k := by
    change (fixedDrawHistory h seed d (4 * k)).1 = anchor.1 + 4 * k
    rw [fixedDrawHistory_length, show anchor.1 = h.1 from hstart]
  let Q (H : History k) : Prop :=
    P H ∧ anchor.1 + 4 * k ≤ H.1 ∧ suggestionsInput p c (anchor, H) = inp
  have hQ : Q hd := ⟨hD, hlen.ge, rfl⟩
  have hQpush (H : History k) (e : Event k) (hw : Q H) : Q (H.push e) :=
    ⟨hpush H e hw.1, hw.2.1.trans (Nat.le_succ _),
      (suggestionsInput_push_after_draws p c anchor H e hw.2.1).trans hw.2.2⟩
  have hnext (H : History k) (hw : Q H) : prog.next H = stage.next H := by
    have hn : ¬H.1 < anchor.1 + 4 * k := not_lt.mpr hw.2.1
    rw [goodsObservation_suggestions_next hk p c γ a m entry budget anchor H hw.1]
    simp [suggestionsNext, hn, hw.2.2, stage, suggestionSeriesProtocol, hlen]
  have hr := suggestionSeriesProtocol_replays hk .cake inp.2 inp.1 profile policy seed
    hd qh (d + 4 * k) (fun _ => frontStop) measurable_const
  have ht : stage.runFrom profile policy seed mid count = term := hr.1
  have hcost : out.2.1 = qh.1 + count := hr.2.2.1
  have hc : count ≤ 2 * k := by
    exact (suggestionSeriesCost_le inp.2.2 inp.1).trans
      (Nat.mul_le_mul_left _ anchor.2.2.unlistedRoster_length_le)
  have hfinish (H : History k) (hw : Q H) : prog.next H = stage.next H := hnext H hw
  change prog.runFrom profile policy seed start (4 * k + count) = term ∧
    out.2.1 = qh.1 + count ∧ out.2.1 ≤ qh.1 + 2 * k ∧ prog.next out.1 = frontStop ∧
      goodsSuggestionPhase γ a m entry budget out.1 = (anchor, out.1)
  have hterminal : Q out.1 :=
    trialRunFrom_history_invariant stage profile policy seed Q hd qh
      (d + 4 * k) hQ hQpush count out.1 out.2 (d + 4 * k) ht
  refine ⟨?_, hcost, by omega, (hfinish out.1 hterminal).trans hr.2.2.2,
    Prod.ext hterminal.1.2.2.2.2 rfl⟩
  · rw [trialRunFrom_add, hphase, runFrom_eq_of_next_eq profile policy seed prog stage mid count]
    · exact ht
    · intro l _ H QH dx he
      exact hfinish H (trialRunFrom_history_invariant stage profile policy seed Q hd qh
        (d + 4 * k) hQ hQpush l H QH dx he)

/-- After repair, the joined goods controller consumes the private
suggestion block and executes the exact bounded suggestion sweep. -/
theorem goodsObservation_replay_suggestions {k : ℕ} (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (m entry budget : ℕ) (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ)
    (hlists : goodsListsEnd γ a m entry h ≤ h.1)
    (hgrid : GridStage.GoodRaw (observedGridCuts m entry h))
    (hsize : (goodsRepairStart γ a m entry budget h).1 ≤ h.1)
    (hdone : (goodsRepairSnapshot γ a m entry budget h).2.action .cake = .inl ())
    (hstart : (goodsSuggestionPhase γ a m entry budget h).1.1 = h.1) :
    let anchor := (goodsSuggestionPhase γ a m entry budget h).1
    let hd := fixedDrawHistory h seed d (4 * k)
    let inp := suggestionsInput p c (anchor, hd)
    let out := suggestionSeriesTrace hk .cake profile policy inp.2 inp.1 (hd, qh)
    let prog := goodsObservation hk p c γ a m entry budget
    prog.runFrom profile policy seed (.running h qh d)
      (4 * k + suggestionSeriesCost inp.2.2 inp.1) =
        .running out.1 out.2 (d + 4 * k) ∧
      out.2.1 = qh.1 + suggestionSeriesCost inp.2.2 inp.1 ∧
      out.2.1 ≤ qh.1 + 2 * k ∧ prog.next out.1 = frontStop := by
  dsimp only
  have hmark := goodsObservation_replay_suggestions_marked hk p c γ a m entry budget profile
    policy seed h qh d hlists hgrid hsize hdone hstart
  exact ⟨hmark.1, hmark.2.1, hmark.2.2.1, hmark.2.2.2.1⟩


def goodsObservationSteps (k m budget : ℕ) : ℕ :=
  3 * m + (1 + (m + 1)) + k + 2 * budget + budget + 4 * k + 2 * k + 1

def goodsObservationQueryCap (k m budget : ℕ) : ℕ :=
  m + (m + 1) + k + budget + 2 * k

private theorem runFrom_returned {k : ℕ} (p : Protocol k) (v : Profile k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (D : Division k) (q t : ℕ) :
    p.runFrom v policy seed (.returned h D q) t = .returned h D q := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Protocol.runFrom, ih]; rfl

/-- The reached physical states at the two entries where the goods probability
proof conditions on a fresh private block. -/
structure GoodsReached (k m : ℕ) where
  initial : RepairData k (m + 1)
  repaired : RepairData k (m + 1)
  listedAt : History k × QueryHistory k
  readyAt : History k × QueryHistory k
  listTime : ℕ
  readyTime : ℕ

/-- Agreement of both reached states and the actual terminal decoder with the
manuscript's table, list sizes, and supplied-block repair and suggestion traces. -/
def GoodsReached.Valid {k m : ℕ} (E : GoodsReached k m) (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (budget : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (cursor : ℕ)
    (hf : History k) : Prop :=
  let prog := goodsObservation hk p c γ a m h.1 budget
  let grid := GridStage.trace hk policy h qh m (GridStage.rankBlock seed cursor m)
  let raw := grid.raw
  let G := GridCells.grid raw
  let M := gridMassTable profile raw hn
  let r := referenceAgent hk (seed (cursor + 2 * m))
  let d := cursor + 2 * m + 1
  let offset := d + 2 * budget
  let anchor := (E.readyAt.1.1, raw, E.repaired)
  let pre := fixedDrawHistory E.readyAt.1 seed offset (4 * k)
  let input := suggestionsInput p c (anchor, pre)
  let out := suggestionSeriesTrace hk .cake profile policy input.2 input.1 (pre, E.readyAt.2)
  observedGridCuts m h.1 hf = raw ∧
    (∀ t, G t ≠ 0 → G t ≠ 1 → hf.HasCut (G t)) ∧
    prog.runFrom profile policy seed (.running h qh cursor) E.listTime =
      .running E.listedAt.1 E.listedAt.2 d ∧
    prog.runFrom profile policy seed (.running h qh cursor) E.readyTime =
      .running E.readyAt.1 E.readyAt.2 offset ∧
    E.initial = observedGoodsData γ a m h.1 E.listedAt.1 ∧
    E.initial.state.Valid ∧ RepairStage.Agrees E.initial.state M r ∧
    E.repaired.state.Valid ∧ RepairStage.Agrees E.repaired.state M r ∧
    (∀ j, (E.initial.1 j).card = goodsListSize γ a (M.mass r) j ∧
      (E.repaired.1 j).card = (E.initial.1 j).card) ∧
    E.repaired.state = repairIdeal .cake profile G (GridStage.rankBlock seed d budget)
      E.initial.state budget ∧
    hf = out.1 ∧ goodsSuggestionPhase γ a m h.1 budget hf = (anchor, hf) ∧
    E.listTime = 3 * m + ((1 + (m + 1)) + ∑ j, goodsListSize γ a (M.mass r) j) ∧
    prog.next E.readyAt.1 = .inr (.inl ())

set_option maxHeartbeats 900000 in
-- The physical grid, repair, and suggestion witnesses share two reached histories.
/-- Every goods tape returns within the bounded observation horizon. Even
a degenerate grid makes all its paid cuts before returning. -/
theorem goodsObservation_bounded_return_stages {k : ℕ} (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (m budget : ℕ) (hm : 0 < m)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (hfit : ∀ z : Fin (m + 1) → ℝ, (∀ j, 0 ≤ z j) → (∑ j, z j) = 1 →
      (∑ j, goodsListSize γ a z j) ≤ k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ) :
    let prog := goodsObservation hk p c γ a m h.1 budget
    ∃ hf q,
      prog.runFrom profile policy seed (.running h qh d) (goodsObservationSteps k m budget) =
        .returned hf ⟨0, Fin.elim0⟩ q ∧
      qh.1 < q ∧ q ≤ qh.1 + goodsObservationQueryCap k m budget ∧
      observedGridCuts m h.1 hf = (GridStage.trace hk policy h qh m (GridStage.rankBlock seed d m)).raw ∧
      (GridStage.GoodRaw (GridStage.trace hk policy h qh m (GridStage.rankBlock seed d m)).raw →
        ∃ E : GoodsReached k m, E.Valid hk p c γ a budget profile hn policy seed h qh d hf) := by
  dsimp only
  let entry := h.1
  let prog := goodsObservation hk p c γ a m entry budget
  let tail := goodsTrialTail hk p c γ a m entry budget
  have hargs : Measurable (fun H : History k => ((a, entry), H)) :=
    measurable_const.prodMk measurable_id
  have htail : Measurable tail := (measurable_goodsTrialTail hk p c γ m budget).comp hargs
  let f := goodsNext γ a m entry tail
  have hf : Measurable f := measurable_goodsNext γ a m entry tail htail
  have hp : prog = frontProtocol hk m entry f hf := rfl
  let initial : RunState k := .running h qh d
  let grid := GridStage.trace hk policy h qh m (GridStage.rankBlock seed d m)
  let gtime := 3 * m
  let dg := d + 2 * m
  have hgrid_run : prog.runFrom profile policy seed initial gtime =
      .running grid.history grid.transcript dg := by
    rw [hp]
    exact frontProtocol_replay_grid hk m f hf profile policy seed h qh d
  obtain ⟨hgq, hgh⟩ := GridStage.trace_counts hk policy h qh m (GridStage.rankBlock seed d m)
  change grid.transcript.1 = qh.1 + m at hgq
  change grid.history.1 = h.1 + 3 * m at hgh
  let maxT := goodsObservationSteps k m budget
  have finish (t : ℕ) (ht : t ≤ maxT) (hf : History k) (q : ℕ)
      (hr : prog.runFrom profile policy seed initial t = .returned hf ⟨0, Fin.elim0⟩ q) :
      prog.runFrom profile policy seed initial maxT = .returned hf ⟨0, Fin.elim0⟩ q := by
    have splitTime : maxT = t + (maxT - t) := by omega
    nth_rewrite 1 [splitTime]
    rw [trialRunFrom_add, hr, runFrom_returned]
  by_cases hgood : GridStage.GoodRaw (observedGridCuts m entry grid.history)
  · let raw := observedGridCuts m entry grid.history
    let req := referenceRequests (GridCells.grid raw) hk (seed dg)
    let start := referenceStart (grid.history, grid.transcript) (seed dg)
    let ref := evalBlock profile req start (m + 1)
    let rt := 1 + (m + 1)
    have href := frontProtocol_replay_reference hk m entry f hf profile policy seed
      grid.history grid.transcript dg hgh hgood
    have href_run : prog.runFrom profile policy seed (.running grid.history grid.transcript dg) rt =
        .running ref.1 ref.2 (dg + 1) := hp.symm ▸ href.1
    have href_counts := evalBlock_counts profile req start (m + 1) le_rfl
    have refLen : ref.1.1 = entry + 3 * m + 1 + (m + 1) := by
      simpa [ref, start, referenceStart, hgh, entry, History.push] using href_counts.1
    have refQLen : ref.2.1 = qh.1 + m + (m + 1) := by
      simpa [ref, start, referenceStart, hgq] using href_counts.2
    have refGrid : observedGridCuts m entry ref.1 = raw :=
      (referenceBlock_preserves_grid hk m entry profile grid.history grid.transcript
        hgh (seed dg) (m + 1) le_rfl).1
    have refGood : GridStage.GoodRaw (observedGridCuts m entry ref.1) := refGrid.symm ▸ hgood
    let z := observedReferenceMass m entry ref.1
    let agent := referenceAgent hk (seed dg)
    let M := gridMassTable profile raw hn
    have hz (j : Fin (m + 1)) : z j = M.mass agent j :=
      (href.2 j).trans (gridMassTable_eval profile raw hn agent j)
    have hrow : z = M.mass agent := funext hz
    let lcount := ∑ j, goodsListSize γ a z j
    have hlist_cap : lcount ≤ k := hfit z (by rw [hrow]; exact M.nonneg agent)
      (by rw [hrow]; exact M.row_total agent)
    obtain ⟨listReq, hcert, hlists⟩ := frontProtocol_replay_goods hk γ a m entry tail htail profile
      policy seed ref (dg + 1) refLen refGood hlist_cap
    let listed := evalBlock profile listReq ref lcount
    have hlists_run :
        prog.runFrom profile policy seed (.running ref.1 ref.2 (dg + 1)) lcount =
        .running listed.1 listed.2 (dg + 1) := hp.symm ▸ hlists _ le_rfl
    have hlist_count := evalBlock_counts profile listReq ref lcount le_rfl
    have hlist_push := goodsBlock_preserves_front m entry profile ref refLen.ge listReq lcount le_rfl
    have hlist_grid : GridStage.GoodRaw (observedGridCuts m entry listed.1) :=
      hlist_push.1.symm ▸ refGood
    have hlistEnd : goodsListsEnd γ a m entry listed.1 = listed.1.1 := by
      rw [goodsListsEnd, hlist_push.2, hlist_count.1, refLen]
    let pre := fixedDrawHistory listed.1 seed (dg + 1) (2 * budget)
    let dp := dg + 1 + 2 * budget
    have hdraw_run : prog.runFrom profile policy seed (.running listed.1 listed.2 (dg + 1))
        (2 * budget) = .running pre listed.2 dp :=
      goodsObservation_replay_repair_draws hk p c γ a m entry budget profile policy seed
        listed.1 listed.2 (dg + 1) (2 * budget) hlistEnd hlist_grid le_rfl
    have hpre_grid : GridStage.GoodRaw (observedGridCuts m entry pre) :=
      (fixedDrawHistory_goods_prefix γ a m entry listed.1 seed (dg + 1)
        (2 * budget) hlistEnd.le).2.1.symm ▸ hlist_grid
    have hwork := goodsRepairStart_replayed γ a m entry budget listed.1 seed (dg + 1) hlistEnd
    have hStart : (goodsRepairStart γ a m entry budget pre).1 = pre.1 := by
      rw [hwork, fixedDrawHistory_length]
    let startWork := (goodsRepairStart γ a m entry budget pre).2
    have hzero : startWork.1 = 0 := congrArg (fun z => z.2.1) hwork
    let repaired := repairTrace .cake profile startWork pre listed.2 budget
    have hrp := goodsObservation_replay_repairs hk p c γ a m entry budget profile policy seed
      pre listed.2 dp budget hStart hpre_grid
    have hcounts := repairTrace_counts .cake profile startWork pre listed.2 budget
    have hrep_grid : GridStage.GoodRaw (observedGridCuts m entry repaired.history) :=
      hrp.2.2.2.symm ▸ hpre_grid
    have hAnchor : (goodsRepairStart γ a m entry budget repaired.history).1 ≤ repaired.history.1 := by
      have ht : (goodsRepairStart γ a m entry budget repaired.history).1 = pre.1 :=
        (congrArg Prod.fst hrp.2.2.1).trans hStart
      rw [ht]
      exact (Nat.le_add_right _ _).trans_eq hcounts.2.1.symm
    have hListsReady : goodsListsEnd γ a m entry repaired.history ≤ repaired.history.1 :=
      (Nat.le_add_right _ _).trans hAnchor
    have hNoOffer : (goodsRepairSnapshot γ a m entry budget repaired.history).2.action .cake =
        .inl () := by
      rw [hrp.2.1]
      exact repairTrace_handoff .cake profile startWork pre listed.2
    have hReady : (goodsSuggestionPhase γ a m entry budget repaired.history).1.1 = repaired.history.1 := by
      unfold goodsSuggestionPhase
      rw [hrp.2.1]
      change pre.1 + repaired.work.1 = repaired.history.1
      rw [hcounts.2.2.2.1, hzero, Nat.zero_add, hcounts.2.1]
    let anc := (goodsSuggestionPhase γ a m entry budget repaired.history).1
    let sdraw := fixedDrawHistory repaired.history seed dp (4 * k)
    let inp := suggestionsInput p c (anc, sdraw)
    let out := suggestionSeriesTrace hk .cake profile policy inp.2 inp.1 (sdraw, repaired.transcript)
    let stime := 4 * k + suggestionSeriesCost inp.2.2 inp.1
    have hsug := goodsObservation_replay_suggestions hk p c γ a m entry budget profile policy seed
      repaired.history repaired.transcript dp hListsReady hrep_grid hAnchor hNoOffer hReady
    have finalRun : prog.runFrom profile policy seed initial
        (gtime + (rt + (lcount + (2 * budget + (repaired.paid + (stime + 1)))))) =
        .returned out.1 ⟨0, Fin.elim0⟩ out.2.1 := by
      rw [trialRunFrom_add, hgrid_run, trialRunFrom_add, href_run, trialRunFrom_add, hlists_run,
        trialRunFrom_add, hdraw_run, trialRunFrom_add, hrp.1]
      change prog.runFrom profile policy seed (.running repaired.history repaired.transcript dp)
        (stime + 1) = _
      rw [Protocol.runFrom, hsug.1, Protocol.advance, hsug.2.2.2]
      rfl
    have hsug_cap : suggestionSeriesCost inp.2.2 inp.1 ≤ 2 * k :=
      (suggestionSeriesCost_le inp.2.2 inp.1).trans
        (Nat.mul_le_mul_left _ anc.2.2.unlistedRoster_length_le)
    have maxCount : gtime + (rt + (lcount + (2 * budget + (repaired.paid + (stime + 1))))) ≤
        maxT := by
      have hpc : repaired.paid ≤ budget := hcounts.1
      simp only [gtime, rt, maxT, stime, goodsObservationSteps]
      omega
    have hlisted : listed.2.1 = ref.2.1 + lcount := hlist_count.2
    have hpaid : repaired.transcript.1 = listed.2.1 + repaired.paid := hcounts.2.2.1
    have hq : out.2.1 = repaired.transcript.1 + suggestionSeriesCost inp.2.2 inp.1 := hsug.2.1
    have hpc : repaired.paid ≤ budget := hcounts.1
    have hraw : raw = grid.raw := observedGridCuts_trace hk policy h qh m _
    have hsRaw : GridStage.GoodRaw grid.raw := hraw ▸ hgood
    have hlistRaw : observedGridCuts m entry listed.1 = raw := hlist_push.1.trans refGrid
    have hpreRaw : observedGridCuts m entry pre = raw :=
      ((fixedDrawHistory_goods_prefix γ a m entry listed.1 seed (dg + 1)
        (2 * budget) hlistEnd.le).2.1).trans hlistRaw
    have hrepRaw : observedGridCuts m entry repaired.history = raw := hrp.2.2.2.trans hpreRaw
    have hrowListed : observedReferenceMass m entry listed.1 = z := hlist_push.2
    let S₀ := observedGoodsData γ a m entry listed.1
    let G := GridCells.grid raw
    have hwork' : startWork = (0, G, GridStage.rankBlock seed (dg + 1) budget, S₀) := by
      have hh := congrArg Prod.snd hwork
      change startWork = (0, GridCells.grid (observedGridCuts m entry listed.1), _, S₀) at hh
      rwa [hlistRaw] at hh
    have hM (j : Fin (m + 1)) (i : Agent k) : runEval profile (Grid.request G i j) = M.mass i j :=
      gridMassTable_eval profile raw hn i j
    have hc := goodsDataWith_from_block profile (GridCells.grid (observedGridCuts m entry ref.1))
      M agent (goodsListSize γ a z) hlist_cap ref listReq hcert (by rw [refGrid]; exact hM)
    have hS₀ : S₀ = goodsDataWith (goodsListSize γ a z) (M.mass agent) ref.1.1 listed.1 := by
      unfold S₀ observedGoodsData
      simp only [hrowListed, refLen, hrow]
    have hS₀' : S₀.state = RepairStage.project M (goodsList (goodsListSize γ a z) hlist_cap) agent :=
      (congrArg RepairData.state hS₀).trans hc.1
    have hvalid₀ : S₀.state.Valid := by
      rw [hS₀']
      refine ⟨fun j => Finset.card_pos.mp ?_, fun j l hne => goodsList_pairwise _ _ hne⟩
      change 0 < (goodsList (goodsListSize γ a z) hlist_cap j).card
      rw [goodsList_card]
      exact goodsListSize_pos ..
    have hagree₀ : RepairStage.Agrees S₀.state M agent := by
      rw [hS₀']
      exact RepairStage.project_agrees ..
    have hrec₀ : S₀.Recorded G ref.1.1 listed.1 := by
      rw [hS₀]
      simpa only [refGrid] using hc.2
    have hrecPre : S₀.Recorded G ref.1.1 pre := by
      change S₀.Recorded G ref.1.1 (fixedDrawHistory listed.1 seed (dg + 1) (2 * budget))
      induction (2 * budget) with
      | zero => exact hrec₀
      | succ n ih => exact RepairData.recorded_push ih _
    have hpreLen : ref.1.1 ≤ pre.1 := by
      rw [fixedDrawHistory_length, hlist_count.1]
      omega
    have hvalid := repairTrace_preserves .cake profile M agent startWork pre listed.2 ref.1.1
      hpreLen (by rw [hwork']; exact hM) (by rw [hwork']; exact hvalid₀)
      (by rw [hwork']; exact hagree₀) (by rw [hwork']; exact hrecPre) budget
    let S := repaired.work.2.2.2
    have hcards (j : Fin (m + 1)) : (S₀.1 j).card = goodsListSize γ a (M.mass agent) j ∧
        (S.1 j).card = (S₀.1 j).card := by
      refine ⟨?_, ?_⟩
      · change (S₀.state.lists j).card = _
        rw [hS₀']
        simp only [RepairStage.project, goodsList_card, hrow]
      · exact (hvalid.2.2.2 j).trans
          (congrArg (fun q : RepairWork k (m + 1) budget => (q.2.2.2.1 j).card) hwork')
    have hrepairIdeal : S.state = repairIdeal .cake profile G
        (GridStage.rankBlock seed (dg + 1) budget) S₀.state budget := by
      change (repairTrace .cake profile startWork pre listed.2 budget).work.2.2.2.state = _
      rw [hwork']
      exact repairTrace_eq_ideal .cake profile G _ S₀ pre listed.2 budget le_rfl
    have hmark := goodsObservation_replay_suggestions_marked hk p c γ a m entry budget profile
      policy seed repaired.history repaired.transcript dp hListsReady hrep_grid hAnchor hNoOffer hReady
    have hAnc : anc = (repaired.history.1, raw, S) := by
      unfold anc goodsSuggestionPhase
      rw [hrp.2.1, hrepRaw]
      change (pre.1 + repaired.work.1, raw, S) = _
      rw [hcounts.2.2.2.1, hzero, Nat.zero_add, hcounts.2.1]
    have hfPhase : goodsSuggestionPhase γ a m entry budget out.1 =
        ((repaired.history.1, raw, S), out.1) := hAnc ▸ hmark.2.2.2.2
    have hfRaw : observedGridCuts m entry out.1 = raw :=
      congrArg (fun z : SuggestionPhaseInput k m => z.1.2.1) hfPhase
    let lt := gtime + (rt + lcount)
    let pt := gtime + (rt + (lcount + (2 * budget + repaired.paid)))
    have hlr : prog.runFrom profile policy seed initial lt = .running listed.1 listed.2 (dg + 1) := by
      rw [show lt = gtime + (rt + lcount) from rfl, trialRunFrom_add, hgrid_run, trialRunFrom_add,
        href_run, hlists_run]
    have hpr : prog.runFrom profile policy seed initial pt = .running repaired.history repaired.transcript dp := by
      rw [show pt = gtime + (rt + (lcount + (2 * budget + repaired.paid))) from rfl,
        trialRunFrom_add, hgrid_run, trialRunFrom_add, href_run, trialRunFrom_add, hlists_run,
        trialRunFrom_add, hdraw_run, hrp.1]
    have hsf : prog.runFrom profile policy seed (.running grid.history grid.transcript dg)
        (rt + (lcount + (2 * budget + (repaired.paid + stime)))) =
        .running out.1 out.2 (dp + 4 * k) := by
      rw [trialRunFrom_add, href_run, trialRunFrom_add, hlists_run, trialRunFrom_add, hdraw_run,
        trialRunFrom_add, hrp.1, hsug.1]
    have hcuts (t : Fin (m + 2)) (h0 : G t ≠ 0) (h1 : G t ≠ 1) : out.1.HasCut (G t) := by
      have ht0 : t.val ≠ 0 := by
        intro ht
        have he : t = 0 := Fin.ext ht
        exact h0 (he ▸ GridCells.grid_zero raw)
      have ht1 : t.val ≠ m + 1 := by
        intro ht
        have he : t = Fin.last (m + 1) := Fin.ext ht
        exact h1 (he ▸ GridCells.grid_last raw)
      let j := (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin m)
      have ht : j.succ.castSucc = t := by ext; change t.val - 1 + 1 = t.val; omega
      have hcut : grid.history.HasCut (G t) := by
        rw [← ht]
        change grid.history.HasCut (GridCells.grid raw j.succ.castSucc)
        rw [hraw]
        exact GridStage.trace_grid_fromCuts hk policy h qh _ j
      exact trialRunFrom_history_invariant prog profile policy seed (fun H => H.HasCut (G t))
        grid.history grid.transcript dg hcut (fun H ev hH => by
          obtain ⟨i,q,hi⟩ := hH
          exact ⟨i.succ,q, by simpa [History.push] using hi⟩) _ _ _ _ hsf
    have hReturn := finish _ maxCount out.1 out.2.1 finalRun
    have hBound : out.2.1 ≤ qh.1 + goodsObservationQueryCap k m budget := by
      unfold goodsObservationQueryCap
      omega
    have hlistTime : lt = 3 * m + ((1 + (m + 1)) + ∑ j, goodsListSize γ a (M.mass agent) j) := by
      dsimp only [lt, gtime, rt, lcount]
      rw [hrow]
    have hnext : prog.next repaired.history = .inr (.inl ()) := by
      have hphase := goodsObservation_suggestions_next hk p c γ a m entry budget anc
        repaired.history ⟨hListsReady, hrep_grid, hAnchor, hNoOffer, rfl⟩
      rw [hphase]
      have hdraw : repaired.history.1 < anc.1 + 4 * k := by rw [hReady]; omega
      simp only [suggestionsNext, hdraw, ite_true]
    refine ⟨out.1, out.2.1, hReturn, by omega, hBound, hfRaw.trans hraw, ?_⟩
    intro _
    let E : GoodsReached k m := ⟨S₀,S,listed,(repaired.history,repaired.transcript),lt,pt⟩
    refine ⟨E, ?_⟩
    unfold GoodsReached.Valid
    dsimp only
    rw [← hraw]
    exact ⟨hfRaw, hcuts, hlr, hpr, rfl, hvalid₀, hagree₀, hvalid.1, hvalid.2.1, hcards,
      hrepairIdeal,
      by rw [← hAnc], hfPhase, hlistTime, hnext⟩
  · have hstop : prog.next grid.history = frontStop := by
      show goodsTrialNext hk p c γ a m entry budget grid.history = frontStop
      simp [goodsTrialNext, frontAction_after_grid hk m entry grid.history hgh, hgood]
    have hf : prog.runFrom profile policy seed initial (gtime + 1) =
        .returned grid.history ⟨0, Fin.elim0⟩ grid.transcript.1 := by
      rw [Protocol.runFrom, hgrid_run, Protocol.advance, hstop]
      rfl
    have htm : gtime + 1 ≤ maxT := by dsimp [gtime, maxT, goodsObservationSteps]; omega
    refine ⟨grid.history, grid.transcript.1, finish _ htm grid.history grid.transcript.1 hf,
      by omega, by unfold goodsObservationQueryCap; omega,
      observedGridCuts_trace hk policy h qh m _, ?_⟩
    intro hg
    exact (hgood ((observedGridCuts_trace hk policy h qh m _).symm ▸ hg)).elim

/-- Every goods tape returns within the bounded observation horizon. Even
a degenerate grid makes all its paid cuts before returning. -/
theorem goodsObservation_bounded_return {k : ℕ} (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (m budget : ℕ) (hm : 0 < m)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (hfit : ∀ z : Fin (m + 1) → ℝ, (∀ j, 0 ≤ z j) → (∑ j, z j) = 1 →
      (∑ j, goodsListSize γ a z j) ≤ k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ) :
    let prog := goodsObservation hk p c γ a m h.1 budget
    ∃ hf q,
      prog.runFrom profile policy seed (.running h qh d) (goodsObservationSteps k m budget) =
        .returned hf ⟨0, Fin.elim0⟩ q ∧
      qh.1 < q ∧ q ≤ qh.1 + goodsObservationQueryCap k m budget := by
  dsimp only
  obtain ⟨hf, q, hret, hpos, hbound, _, _⟩ := goodsObservation_bounded_return_stages
    hk p c γ a m budget hm profile hn hfit policy seed h qh d
  exact ⟨hf,q,hret,hpos,hbound⟩

/-- Local legality of a command in the physical Robertson–Webb model. -/
def CommandLegal {k : ℕ} (profile : Profile k) : Step k → Prop
  | .inl (.inl q) => q.2.1 ≤ q.2.2
  | .inl (.inr q) => q.Feasible profile
  | .inr _ => True

private theorem suggestionNext_legal {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (input : SuggestionInput k m) (hg : GridStage.GoodRaw input.1) (entry : ℕ)
    (later : History k → Step k) (hlater : ∀ h, CommandLegal profile (later h)) (h : History k) :
    CommandLegal profile (suggestionNext hk kind input entry later h) := by
  rcases input with ⟨x, i, c⟩
  simp only [suggestionNext]
  split_ifs
  · exact SuggestionStage.cutRequest_feasible hk kind i profile hn _
  · exact SuggestionStage.evalRequest_ordered x hg i _
  · exact hlater h
  · exact SuggestionStage.evalRequest_ordered x hg i _
  · exact hlater h
  · exact hlater h

private theorem suggestionSeriesNext_legal {k m : ℕ} (hk : 0 < k) (kind : Kind)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (input : SuggestionSeriesInput k m) (hg : GridStage.GoodRaw input.1) (entry : ℕ)
    (later : History k → Step k) (hlater : ∀ h, CommandLegal profile (later h))
    (roster : List (Agent k)) (h : History k) :
    CommandLegal profile (suggestionSeriesNext hk kind later roster input entry h) := by
  induction roster generalizing entry with
  | nil => exact hlater h
  | cons i is ih =>
    simp only [suggestionSeriesNext]
    split_ifs
    · exact suggestionNext_legal hk kind profile hn _ hg entry later hlater h
    · exact ih _

private theorem suggestionsNext_legal {k m : ℕ} (hk : 0 < k) (kind : Kind) (p c : Point)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (z : SuggestionPhaseInput k m)
    (hg : GridStage.GoodRaw z.1.2.1) (later : History k → Step k)
    (hlater : ∀ h, CommandLegal profile (later h)) :
    CommandLegal profile (suggestionsNext hk kind p c later z) := by
  simp only [suggestionsNext]
  split_ifs
  · trivial
  · exact suggestionSeriesNext_legal hk kind profile hn _ hg _ later hlater _ _

private theorem frontAction_legal {k : ℕ} (hk : 0 < k) (m entry : ℕ)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (h : History k) :
    (frontAction hk m entry h).elim (fun _ => GridStage.GoodRaw (observedGridCuts m entry h))
      (CommandLegal profile) := by
  unfold frontAction frontActionAt
  split_ifs with hs hc hg he hj
  · exact GridStage.request_feasible hk _ profile hn
  · trivial
  · trivial
  · exact Grid.request_legal (sampledGrid_valid _ hg) _ _
  · exact hg
  · trivial

private theorem goodsAction_legal {k : ℕ} (γ a : ℝ) (m entry : ℕ) (h : History k)
    (hg : GridStage.GoodRaw (observedGridCuts m entry h)) :
    (goodsAction γ a m entry h).elim (fun _ => True) (fun q => q.2.1 ≤ q.2.2) := by
  let sz := goodsListSize γ a (observedReferenceMass m entry h)
  let index := h.1 - (entry + 3 * m + 1 + (m + 1))
  let x := observedGridCuts m entry h
  change (goodsActionAt (GridCells.grid x) sz index).elim _ _
  unfold goodsActionAt
  split_ifs with hi
  · cases he : goodsCellAt sz index with
    | inl _ => trivial
    | inr j => exact Grid.request_legal (sampledGrid_valid x hg) ⟨index, hi⟩ j
  · trivial

private theorem repairStep_keepsGrid {k b budget : ℕ} (kind : Kind) (s : RepairWork k b budget)
    (e : Event k) :
    (repairStep kind (s, e)).2.1 = s.2.1 := by
  cases e with
  | inr ev => rfl
  | inl ev =>
    show (s.respond kind ev.2).2.1 = _
    unfold RepairWork.respond
    cases he : s.offer kind <;> rfl

private theorem repairScan_keepsGrid {k b budget : ℕ} (kind : Kind) (base : ℕ)
    (s : RepairWork k b budget) (h : History k) :
    (Calls.scan (repairStep kind) base s h).2.1 = s.2.1 := by
  rcases h with ⟨n, events⟩
  induction n with
  | zero =>
    rw [Calls.scan_of_le _ _ _ _ (Nat.zero_le _)]
  | succ n ih =>
    by_cases hn : base ≤ n
    · let q : History k := ⟨n, Fin.tail events⟩
      have he : q.push (events 0) = ⟨n + 1, events⟩ := by
        change (⟨n + 1, Fin.cons (events 0) (Fin.tail events)⟩ : History k) = _
        rw [Fin.cons_self_tail]
      rw [← he, Calls.scan_push _ _ _ _ _ hn, repairStep_keepsGrid, ih]
    · rw [Calls.scan_of_le _ _ _ _ (by change n + 1 ≤ base; omega)]

private theorem goodsTrialTail_legal {k : ℕ} (hk : 0 < k) (p c : Point) (γ a : ℝ)
    (m entry budget : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (h : History k) (hg : GridStage.GoodRaw (observedGridCuts m entry h)) :
    CommandLegal profile (goodsTrialTail hk p c γ a m entry budget h) := by
  let s := (goodsRepairSnapshot γ a m entry budget h).2
  have hsame : s.2.1 = GridCells.grid (observedGridCuts m entry h) :=
    repairScan_keepsGrid .cake _ _ _
  have hGrid : Grid.Valid s.2.1 := hsame.symm ▸ sampledGrid_valid _ hg
  simp only [goodsTrialTail, afterListsCommand]
  split_ifs
  · trivial
  · cases ha : s.action .cake with
    | inl u =>
      exact suggestionsNext_legal hk .cake p c profile hn _ hg _ (fun _ => True.intro)
    | inr q =>
      exact s.action_legal .cake hGrid ha

theorem goodsTrialNext_legal {k : ℕ} (hk : 0 < k) (p c : Point) (γ a : ℝ)
    (m entry budget : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (h : History k) :
    CommandLegal profile (goodsTrialNext hk p c γ a m entry budget h) := by
  have hfront := frontAction_legal hk m entry profile hn h
  cases hf : frontAction hk m entry h with
  | inr cmd =>
    rw [hf] at hfront
    simpa [goodsTrialNext, hf] using hfront
  | inl u =>
    rw [hf] at hfront
    have hg : GridStage.GoodRaw (observedGridCuts m entry h) := hfront
    simp only [goodsTrialNext, hf, Sum.elim_inl]
    change CommandLegal profile ((goodsAction γ a m entry h).elim
      (fun _ => goodsTrialTail hk p c γ a m entry budget h) (fun q => .inl (.inl q)))
    have ha := goodsAction_legal γ a m entry h hg
    cases he : goodsAction γ a m entry h with
    | inl _ =>
      exact goodsTrialTail_legal hk p c γ a m entry budget profile hn h hg
    | inr request =>
      change request.2.1 ≤ request.2.2
      simpa only [he, Sum.elim_inr] using ha


theorem goodsObservation_progress {k : ℕ} (hk : 0 < k) (p c : Point)
    (γ a : ℝ) (m budget : ℕ) (hm : 0 < m)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (hfit : ∀ z : Fin (m + 1) → ℝ, (∀ j, 0 ≤ z j) → (∑ j, z j) = 1 →
      (∑ j, goodsListSize γ a z j) ≤ k)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) :
    Calls.StartProgress (goodsObservation hk p c γ a m h.1 budget) profile policy h qh
      (goodsObservationSteps k m budget) := by
  intro seed t H Q d hr
  let prog := goodsObservation hk p c γ a m h.1 budget
  let T := goodsObservationSteps k m budget
  let start : RunState k := .running h qh 0
  obtain ⟨hf, q, hrun, _, _⟩ :=
    goodsObservation_bounded_return hk p c γ a m budget hm profile hn hfit policy seed h qh 0
  have hlt : t < T := by
    by_contra! ht
    have hs : t = T + (t - T) := by omega
    have hret : prog.runFrom profile policy seed start t = .returned hf ⟨0, Fin.elim0⟩ q := by
      nth_rewrite 1 [hs]
      rw [trialRunFrom_add, hrun, runFrom_returned]
    rw [hr] at hret
    cases hret
  refine ⟨T - t, by omega, Or.inr ⟨hf, ⟨0, Fin.elim0⟩, q, ?_⟩⟩
  have he : t + (T - t) = T := by omega
  rw [he]
  exact hrun

theorem goodsObservation_lists_fit {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2 * p.g ≤ k) (hcell : p.cells k = m + 1)
    {w : Agent k → ℝ} {a : ℝ} (hw : TrialTest.WeightsValid w a)
    (z : Fin (m + 1) → ℝ) (hz : ∀ j, 0 ≤ z j) (hsum : ∑ j, z j = 1) :
    (∑ j, goodsListSize p.γ a z j) ≤ k := by
  have hc := goodsListSize_caps p hp hk hw
  rw [hcell] at hc
  exact (hc z hz hsum).1


local instance probeEmbeddingMeasure {n k : ℕ} : MeasurableSpace (Fin n ↪ Agent k) := ⊤
local instance probeEmbeddingDiscrete {n k : ℕ} :
    DiscreteMeasurableSpace (Fin n ↪ Agent k) :=
  inferInstanceAs (@DiscreteMeasurableSpace (Fin n ↪ Agent k) ⊤)

theorem measurable_probeEmbedding {k n : ℕ} (ctx : ProbeStage.Context k n) :
    Measurable ctx.picked := by
  apply measurable_to_countable'
  intro f
  have hf : ctx.picked ⁻¹' {f} = ⋂ j : Fin (4 * n), (fun x => ctx.picked x j) ⁻¹' {f j} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · rintro rfl
      exact fun _ => rfl
    · exact fun he => Function.Embedding.ext he
  rw [hf]
  exact MeasurableSet.iInter fun j => (ProbeBatchReplay.measurable_picked ctx j)
    (measurableSet_singleton (f j))

abbrev ProbeRetention (k : ℕ) := Finset (Agent k) × (Agent k → ℝ)

def releasedProbe {k n : ℕ} (picked : Fin (4 * n) ↪ Agent k)
    (v : Fin (4 * n) → ℝ) (a γ : ℝ) (hn : 0 < n) : Unit ⊕ ProbeRetention k :=
  if ProbeSelection.selectedCost v (FiniteSorting.sortSlots v picked) hn ≤
    ProbeSelection.threshold a γ n then
    .inr (probeKept picked v, probeValue picked v)
  else .inl ()

theorem measurable_releasedProbe {k n : ℕ} (hn : 0 < n) :
    Measurable (fun z : (Fin (4 * n) ↪ Agent k) × ((ℝ × ℝ) × (Fin (4 * n) → ℝ)) =>
      releasedProbe z.1 z.2.2 z.2.1.1 z.2.1.2 hn) := by
  apply measurable_from_prod_countable_right
  intro picked
  let X := (ℝ × ℝ) × (Fin (4 * n) → ℝ)
  have hc := measurable_probeDecision picked hn
  have hpass : MeasurableSet {z : X |
      ProbeSelection.selectedCost z.2 (FiniteSorting.sortSlots z.2 picked) hn ≤
        ProbeSelection.threshold z.1.1 z.1.2 n} := by
    convert hc (measurableSet_singleton true) using 1
    ext z
    simp
  have hkeep : Measurable (fun z : X => probeKept picked z.2) :=
    (measurable_probeKept picked).comp measurable_snd
  have hv : Measurable (fun (z : X) i => probeValue picked z.2 i) :=
    Measurable.of_eval fun i => (measurable_probeValue picked i).comp measurable_snd
  exact Measurable.ite hpass (measurable_inr.comp (hkeep.prodMk hv)) measurable_const

theorem releasedProbe_eq_batch {k n : ℕ} (b : ProbeStage.Batch k n) (a γ : ℝ) (hn : 0 < n) :
    releasedProbe b.picked b.observed a γ hn =
      if b.decision a γ hn then .inr
        (BurntListStage.roster (BurntListStage.cheapest b), probeValue b.picked b.observed)
      else .inl () := by
  let pass := ProbeSelection.selectedCost b.observed
    (FiniteSorting.sortSlots b.observed b.picked) hn ≤ ProbeSelection.threshold a γ n
  by_cases h : pass
  · simp [releasedProbe, ProbeStage.Batch.decision, ProbeStage.Batch.order, probeKept_eq_cheapest,
      show ProbeSelection.selectedCost b.observed (FiniteSorting.sortSlots b.observed b.picked)
        hn ≤ ProbeSelection.threshold a γ n from h]
  · simp [releasedProbe, ProbeStage.Batch.decision, ProbeStage.Batch.order,
      show ¬ ProbeSelection.selectedCost b.observed (FiniteSorting.sortSlots b.observed b.picked)
        hn ≤ ProbeSelection.threshold a γ n from h]

/-- Fixing the discrete reservation and listed roster leaves only the paid
endpoints and the private block as varying data. -/
def probeContextWithEndpoints {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap)
    (left right : Point) : ProbeStage.Context k n :=
  ⟨min left right, max left right, (min_le_left _ _).trans (le_max_left _ _),
    used, cfg.δ, cfg.delta_nonneg, cfg.delta_le_one, cfg.agents_pos, hn, spent, hused, hfit⟩

theorem probeContextWithEndpoints_picked {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap)
    (left right : Point) (r : ProbeBatchReplay.Ranks n) :
    (probeContextWithEndpoints cfg used spent hn hused hfit left right).picked r =
      (probeContextWithEndpoints cfg used spent hn hused hfit 0 1).picked r := by
  apply Function.Embedding.ext
  intro j
  rfl

theorem measurable_probeContextPicked {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap) :
    Measurable (fun z : (Point × Point) × ProbeBatchReplay.Ranks n =>
      (probeContextWithEndpoints cfg used spent hn hused hfit z.1.1 z.1.2).picked z.2) := by
  simpa only [probeContextWithEndpoints_picked, Function.comp_def] using
    (measurable_probeEmbedding (probeContextWithEndpoints cfg used spent hn hused hfit 0 1)).comp
      (measurable_snd : Measurable (Prod.snd : (Point × Point) × ProbeBatchReplay.Ranks n → _))

def reservedRanks {cap n : ℕ} (r : Fin cap → Point) (spent : ℕ)
    (hfit : spent + 4 * n ≤ cap) : ProbeBatchReplay.Ranks n :=
  fun j => r ⟨spent + j.val, (Nat.add_lt_add_left j.isLt spent).trans_le hfit⟩

theorem measurable_reservedRanks {cap n : ℕ} (spent : ℕ) (hfit : spent + 4 * n ≤ cap) :
    Measurable (fun r : Fin cap → Point => reservedRanks r spent hfit) := by
  apply Measurable.of_eval
  intro j
  exact measurable_pi_apply (⟨spent + j.val,
    (Nat.add_lt_add_left j.isLt spent).trans_le hfit⟩ : Fin cap)

theorem reservedRanks_fixedDraw_eq {k cap n : ℕ} (h : History k) (seed : Seed)
    (d spent : ℕ) (hfit : spent + 4 * n ≤ cap) :
    reservedRanks (observedDrawBlock cap h.1 (fixedDrawHistory h seed d cap)) spent hfit =
      BurntListStage.slice (Replay.seedTail d seed) spent n := by
  rw [observedDrawBlock_eq]
  funext j
  simp [reservedRanks, BurntListStage.slice, Replay.seedTail]

abbrev ProbeBatchCommand (k : ℕ) := EvalQuery k ⊕ (Unit ⊕ ProbeRetention k)

abbrev ProbeBatchInput (k cap : ℕ) :=
  ℝ × ((Point × Point) × ((Fin cap → Point) × (ℕ × History k)))

def probeBatchAction {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap)
    (z : ProbeBatchInput k cfg.cap) : ProbeBatchCommand k :=
  let left := z.2.1.1
  let right := z.2.1.2
  let ctx := probeContextWithEndpoints cfg used spent hn hused hfit left right
  let rank := reservedRanks z.2.2.1 spent hfit
  let hist := z.2.2.2.2
  let start := z.2.2.2.1 + spent
  if i : hist.1 - start < 4 * n then
    .inl (probeRequests ctx rank ⟨hist.1 - start, i⟩)
  else
    .inr (releasedProbe (ctx.picked rank) (observedBatchReplies hist start) z.1 cfg.γ hn)

theorem measurable_probeBatchAction {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap) :
    Measurable (probeBatchAction cfg used spent hn hused hfit) := by
  let X := ProbeBatchInput k cfg.cap
  let pick (z : X) := (probeContextWithEndpoints cfg used spent hn hused hfit
    z.2.1.1 z.2.1.2).picked (reservedRanks z.2.2.1 spent hfit)
  have hp : Measurable pick :=
    (measurable_probeContextPicked cfg used spent hn hused hfit).comp
      (measurable_snd.fst.prodMk ((measurable_reservedRanks spent hfit).comp measurable_snd.snd.fst))
  have hh : Measurable (fun z : X => z.2.2.2.2) := measurable_snd.snd.snd.snd
  have hs : Measurable (fun z : X => z.2.2.2.1 + spent) :=
    (measurable_of_countable (fun t : ℕ => t + spent)).comp measurable_snd.snd.snd.fst
  have hcount : Measurable (fun z : X => z.2.2.2.2.1 - (z.2.2.2.1 + spent)) :=
    (measurable_of_countable (fun t : ℕ × ℕ => t.1 - t.2)).comp
      ((measurable_historyLength.comp hh).prodMk hs)
  have hv : Measurable (fun z : X => observedBatchReplies (n := 4 * n)
      z.2.2.2.2 (z.2.2.2.1 + spent)) := measurable_observedBatchReplies.comp (hs.prodMk hh)
  have hm : Measurable (fun z : X =>
      releasedProbe (pick z) (observedBatchReplies (n := 4 * n) z.2.2.2.2 (z.2.2.2.1 + spent))
        z.1 cfg.γ hn) :=
    (measurable_releasedProbe hn).comp (hp.prodMk
      ((measurable_fst.prodMk (measurable_const (a := cfg.γ))).prodMk hv))
  let choose (z : ℕ × X) : ProbeBatchCommand k :=
    if i : z.1 < 4 * n then
      .inl (pick z.2 ⟨z.1, i⟩, min z.2.2.1.1 z.2.2.1.2, max z.2.2.1.1 z.2.2.1.2)
    else .inr (releasedProbe (pick z.2)
      (observedBatchReplies (n := 4 * n) z.2.2.2.2.2 (z.2.2.2.2.1 + spent)) z.2.1 cfg.γ hn)
  have hc : Measurable choose := by
    apply measurable_from_prod_countable_right
    intro tick
    by_cases ht : tick < 4 * n
    · have hp' : Measurable (fun z : X => pick z ⟨tick, ht⟩) :=
        (measurable_of_countable fun e : Fin (4 * n) ↪ Agent k => e ⟨tick, ht⟩).comp hp
      have hl : Measurable (fun z : X => z.2.1.1) := measurable_snd.fst.fst
      have hr : Measurable (fun z : X => z.2.1.2) := measurable_snd.fst.snd
      simpa only [choose, dite_eq_left ht, Function.comp_def] using
        measurable_inl.comp (hp'.prodMk ((hl.min hr).prodMk (hl.max hr)))
    · simpa only [choose, dite_eq_right ht, Function.comp_def] using measurable_inr.comp hm
  exact hc.comp (hcount.prodMk measurable_id)

def updateProbeData {k b : ℕ} (s : RepairData k b) (j : Fin b)
    (keep : ProbeRetention k) : RepairData k b :=
  (Function.update s.1 j keep.1, s.2.1, Function.update s.2.2 j keep.2)

theorem measurable_updateProbeData {k b : ℕ} (j : Fin b) :
    Measurable (fun z : RepairData k b × ProbeRetention k => updateProbeData z.1 j z.2) := by
  let X := RepairData k b × ProbeRetention k
  have hl : Measurable (fun z : X => Function.update z.1.1 j z.2.1) := by
    apply Measurable.of_eval
    intro g
    by_cases hg : g = j
    · subst g
      simpa only [Function.update_self] using
        (measurable_snd.fst : Measurable (fun z : X => z.2.1))
    · simpa only [Function.update_of_ne hg, Function.comp_def] using
        (measurable_pi_apply g).comp (measurable_fst.fst : Measurable (fun z : X => z.1.1))
  have hv : Measurable (fun z : X => Function.update z.1.2.2 j z.2.2) := by
    apply Measurable.of_eval
    intro g
    by_cases hg : g = j
    · subst g
      simpa only [Function.update_self] using
        (measurable_snd.snd : Measurable (fun z : X => z.2.2))
    · simpa only [Function.update_of_ne hg, Function.comp_def] using
        (measurable_pi_apply g).comp (measurable_fst.snd.snd : Measurable (fun z : X => z.1.2.2))
  exact hl.prodMk (measurable_fst.snd.fst.prodMk hv)


/-- Current cell, retry exponent, completed batch charges, and retained observations. -/
abbrev ProbeWork (k b : ℕ) := ℕ × (ℕ × (ℕ × RepairData k b))

abbrev ProbeFrame (k b cap : ℕ) :=
  ℝ × (Grid b × ((Fin cap → Point) × (ℕ × History k)))

abbrev ProbeStep (k b : ℕ) :=
  Unit ⊕ (EvalQuery k ⊕ (ProbeWork k b ⊕ (ℕ × RepairData k b)))

abbrev ProbeShape (k : ℕ) := ℕ × (ℕ × (ℕ × Finset (Agent k)))

def probeShape {k b : ℕ} (s : ProbeWork k b) : ProbeShape k :=
  (s.1, s.2.1, s.2.2.1, RepairStage.listed s.2.2.2.state)

private theorem measurable_probeShape {k b : ℕ} :
    Measurable (probeShape : ProbeWork k b → ProbeShape k) := by
  have hL : Measurable (fun s : ProbeWork k b => RepairStage.listed s.2.2.2.state) :=
    (measurable_of_countable fun L : RepairStage.Lists k b => Finset.univ.biUnion L).comp
      measurable_snd.snd.snd.fst
  exact measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk hL))

def probeStepAt {k b : ℕ} (cfg : BurntListStage.Config k) (s : ProbeShape k)
    (z : ProbeFrame k b cfg.cap × RepairData k b) : ProbeStep k b :=
  let n := 2 ^ s.2.1
  let spent := s.2.2.1
  let used := s.2.2.2
  if hj : s.1 < b then
    if hu : used.card ≤ spent then
      if hf : spent + 4 * n ≤ cfg.cap then
        let j : Fin b := ⟨s.1, hj⟩
        let frame : ProbeBatchInput k cfg.cap :=
          (z.1.1, (z.1.2.1 j.castSucc, z.1.2.1 j.succ), z.1.2.2)
        let bcmd := probeBatchAction cfg used spent (by positivity) hu hf frame
        match bcmd with
        | .inl req => .inr (.inl req)
        | .inr (.inl _) => .inr (.inr (.inl (s.1, s.2.1 + 1, spent + 4 * n, z.2)))
        | .inr (.inr keep) => .inr (.inr (.inl (s.1 + 1, 0, spent + 4 * n,
            updateProbeData z.2 j keep)))
      else .inl ()
    else .inl ()
  else .inr (.inr (.inr (spent, z.2)))

set_option maxHeartbeats 750000 in
-- The state, reply, and next action use different finite product measurable spaces.
private theorem measurable_probeStepAt {k b : ℕ} (cfg : BurntListStage.Config k)
    (s : ProbeShape k) :
    Measurable (probeStepAt (b := b) cfg s) := by
  let X := ProbeFrame k b cfg.cap × RepairData k b
  change Measurable (fun z : X => probeStepAt cfg s z)
  by_cases hj : s.1 < b
  · by_cases hu : s.2.2.2.card ≤ s.2.2.1
    · by_cases hf : s.2.2.1 + 4 * 2 ^ s.2.1 ≤ cfg.cap
      · let n := 2 ^ s.2.1
        let j : Fin b := ⟨s.1, hj⟩
        let read (z : X × ProbeBatchCommand k) : ProbeStep k b :=
          match z.2 with
          | .inl req => .inr (.inl req)
          | .inr (.inl _) => .inr (.inr (.inl (s.1, s.2.1 + 1, s.2.2.1 + 4 * n, z.1.2)))
          | .inr (.inr keep) => .inr (.inr (.inl (s.1 + 1, 0, s.2.2.1 + 4 * n,
              updateProbeData z.1.2 j keep)))
        have hread : Measurable read := by
          have hretry : Measurable (fun z : X × Unit =>
              (s.1, s.2.1 + 1, s.2.2.1 + 4 * n, z.1.2)) :=
            (measurable_const (a := s.1)).prodMk ((measurable_const (a := s.2.1 + 1)).prodMk
              ((measurable_const (a := s.2.2.1 + 4 * n)).prodMk measurable_fst.snd))
          have hkeep : Measurable (fun z : X × ProbeRetention k =>
              (s.1 + 1, 0, s.2.2.1 + 4 * n, updateProbeData z.1.2 j z.2)) :=
            (measurable_const (a := s.1 + 1)).prodMk
              ((measurable_const (a := (0 : ℕ))).prodMk
                ((measurable_const (a := s.2.2.1 + 4 * n)).prodMk
                  ((measurable_updateProbeData j).comp (measurable_fst.snd.prodMk measurable_snd))))
          exact Replay.measurable_prod_sum
            (measurable_inr.comp (measurable_inl.comp measurable_snd))
            (Replay.measurable_prod_sum
              (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp hretry)))
              (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp hkeep))))
        let f (z : X) : ProbeBatchInput k cfg.cap :=
          (z.1.1, (z.1.2.1 j.castSucc, z.1.2.1 j.succ), z.1.2.2)
        have hG : Measurable (fun z : X => z.1.2.1) := measurable_fst.snd.fst
        have hargs : Measurable f :=
          measurable_fst.fst.prodMk
            ((((measurable_pi_apply j.castSucc).comp hG).prodMk
              ((measurable_pi_apply j.succ).comp hG)).prodMk measurable_fst.snd.snd)
        have ha := (measurable_probeBatchAction cfg s.2.2.2 s.2.2.1
          (show 0 < n from by positivity) hu hf).comp hargs
        convert hread.comp (measurable_id.prodMk ha) using 1
        funext z
        simp only [probeStepAt, j, n, hf, hu, hj, dite_true, read, f, Function.comp_def, id_eq]
      · simp only [probeStepAt, hj, hu, hf, dite_true, dite_false]
        exact measurable_const
    · simp only [probeStepAt, hj, hu, dite_true, dite_false]
      exact measurable_const
  · simp only [probeStepAt, hj, dite_false]
    exact measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
      ((measurable_const (a := s.2.2.1)).prodMk measurable_snd)))

def probeStep {k b : ℕ} (cfg : BurntListStage.Config k)
    (z : ProbeFrame k b cfg.cap × ProbeWork k b) : ProbeStep k b :=
  probeStepAt cfg (probeShape z.2) (z.1, z.2.2.2.2)

theorem measurable_probeStep {k b : ℕ} (cfg : BurntListStage.Config k) :
    Measurable (probeStep (b := b) cfg) := by
  have ha : Measurable (fun z : ProbeShape k × (ProbeFrame k b cfg.cap × RepairData k b) =>
      probeStepAt cfg z.1 z.2) :=
    measurable_from_prod_countable_right fun s => measurable_probeStepAt cfg s
  exact ha.comp ((measurable_probeShape.comp measurable_snd).prodMk
    (measurable_fst.prodMk measurable_snd.snd.snd.snd))

abbrev ProbeSweepResult (k b : ℕ) := Unit ⊕ (EvalQuery k ⊕ (ℕ × RepairData k b))

/-- Inspect the recorded batch history, keeping a completed list only after
its whole batch was observed and passed the threshold. -/
def probeSweep {k b : ℕ} (cfg : BurntListStage.Config k) :
    ℕ → (ProbeFrame k b cfg.cap × ProbeWork k b) → ProbeSweepResult k b
  | 0, _ => .inl ()
  | fuel + 1, z =>
    match probeStep cfg z with
    | .inl _ => .inl ()
    | .inr (.inl req) => .inr (.inl req)
    | .inr (.inr (.inl s)) => probeSweep cfg fuel (z.1, s)
    | .inr (.inr (.inr done)) => .inr (.inr done)

theorem measurable_probeSweep {k b : ℕ} (cfg : BurntListStage.Config k) (fuel : ℕ) :
    Measurable (probeSweep (b := b) cfg fuel) := by
  let X := ProbeFrame k b cfg.cap × ProbeWork k b
  induction fuel with
  | zero => exact measurable_const
  | succ fuel ih =>
    let kstep (z : X × ProbeStep k b) : ProbeSweepResult k b :=
      match z.2 with
      | .inl _ => .inl ()
      | .inr (.inl req) => .inr (.inl req)
      | .inr (.inr (.inl s)) => probeSweep cfg fuel (z.1.1, s)
      | .inr (.inr (.inr done)) => .inr (.inr done)
    have hm : Measurable kstep :=
      Replay.measurable_prod_sum measurable_const
        (Replay.measurable_prod_sum
          (measurable_inr.comp (measurable_inl.comp measurable_snd))
          (Replay.measurable_prod_sum
            (ih.comp (measurable_fst.fst.prodMk measurable_snd))
            (measurable_inr.comp (measurable_inr.comp measurable_snd))))
    exact hm.comp (measurable_id.prodMk (measurable_probeStep cfg))

def burntInitialState {k b : ℕ} (r : Fin b → ℝ) : ProbeWork k b :=
  (0, 0, 0, fun _ => ∅, r, fun _ _ => 0)

def burntListProbe {k b : ℕ} (cfg : BurntListStage.Config k)
    (r : Fin b → ℝ) (f : ProbeFrame k b cfg.cap) : ProbeSweepResult k b :=
  probeSweep cfg (cfg.cap + 1) (f, burntInitialState r)

theorem measurable_burntInitialState {k b : ℕ} :
    Measurable (burntInitialState : (Fin b → ℝ) → ProbeWork k b) := by
  let stages : (Fin b → ℝ) → ℕ × (ℕ × ℕ) := fun _ => (0, 0, 0)
  have hm : Measurable stages := measurable_const
  have hl : Measurable (fun (_ : Fin b → ℝ) (_ : Fin b) => (∅ : Finset (Agent k))) :=
    measurable_const
  have hv : Measurable (fun (_ : Fin b → ℝ) (_ : Fin b) (_ : Agent k) => (0 : ℝ)) :=
    measurable_const
  exact hm.fst.prodMk (hm.snd.fst.prodMk
    (hm.snd.snd.prodMk (hl.prodMk (measurable_id.prodMk hv))))

theorem measurable_burntListProbe {k b : ℕ} (cfg : BurntListStage.Config k) :
    Measurable (fun z : (Fin b → ℝ) × ProbeFrame k b cfg.cap => burntListProbe cfg z.1 z.2) :=
  (measurable_probeSweep cfg (cfg.cap + 1)).comp
    (measurable_snd.prodMk (measurable_burntInitialState.comp measurable_fst))


private theorem probeBatchAction_after_cap {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap)
    (z : ProbeBatchInput k cfg.cap)
    (ht : z.2.2.2.1 + cfg.cap ≤ z.2.2.2.2.1) (req : EvalQuery k) :
    probeBatchAction cfg used spent hn hused hfit z ≠ .inl req := by
  have hd : ¬z.2.2.2.2.1 - (z.2.2.2.1 + spent) < 4 * n := by omega
  simp [probeBatchAction, hd]

private theorem probeStepAt_after_cap {k b : ℕ} (cfg : BurntListStage.Config k)
    (s : ProbeShape k) (z : ProbeFrame k b cfg.cap × RepairData k b)
    (ht : z.1.2.2.2.1 + cfg.cap ≤ z.1.2.2.2.2.1) (req : EvalQuery k) :
    probeStepAt cfg s z ≠ .inr (.inl req) := by
  simp only [probeStepAt]
  split
  next hcell =>
    split
    next hused =>
      split
      next hfit =>
        let j : Fin b := ⟨s.1, hcell⟩
        let frame : ProbeBatchInput k cfg.cap :=
          (z.1.1, (z.1.2.1 j.castSucc, z.1.2.1 j.succ), z.1.2.2)
        let act := probeBatchAction cfg s.2.2.2 s.2.2.1 (by positivity) hused hfit frame
        change ((match act with
          | .inl r => Sum.inr (Sum.inl r)
          | .inr (.inl _) => _
          | .inr (.inr _) => _) : ProbeStep k b) ≠ Sum.inr (Sum.inl req)
        cases he : act with
        | inl r => exact False.elim (probeBatchAction_after_cap cfg _ _ _ _ _ frame ht r he)
        | inr res => cases res <;> simp
      next _ => simp
    next _ => simp
  next _ => simp

theorem probeSweep_after_cap {k b : ℕ} (cfg : BurntListStage.Config k) (fuel : ℕ)
    (z : ProbeFrame k b cfg.cap × ProbeWork k b)
    (ht : z.1.2.2.2.1 + cfg.cap ≤ z.1.2.2.2.2.1) (req : EvalQuery k) :
    probeSweep cfg fuel z ≠ .inr (.inl req) := by
  induction fuel generalizing z with
  | zero => simp [probeSweep]
  | succ fuel ih =>
    cases he : probeStep cfg z with
    | inl _ => simp [probeSweep, he]
    | inr cmd =>
      cases cmd with
      | inl r =>
        exact False.elim (probeStepAt_after_cap cfg _ _ ht r he)
      | inr rest =>
        cases rest with
        | inl next => simpa only [probeSweep, he] using ih (z.1, next) ht
        | inr done => simp [probeSweep, he]

private theorem probeBatchAction_eval_ordered {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap)
    (z : ProbeBatchInput k cfg.cap) {req : EvalQuery k}
    (hr : probeBatchAction cfg used spent hn hused hfit z = .inl req) :
    req.2.1 ≤ req.2.2 := by
  by_cases hi : z.2.2.2.2.1 - (z.2.2.2.1 + spent) < 4 * n
  · simp only [probeBatchAction, dite_eq_left hi, Sum.inl.injEq] at hr
    rw [← hr]
    exact (min_le_left _ _).trans (le_max_left _ _)
  · simp only [probeBatchAction, dite_eq_right hi] at hr
    contradiction

private theorem probeStepAt_eval_ordered {k b : ℕ} (cfg : BurntListStage.Config k)
    (s : ProbeShape k) (z : ProbeFrame k b cfg.cap × RepairData k b) {req : EvalQuery k}
    (hr : probeStepAt cfg s z = .inr (.inl req)) : req.2.1 ≤ req.2.2 := by
  simp only [probeStepAt] at hr
  split at hr
  next hcell =>
    split at hr
    next hused =>
      split at hr
      next hfit =>
        let j : Fin b := ⟨s.1, hcell⟩
        let frame : ProbeBatchInput k cfg.cap :=
          (z.1.1, (z.1.2.1 j.castSucc, z.1.2.1 j.succ), z.1.2.2)
        let act := probeBatchAction cfg s.2.2.2 s.2.2.1 (by positivity) hused hfit frame
        change ((match act with
          | .inl r => Sum.inr (Sum.inl r)
          | .inr (.inl _) => _
          | .inr (.inr _) => _) : ProbeStep k b) = Sum.inr (Sum.inl req) at hr
        cases he : act with
        | inl r =>
          simp only [he, Sum.inr.injEq, Sum.inl.injEq] at hr
          subst r
          exact probeBatchAction_eval_ordered cfg _ _ _ _ _ frame he
        | inr res =>
          cases res <;> simp [he] at hr
      next _ => simp at hr
    next _ => simp at hr
  next _ => simp at hr

theorem probeSweep_eval_ordered {k b : ℕ} (cfg : BurntListStage.Config k) (fuel : ℕ)
    (z : ProbeFrame k b cfg.cap × ProbeWork k b) {req : EvalQuery k}
    (hr : probeSweep cfg fuel z = .inr (.inl req)) : req.2.1 ≤ req.2.2 := by
  induction fuel generalizing z with
  | zero => simp [probeSweep] at hr
  | succ fuel ih =>
    cases he : probeStep cfg z with
    | inl _ => simp [probeSweep, he] at hr
    | inr cmd =>
      cases cmd with
      | inl r =>
        simp only [probeSweep, he, Sum.inr.injEq, Sum.inl.injEq] at hr
        subst r
        exact probeStepAt_eval_ordered cfg _ _ he
      | inr rest =>
        cases rest with
        | inl next =>
          exact ih (z.1, next) (by simpa only [probeSweep, he] using hr)
        | inr done => simp [probeSweep, he] at hr


private def probeResultCommand {k b : ℕ} (r : ProbeSweepResult k b) : Step k :=
  r.elim (fun _ => frontStop) (Sum.elim (fun q => .inl (.inl q)) (fun _ => frontStop))

private theorem measurable_probeResultCommand {k b : ℕ} :
    Measurable (probeResultCommand (k := k) (b := b)) :=
  measurable_const.sumElim
    ((measurable_inl.comp measurable_inl).sumElim measurable_const)

abbrev ProbeProtocolInput (b cap : ℕ) :=
  (Fin b → ℝ) × (ℝ × (Grid b × (Fin cap → Point)))

def burntProbeNext {k b : ℕ} (cfg : BurntListStage.Config k)
    (inpt : ProbeProtocolInput b cfg.cap) (entry : ℕ) (h : History k) : Step k :=
  probeResultCommand (burntListProbe cfg inpt.1
    (inpt.2.1, inpt.2.2.1, inpt.2.2.2, entry, h))

set_option maxHeartbeats 800000 in
-- Resolve the jointly varying probe input and frame product spaces.
theorem measurable_burntProbeNext {k b : ℕ} (cfg : BurntListStage.Config k) :
    Measurable (fun z : ProbeProtocolInput b cfg.cap × (ℕ × History k) =>
      burntProbeNext cfg z.1 z.2.1 z.2.2) := by
  let X := ProbeProtocolInput b cfg.cap × (ℕ × History k)
  let f (z : X) : (Fin b → ℝ) × ProbeFrame k b cfg.cap :=
    (z.1.1, (z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2))
  have hf : Measurable f := measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.fst.prodMk (measurable_fst.snd.snd.snd.prodMk measurable_snd)))
  have hb : Measurable (fun z : X => burntListProbe cfg (f z).1 (f z).2) :=
    (measurable_burntListProbe (k := k) (b := b) cfg).comp hf
  exact (measurable_probeResultCommand (k := k) (b := b)).comp hb

set_option maxHeartbeats 900000 in
-- The state family fixes the observed grid, ranks, reference row, and entry.
private theorem measurable_burntProbeNext_fixed {k b : ℕ} (cfg : BurntListStage.Config k)
    (inpt : ProbeProtocolInput b cfg.cap) (entry : ℕ) :
    Measurable (burntProbeNext cfg inpt entry : History k → Step k) := by
  let f (h : History k) : (Fin b → ℝ) × ProbeFrame k b cfg.cap :=
    (inpt.1, (inpt.2.1, inpt.2.2.1, inpt.2.2.2, entry, h))
  let a : (Fin b → ℝ) × (ℝ × (Grid b × (Fin cfg.cap → Point))) := inpt
  have ha : Measurable (fun (_ : History k) => a) := measurable_const
  have he : Measurable (fun (_ : History k) => entry) := measurable_const
  have hf : Measurable f :=
    ha.fst.prodMk (ha.snd.fst.prodMk (ha.snd.snd.fst.prodMk
      (ha.snd.snd.snd.prodMk (he.prodMk measurable_id))))
  have hb : Measurable (fun h : History k => burntListProbe cfg (f h).1 (f h).2) :=
    (measurable_burntListProbe (k := k) (b := b) cfg).comp hf
  exact (measurable_probeResultCommand (k := k) (b := b)).comp hb

def burntProbeProtocol {k b : ℕ} (cfg : BurntListStage.Config k)
    (inpt : ProbeProtocolInput b cfg.cap) (entry : ℕ) : Protocol k where
  next := burntProbeNext cfg inpt entry
  measurable_next := measurable_burntProbeNext_fixed cfg inpt entry

theorem burntProbeNext_legal {k b : ℕ} (cfg : BurntListStage.Config k)
    (inpt : ProbeProtocolInput b cfg.cap) (entry : ℕ) (h : History k)
    (profile : Profile k) :
    CommandLegal profile (burntProbeNext cfg inpt entry h) := by
  unfold burntProbeNext
  let f : ProbeFrame k b cfg.cap := (inpt.2.1, inpt.2.2.1, inpt.2.2.2, entry, h)
  change CommandLegal profile (probeResultCommand (burntListProbe cfg inpt.1 f))
  cases hr : burntListProbe cfg inpt.1 f with
  | inl _ => trivial
  | inr r =>
    cases r with
    | inr _ => trivial
    | inl req =>
      exact probeSweep_eval_ordered cfg (cfg.cap + 1) (f, burntInitialState inpt.1) hr

private theorem burntProbeNext_has_shape {k b : ℕ} (cfg : BurntListStage.Config k)
    (inpt : ProbeProtocolInput b cfg.cap) (entry : ℕ) (h : History k) :
    burntProbeNext cfg inpt entry h = frontStop ∨
      ∃ q, burntProbeNext cfg inpt entry h = .inl (.inl q) := by
  let f : ProbeFrame k b cfg.cap := (inpt.2.1, inpt.2.2.1, inpt.2.2.2, entry, h)
  change probeResultCommand (burntListProbe cfg inpt.1 f) = frontStop ∨
    ∃ q, probeResultCommand (burntListProbe cfg inpt.1 f) = .inl (.inl q)
  cases hprobe : burntListProbe cfg inpt.1 f with
  | inl _ => exact Or.inl rfl
  | inr s =>
    cases s with
    | inl q => exact Or.inr ⟨q, rfl⟩
    | inr _ => exact Or.inl rfl

theorem burntProbeNext_at_cap {k b : ℕ} (cfg : BurntListStage.Config k)
    (inpt : ProbeProtocolInput b cfg.cap) (entry : ℕ) (h : History k)
    (ht : entry + cfg.cap ≤ h.1) :
    burntProbeNext cfg inpt entry h = frontStop := by
  let f : ProbeFrame k b cfg.cap := (inpt.2.1, inpt.2.2.1, inpt.2.2.2, entry, h)
  change probeResultCommand (burntListProbe cfg inpt.1 f) = frontStop
  cases he : burntListProbe cfg inpt.1 f with
  | inl _ => rfl
  | inr r =>
    cases r with
    | inr _ => rfl
    | inl req =>
      exact False.elim
        (probeSweep_after_cap cfg (cfg.cap + 1) (f, burntInitialState inpt.1) ht req he)

/-- The physical probe program has no private draws after its fixed block.
It either hands off or rejects after at most the reserved paid evaluations. -/
theorem burntProbeProtocol_bounded_return {k b : ℕ} (cfg : BurntListStage.Config k)
    (inpt : ProbeProtocolInput b cfg.cap) (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ) :
    let p := burntProbeProtocol cfg inpt h.1
    ∃ hf q, p.runFrom profile policy seed (.running h qh d) (cfg.cap + 1) =
      .returned hf ⟨0, Fin.elim0⟩ q ∧ q ≤ qh.1 + cfg.cap := by
  dsimp only
  let p := burntProbeProtocol cfg inpt h.1
  let start : RunState k := .running h qh d
  have hr (t : ℕ) (ht : t ≤ cfg.cap) :
      (∃ H q, p.runFrom profile policy seed start t = .returned H ⟨0, Fin.elim0⟩ q ∧
        q ≤ qh.1 + t) ∨
      ∃ H Q, p.runFrom profile policy seed start t = .running H Q d ∧
        H.1 = h.1 + t ∧ Q.1 = qh.1 + t := by
    induction t with
    | zero => exact Or.inr ⟨h, qh, rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih (Nat.le_of_succ_le ht) with ⟨H, q, hrun, hc⟩ | ⟨H, Q, hrun, htime, hpaid⟩
      · exact Or.inl ⟨H, q, by rw [Protocol.runFrom, hrun]; rfl, hc.trans (Nat.le_succ _)⟩
      · rcases burntProbeNext_has_shape cfg inpt h.1 H with hstop | ⟨q, hreq⟩
        · have hs : p.next H = frontStop := hstop
          refine Or.inl ⟨H, Q.1, ?_, by omega⟩
          rw [Protocol.runFrom, hrun, Protocol.advance, hs]
          rfl
        · have hq : p.next H = .inl (.inl q) := hreq
          let v := runEval profile q
          refine Or.inr ⟨H.push (.inl (q, v)), Q.push (.inl (q, v)), ?_, ?_, ?_⟩
          · rw [Protocol.runFrom, hrun, Protocol.advance, hq]
            rfl
          · change H.1 + 1 = _
            omega
          · change Q.1 + 1 = _
            omega
  rcases hr cfg.cap le_rfl with ⟨hf, q, hn, hc⟩ | ⟨hf, Q, hRun, htime, hpaid⟩
  · exact ⟨hf, q, by rw [Protocol.runFrom, hn]; rfl, hc⟩
  · have hs : p.next hf = frontStop := burntProbeNext_at_cap cfg inpt h.1 hf htime.ge
    refine ⟨hf, Q.1, ?_, hpaid.le⟩
    rw [Protocol.runFrom, hRun, Protocol.advance, hs]
    rfl


theorem observedBatchReplies_push_after {k n : ℕ} (h : History k) (entry : ℕ)
    (e : Event k) (hcount : entry + n ≤ h.1) :
    observedBatchReplies (n := n) (h.push e) entry = observedBatchReplies h entry := by
  funext j
  have hseen : entry + j.val < h.1 := by have := j.isLt; omega
  simp only [observedBatchReplies, evalAt, observedEvent_push_old h e _ hseen]

def ProbeBatchInput.withHistory {k cap : ℕ} (z : ProbeBatchInput k cap) (h : History k) :
    ProbeBatchInput k cap :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2.1, h)

theorem probeBatchAction_push_after_observed {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap)
    (z : ProbeBatchInput k cfg.cap) (e : Event k) {result : Unit ⊕ ProbeRetention k}
    (hr : probeBatchAction cfg used spent hn hused hfit z = .inr result) :
    probeBatchAction cfg used spent hn hused hfit
      (z.withHistory (z.2.2.2.2.push e)) = .inr result := by
  let t := z.2.2.2.1 + spent
  let h := z.2.2.2.2
  have ha : ¬h.1 - t < 4 * n := by
    intro ht
    simp [probeBatchAction, t, h, ht] at hr
  have hlen : t + 4 * n ≤ h.1 := by omega
  have ha' : ¬(h.push e).1 - t < 4 * n := by
    change ¬h.1 + 1 - t < 4 * n
    omega
  have he := observedBatchReplies_push_after (n := 4 * n) h t e hlen
  simp only [probeBatchAction, ProbeBatchInput.withHistory]
  change (if i : (h.push e).1 - t < 4 * n then _ else
    Sum.inr (releasedProbe _ (observedBatchReplies (h.push e) t) z.1 cfg.γ hn)) = _
  rw [dite_eq_right ha', he]
  simpa only [probeBatchAction, t, h, dite_eq_right ha] using hr

def ProbeFrame.withHistory {k b cap : ℕ} (z : ProbeFrame k b cap) (h : History k) :
    ProbeFrame k b cap :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2.1, h)

private theorem probeStepAt_push_after_observed {k b : ℕ} (cfg : BurntListStage.Config k)
    (s : ProbeShape k) (f : ProbeFrame k b cfg.cap) (data : RepairData k b) (e : Event k)
    (hno : ∀ q, probeStepAt cfg s (f, data) ≠ .inr (.inl q)) :
    probeStepAt cfg s (f.withHistory (f.2.2.2.2.push e), data) = probeStepAt cfg s (f, data) := by
  by_cases hj : s.1 < b
  · by_cases hu : s.2.2.2.card ≤ s.2.2.1
    · by_cases hf : s.2.2.1 + 4 * 2 ^ s.2.1 ≤ cfg.cap
      · let j : Fin b := ⟨s.1, hj⟩
        let n : ℕ := 2 ^ s.2.1
        let frame : ProbeBatchInput k cfg.cap := (f.1, (f.2.1 j.castSucc, f.2.1 j.succ), f.2.2)
        let step := probeBatchAction cfg s.2.2.2 s.2.2.1 (show 0 < n by positivity) hu hf frame
        let route : ProbeBatchCommand k → ProbeStep k b
          | .inl req => .inr (.inl req)
          | .inr (.inl _) => .inr (.inr (.inl (s.1, s.2.1 + 1, s.2.2.1 + 4 * n, data)))
          | .inr (.inr keep) => .inr (.inr (.inl (s.1 + 1, 0, s.2.2.1 + 4 * n,
              updateProbeData data j keep)))
        have hNoBatch (q : EvalQuery k) : step ≠ .inl q := by
          intro he
          apply hno q
          simp only [probeStepAt, hj, hu, hf, dite_true]
          change route step = _
          rw [he]
        cases he : step with
        | inl req => exact False.elim (hNoBatch req he)
        | inr status =>
          have hsame := probeBatchAction_push_after_observed cfg _ _ _ hu hf frame e he
          simp only [probeStepAt, hj, hu, hf, dite_true]
          change route (probeBatchAction cfg s.2.2.2 s.2.2.1 (show 0 < n by positivity)
            hu hf (frame.withHistory (frame.2.2.2.2.push e))) = route step
          rw [hsame, he]
      · simp only [probeStepAt, hj, hu, hf, dite_true, dite_false]
    · simp only [probeStepAt, hj, hu, dite_true, dite_false]
  · simp only [probeStepAt, hj, dite_false]

/-- Once the measured probe sweep decides to stop or hand off, later repair
or suggestion events never change its retained rows. -/
theorem probeSweep_push_after_decision {k b : ℕ} (cfg : BurntListStage.Config k) (fuel : ℕ)
    (f : ProbeFrame k b cfg.cap) (s : ProbeWork k b) (e : Event k)
    (hno : ∀ q, probeSweep cfg fuel (f, s) ≠ .inr (.inl q)) :
    probeSweep cfg fuel (f.withHistory (f.2.2.2.2.push e), s) = probeSweep cfg fuel (f, s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have hn (q : EvalQuery k) : probeStep cfg (f, s) ≠ .inr (.inl q) := by
      intro he
      exact hno q (by simp [probeSweep, he])
    have he : probeStep cfg (f.withHistory (f.2.2.2.2.push e), s) = probeStep cfg (f, s) :=
      probeStepAt_push_after_observed cfg (probeShape s) f s.2.2.2 e hn
    simp only [probeSweep, he]
    cases hd : probeStep cfg (f, s) with
    | inl _ => rfl
    | inr cmd =>
      cases cmd with
      | inl req => exact False.elim (hn req hd)
      | inr r =>
        cases r with
        | inl s' =>
          have ht (req : EvalQuery k) : probeSweep cfg fuel (f, s') ≠ .inr (.inl req) := by
            intro hq
            exact hno req (by simpa only [probeSweep, hd] using hq)
          exact ih s' ht
        | inr _ => rfl


/-- The clocked batch command replays the exact evaluation rows and then
makes the same threshold decision as the analytical batch. -/
theorem probeBatchAction_replays {k n : ℕ} (cfg : BurntListStage.Config k)
    (used : Finset (Agent k)) (spent : ℕ) (hn : 0 < n)
    (hused : used.card ≤ spent) (hfit : spent + 4 * n ≤ cfg.cap)
    (left right : Point) (ranks : Fin cfg.cap → Point) (a : ℝ) (profile : Profile k)
    (entry : ℕ) (start : History k × QueryHistory k) (hstart : start.1.1 = entry + spent) :
    let ctx := probeContextWithEndpoints cfg used spent hn hused hfit left right
    let rank := reservedRanks ranks spent hfit
    let req := probeRequests ctx rank
    let cmd (H : History k) := probeBatchAction cfg used spent hn hused hfit
      (a, (left, right), ranks, entry, H)
    let b := ProbeBatchReplay.run ctx (fun i => (profile i).eval ctx.left ctx.right) rank
    (∀ j : Fin (4 * n), cmd (evalBlock profile req start j.val).1 = .inl (req j)) ∧
      cmd (evalBlock profile req start (4 * n)).1 =
        .inr (if b.decision a cfg.γ hn then .inr
          (BurntListStage.roster (BurntListStage.cheapest b), probeValue b.picked b.observed)
          else .inl ()) := by
  dsimp only
  let ctx := probeContextWithEndpoints cfg used spent hn hused hfit left right
  let rank := reservedRanks ranks spent hfit
  let req := probeRequests ctx rank
  let eval := fun i => (profile i).eval ctx.left ctx.right
  let b := ProbeBatchReplay.run ctx eval rank
  have hEntry (t : ℕ) (ht : t ≤ 4 * n) :
      (evalBlock profile req start t).1.1 - (entry + spent) = t := by
    rw [(evalBlock_counts profile req start t ht).1, hstart]
    omega
  constructor
  · intro j
    have ht := hEntry j.val j.isLt.le
    simp [probeBatchAction, ctx, req, rank, ht, j.isLt]
  · let H := (evalBlock profile req start (4 * n)).1
    have ht : H.1 - (entry + spent) = 4 * n := hEntry _ le_rfl
    have hobs : ProbeStage.execute ctx rank (observedBatchReplies H start.1.1) = b :=
      observedProbeBatch_eq ctx profile rank start
    have hdec := releasedProbe_eq_batch (ProbeStage.execute ctx rank
      (observedBatchReplies H start.1.1)) a cfg.γ hn
    rw [hobs] at hdec
    have hLeft :
        releasedProbe (ctx.picked rank) (observedBatchReplies H (entry + spent)) a cfg.γ hn =
          releasedProbe b.picked b.observed a cfg.γ hn := by
      rw [← hobs, ← hstart]
      rfl
    unfold probeBatchAction
    change (if i : H.1 - (entry + spent) < 4 * n then
        (Sum.inl (req ⟨H.1 - (entry + spent), i⟩) : ProbeBatchCommand k)
      else .inr (releasedProbe (ctx.picked rank)
        (observedBatchReplies H (entry + spent)) a cfg.γ hn)) = _
    rw [dite_eq_right (by omega : ¬H.1 - (entry + spent) < 4 * n)]
    exact congrArg Sum.inr (hLeft.trans hdec)

/-- Decode the paid suggestion row at the end of the physical fixed block.
The analytical sweep sees exactly the same cut-policy transcript. -/
theorem suggestionsRead_from_fixedBlock {k m : ℕ} (profile : Profile k)
    (cfg : SuggestionSweep.Config k m) (heval : cfg.eval = runEval profile)
    (h : History k) (qh : QueryHistory k) (seed : Seed) (offset : ℕ)
    (s : RepairData k (m + 1)) (i : Fin s.unlistedRoster.length) :
    let c := CellSampling.cutProbability (m + 1) cfg.s cfg.s_nonneg
    let anchor : GoodsSuggestionAnchor k m := (h.1, cfg.grid, s)
    let pre := fixedDrawHistory h seed offset (4 * k)
    let inp := suggestionsInput cfg.p c (anchor, pre)
    let out := suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy inp.2 inp.1 (pre, qh)
    let ranks := SuggestionSweep.rankBlock seed offset s.unlistedRoster.length
    let sweep := SuggestionSweep.trace cfg h qh s.unlistedRoster.length s.unlistedEmbedding ranks
    suggestionsRead cfg.p c (anchor, out.1) (s.unlistedEmbedding i) = codeOption (sweep.observed i) := by
  dsimp only
  let c := CellSampling.cutProbability (m + 1) cfg.s cfg.s_nonneg
  let anchor : GoodsSuggestionAnchor k m := (h.1, cfg.grid, s)
  let pre := fixedDrawHistory h seed offset (4 * k)
  let inp := suggestionsInput cfg.p c (anchor, pre)
  let out := suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy inp.2 inp.1 (pre, qh)
  let P (H : History k) : Prop := anchor.1 + 4 * k ≤ H.1 ∧ suggestionsInput cfg.p c (anchor, H) = inp
  have hpre : pre.1 = anchor.1 + 4 * k := fixedDrawHistory_length _ _ _ _
  have hp : P pre := ⟨hpre.ge, rfl⟩
  have hpush (H : History k) (ev : Event k) (hH : P H) : P (H.push ev) :=
    ⟨hH.1.trans (Nat.le_succ _),
      (suggestionsInput_push_after_draws cfg.p c anchor H ev hH.1).trans hH.2⟩
  let prog := suggestionSeriesProtocol cfg.positive cfg.kind (fun _ => frontStop) measurable_const
    inp.1 inp.2 pre.1
  have hr := suggestionSeriesProtocol_replays cfg.positive cfg.kind inp.2 inp.1 profile cfg.policy
    seed pre qh (offset + 4 * k) (fun _ => frontStop) measurable_const
  have hdone : P out.1 := trialRunFrom_history_invariant prog profile cfg.policy seed P pre qh
    (offset + 4 * k) hp hpush _ out.1 out.2 _ hr.1
  let ranks := SuggestionSweep.rankBlock seed offset s.unlistedRoster.length
  have hchoices (j : Fin s.unlistedRoster.length) :
      inp.2.2 (s.unlistedEmbedding j) = SuggestionSweep.choices cfg (ranks j) := by
    change suggestionChoice cfg.p c (suggestionRanksFor s.unlistedRoster (s.unlistedEmbedding j)
      (observedDrawBlock (4 * k) h.1 pre)) = _
    rw [show pre = fixedDrawHistory h seed offset (4 * k) from rfl, suggestionRanksFor_matches]
    exact suggestionChoice_eq cfg.p cfg.s cfg.s_nonneg _
  have hread := suggestionSeriesRead_eq_sweep profile cfg heval pre qh h s.unlistedEmbedding
    s.unlistedEmbedding.injective ranks inp.2.2 hchoices i
  change suggestionsRead cfg.p c (anchor, out.1) (s.unlistedEmbedding i) = _
  unfold suggestionsRead
  rw [hdone.2, ← hpre]
  rw [ofFn_unlistedEmbedding] at hread
  exact hread

/-- History positions of the five goods stages: grid, reference, initial lists,
repaired lists, and all suggestions. The final history holds the last mark. -/
def goodsStagePosition {k : ℕ} (γ a : ℝ) (m entry budget : ℕ) (h : History k)
    (stage : Fin 5) : ℕ :=
  ![entry + 3 * m,
    entry + 3 * m + 1 + (m + 1),
    goodsListsEnd γ a m entry h,
    (goodsSuggestionPhase γ a m entry budget h).1.1,
    h.1] stage

/-- Each marked stage reports the exact private draw cursor relative to entry. -/
def goodsStageDraws (k m budget : ℕ) (stage : Fin 5) : ℕ :=
  ![2 * m, 2 * m + 1, 2 * m + 1, 2 * m + 1 + 2 * budget,
    2 * m + 1 + 2 * budget + 4 * k] stage

def goodsStageMark {k : ℕ} (γ a : ℝ) (m entry budget : ℕ) (h : History k)
    (stage : Fin 5) : Unit ⊕ (ℕ × ℕ) :=
  let pos := goodsStagePosition γ a m entry budget h stage
  if pos ≤ h.1 ∧ (stage = 0 ∨ GridStage.GoodRaw (observedGridCuts m entry h)) then
    .inr (pos - entry, goodsStageDraws k m budget stage)
  else .inl ()

theorem measurable_goodsStagePosition {k : ℕ} (γ : ℝ) (m budget : ℕ) (stage : Fin 5) :
    Measurable (fun z : (ℝ × ℕ) × History k => goodsStagePosition γ z.1.1 m z.1.2 budget z.2 stage) := by
  fin_cases stage
  · exact (measurable_of_countable (fun entry : ℕ => entry + 3 * m)).comp measurable_fst.snd
  · exact (measurable_of_countable (fun entry : ℕ => entry + 3 * m + 1 + (m + 1))).comp
      measurable_fst.snd
  · exact measurable_goodsListsEnd γ m
  · exact (measurable_goodsSuggestionPhase γ m budget).fst.fst
  · exact measurable_historyLength.comp measurable_snd

theorem measurable_goodsStageMark {k : ℕ} (γ : ℝ) (m budget : ℕ) :
    Measurable (fun z : ((ℝ × ℕ) × History k) × Fin 5 =>
      goodsStageMark γ z.1.1.1 m z.1.1.2 budget z.1.2 z.2) := by
  apply measurable_from_prod_countable_left
  intro stage
  let X := (ℝ × ℕ) × History k
  have hpos : Measurable (fun z : X => goodsStagePosition γ z.1.1 m z.1.2 budget z.2 stage) :=
    measurable_goodsStagePosition γ m budget stage
  have hh : Measurable (fun z : X => z.2.1) := measurable_historyLength.comp measurable_snd
  have hg : Measurable (fun z : X => observedGridCuts m z.1.2 z.2) :=
    (measurable_observedGridCuts m).comp (measurable_fst.snd.prodMk measurable_snd)
  have hbranch : MeasurableSet {z : X |
      stage = 0 ∨ GridStage.GoodRaw (observedGridCuts m z.1.2 z.2)} := by
    by_cases h : stage = 0
    · simp [h]
    · simp only [h, false_or]
      exact measurableSet_goodRaw.preimage hg
  have htime : Measurable (fun z : X => goodsStagePosition γ z.1.1 m z.1.2 budget z.2 stage - z.1.2) :=
    (measurable_of_countable (fun a : ℕ × ℕ => a.1 - a.2)).comp
      (hpos.prodMk measurable_fst.snd)
  exact Measurable.ite ((measurableSet_le hpos hh).inter hbranch)
    (measurable_inr.comp (htime.prodMk measurable_const)) measurable_const

/-- Running from an arbitrary physical entry is causal in the consumed private ranks. -/
theorem runFrom_running_prefix {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (start : RunState n) {t d : ℕ} {h : History n}
    {transcript : QueryHistory n} {seed seed' : Seed}
    (ht : p.runFrom profile policy seed start t = .running h transcript d)
    (hprefix : Replay.seedPrefix d seed = Replay.seedPrefix d seed') :
    p.runFrom profile policy seed' start t = .running h transcript d := by
  induction t generalizing d h transcript with
  | zero => exact ht
  | succ t ih =>
    rw [Protocol.runFrom] at ht ⊢
    cases hprev : p.runFrom profile policy seed start t with
    | returned => rw [hprev, Protocol.advance] at ht; cases ht
    | running h₀ tr₀ d₀ =>
      rw [hprev, Protocol.advance] at ht
      cases hstep : p.next h₀ with
      | inl q =>
        cases q <;> rw [hstep] at ht <;> cases ht <;>
          rw [ih hprev hprefix, Protocol.advance, hstep]
      | inr action =>
        cases action with
        | inr D => rw [hstep] at ht; cases ht
        | inl u =>
          cases u
          rw [hstep] at ht
          cases ht
          have hshort : Replay.seedPrefix d₀ seed = Replay.seedPrefix d₀ seed' :=
            funext fun i => congrFun hprefix ⟨i.val, i.isLt.trans (Nat.lt_succ_self _)⟩
          have hd : seed d₀ = seed' d₀ := congrFun hprefix ⟨d₀, Nat.lt_succ_self _⟩
          rw [ih hprev hshort, Protocol.advance, hstep, hd]

/-- Rank-cell ownership is the physical grid's right-open convention. -/
theorem grid_cell_points_eq_ownedCell {m : ℕ} (raw : Fin m → Point) (j : Fin (m + 1)) :
    (Grid.cell (GridCells.grid raw) j).points = GridCells.ownedCell raw j := by
  simpa only [GridStage.cells, Grid.cell, Nat.add_right_cancel_iff] using GridStage.cells_points raw j

/-- Non-endpoint boundaries in the sampled grid were recorded by physical cuts. -/
theorem gridTrace_fromCuts {k m : ℕ} (hk : 0 < k) (policy : CutPolicy k) (h : History k)
    (qh : QueryHistory k) (ranks : Fin m → GridStage.Ranks) :
    let tr := GridStage.trace hk policy h qh m ranks
    let G := GridCells.grid tr.raw
    ∀ t, G t ≠ 0 → G t ≠ 1 → tr.history.HasCut (G t) := by
  dsimp only
  intro t hzero hone
  have h0 : t.val ≠ 0 := by
    intro h0
    have h : t = 0 := Fin.ext h0
    exact hzero (h ▸ GridCells.grid_zero _)
  have hl : t.val ≠ m + 1 := by
    intro h1
    have h : t = Fin.last (m + 1) := Fin.ext h1
    exact hone (h ▸ GridCells.grid_last _)
  let i : Fin m := ⟨t.val - 1, by have := t.isLt; omega⟩
  have e : i.succ.castSucc = t := by
    apply Fin.ext
    change t.val - 1 + 1 = t.val
    omega
  rw [← e]
  exact GridStage.trace_grid_fromCuts hk policy h qh ranks i

private theorem drawCursor_le_of_running {k : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d t : ℕ)
    {H : History k} {Q : QueryHistory k} {cursor : ℕ}
    (hr : p.runFrom profile policy seed (.running h qh d) t = .running H Q cursor) : d ≤ cursor := by
  induction t generalizing H Q cursor with
  | zero => cases hr; exact le_rfl
  | succ t ih =>
    rw [Protocol.runFrom] at hr
    cases hprev : p.runFrom profile policy seed (.running h qh d) t with
    | returned => rw [hprev, Protocol.advance] at hr; cases hr
    | running Hp Qp c =>
      have hc := ih hprev
      rw [hprev, Protocol.advance] at hr
      cases he : p.next Hp with
      | inl q => cases q <;> rw [he] at hr <;> cases hr <;> exact hc
      | inr a =>
        cases a with
        | inr _ => rw [he] at hr; cases hr
        | inl _ => rw [he] at hr; cases hr; exact hc.trans (Nat.le_succ _)

/-- A physical run has at most one mark just before consuming a specified
private rank, even if several query steps share the same draw cursor. -/
theorem unique_preDraw_mark {k : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (start : RunState k) (d : ℕ)
    {t t' : ℕ} {H H' : History k} {Q Q' : QueryHistory k}
    (ha : p.runFrom profile policy seed start t = .running H Q d)
    (hb : p.runFrom profile policy seed start t' = .running H' Q' d)
    (hdraw : p.next H = .inr (.inl ())) (hdraw' : p.next H' = .inr (.inl ())) :
    t = t' ∧ H = H' ∧ Q = Q' := by
  have step (s u : ℕ) (hs : s < u) (Hs Hu : History k) (Qs Qu : QueryHistory k)
      (h₁ : p.runFrom profile policy seed start s = .running Hs Qs d)
      (h₂ : p.runFrom profile policy seed start u = .running Hu Qu d)
      (hd : p.next Hs = .inr (.inl ())) : False := by
    have he : u = (s + 1) + (u - (s + 1)) := by omega
    nth_rewrite 1 [he] at h₂
    rw [trialRunFrom_add, Protocol.runFrom, h₁, Protocol.advance, hd] at h₂
    have := drawCursor_le_of_running p profile policy seed _ _ (d + 1) _ h₂
    omega
  have ht : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · exact (step t t' h H H' Q Q' ha hb hdraw).elim
    · exact h
    · exact (step t' t h H' H Q' Q hb ha hdraw').elim
  subst t'
  obtain ⟨hh, hq, _⟩ := RunState.running.inj (ha.symm.trans hb)
  exact ⟨rfl, hh, hq⟩

/-- The probe ranks are drawn immediately after the grid and the reference row. -/
def burntProbeDrawStart (m entry : ℕ) : ℕ := entry + 3 * m + 1 + (m + 1)

def burntProbeFrame {k : ℕ} (cfg : BurntListStage.Config k) (a : ℝ) (m entry : ℕ)
    (h : History k) : ProbeFrame k (m + 1) cfg.cap :=
  let start := burntProbeDrawStart m entry
  (a, GridCells.grid (observedGridCuts m entry h), observedDrawBlock cfg.cap start h,
    start + cfg.cap, h)

def burntProbeArguments {k : ℕ} (cfg : BurntListStage.Config k) (m : ℕ)
    (z : (ℝ × ℕ) × History k) : (Fin (m + 1) → ℝ) × ProbeFrame k (m + 1) cfg.cap :=
  (observedReferenceMass m z.1.2 z.2, burntProbeFrame cfg z.1.1 m z.1.2 z.2)

set_option maxHeartbeats 500000 in
-- Measure the primitive arguments before applying the verified probe controller.
private theorem measurable_burntProbeArguments {k : ℕ} (cfg : BurntListStage.Config k) (m : ℕ) :
    Measurable (burntProbeArguments cfg m) := by
  let X := (ℝ × ℕ) × History k
  have hm : Measurable (fun z : X => (z.1.2, z.2)) := measurable_fst.snd.prodMk measurable_snd
  have hr : Measurable (fun z : X => observedReferenceMass m z.1.2 z.2) :=
    (measurable_observedReferenceMass m).comp hm
  have hg : Measurable (fun z : X => GridCells.grid (observedGridCuts m z.1.2 z.2)) :=
    GridCells.measurable_grid.comp ((measurable_observedGridCuts m).comp hm)
  have ht : Measurable (fun z : X => burntProbeDrawStart m z.1.2) :=
    (measurable_of_countable (burntProbeDrawStart m)).comp measurable_fst.snd
  have hd : Measurable (fun z : X => observedDrawBlock cfg.cap (burntProbeDrawStart m z.1.2) z.2) :=
    (measurable_observedDrawBlock _).comp (ht.prodMk measurable_snd)
  have hs : Measurable (fun z : X => burntProbeDrawStart m z.1.2 + cfg.cap) :=
    (measurable_of_countable (fun j : ℕ => j + cfg.cap)).comp ht
  have hh : Measurable (Prod.snd : X → History k) := measurable_snd
  have ha : Measurable (fun z : X => z.1.1) := measurable_fst.fst
  have hframe : Measurable (fun z : X => burntProbeFrame cfg z.1.1 m z.1.2 z.2) := by
    unfold burntProbeFrame
    have htime : Measurable (fun z : X => (burntProbeDrawStart m z.1.2 + cfg.cap, z.2)) :=
      hs.prodMk hh
    have block : Measurable (fun z : X => (observedDrawBlock cfg.cap (burntProbeDrawStart m z.1.2) z.2,
        burntProbeDrawStart m z.1.2 + cfg.cap, z.2)) := hd.prodMk htime
    exact ha.prodMk (hg.prodMk block)
  exact hr.prodMk hframe

def burntProbeAt {k : ℕ} (cfg : BurntListStage.Config k) (a : ℝ) (m entry : ℕ)
    (h : History k) : ProbeSweepResult k (m + 1) :=
  let z := burntProbeArguments cfg m ((a, entry), h)
  burntListProbe cfg z.1 z.2

set_option maxHeartbeats 500000 in
-- Do not unfold the sweep when specializing the measurable argument map.
theorem measurable_burntProbeAt {k : ℕ} (cfg : BurntListStage.Config k) (m : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k => burntProbeAt cfg z.1.1 m z.1.2 z.2) := by
  let X := (ℝ × ℕ) × History k
  let inner (z : (Fin (m + 1) → ℝ) × ProbeFrame k (m + 1) cfg.cap) : ProbeSweepResult k (m + 1) :=
    burntListProbe cfg z.1 z.2
  have h_inner : Measurable inner := measurable_burntListProbe (k := k) (b := m + 1) cfg
  have h : Measurable (inner ∘ burntProbeArguments cfg m) :=
    h_inner.comp (measurable_burntProbeArguments cfg m)
  have e : (fun z : X => burntProbeAt cfg z.1.1 m z.1.2 z.2) =
      inner ∘ burntProbeArguments cfg m := rfl
  rw [e]
  exact h

abbrev BurntTailInput (k m : ℕ) :=
  (Fin m → Point) × (ℕ × (RepairData k (m + 1) × History k))

def burntTailStart {k m : ℕ} (budget : ℕ) (z : BurntTailInput k m) :
    ℕ × RepairWork k (m + 1) budget :=
  let base := z.2.1
  (base + 2 * budget, 0, GridCells.grid z.1,
    repairPairs (observedDrawBlock (2 * budget) base z.2.2.2), z.2.2.1)

theorem measurable_burntTailStart {k m : ℕ} (budget : ℕ) :
    Measurable (burntTailStart (k := k) (m := m) budget) := by
  have hb : Measurable (fun z : BurntTailInput k m => z.2.1 + 2 * budget) :=
    (measurable_of_countable (fun d : ℕ => d + 2 * budget)).comp measurable_snd.fst
  have hg := (GridCells.measurable_grid (n := m)).comp
    (measurable_fst : Measurable (Prod.fst : BurntTailInput k m → _))
  have hd := measurable_repairPairs.comp ((measurable_observedDrawBlock (2 * budget)).comp
    (measurable_snd.fst.prodMk (measurable_snd.snd.snd :
      Measurable (fun z : BurntTailInput k m => z.2.2.2))))
  exact hb.prodMk (measurable_const.prodMk (hg.prodMk (hd.prodMk measurable_snd.snd.fst)))

def burntTailSnapshot {k m : ℕ} (budget : ℕ) (z : BurntTailInput k m) :
    ℕ × RepairWork k (m + 1) budget :=
  let s := burntTailStart budget z
  (s.1, Calls.scan (repairStep .burntCake) s.1 s.2 z.2.2.2)

theorem measurable_burntTailSnapshot {k m : ℕ} (budget : ℕ) :
    Measurable (burntTailSnapshot (k := k) (m := m) budget) := by
  have hs := measurable_burntTailStart (k := k) (m := m) budget
  have hscan := Calls.measurable_scan (repairStep .burntCake)
    (measurable_repairStep (k := k) (b := m + 1) (budget := budget) .burntCake)
  exact hs.fst.prodMk (hscan.comp (hs.prodMk measurable_snd.snd.snd))

def burntTailSuggestions {k m : ℕ} (budget : ℕ) (z : BurntTailInput k m) :
    SuggestionPhaseInput k m :=
  let s := burntTailSnapshot budget z
  ((s.1 + s.2.1, z.1, s.2.2.2.2), z.2.2.2)

theorem measurable_burntTailSuggestions {k m : ℕ} (budget : ℕ) :
    Measurable (burntTailSuggestions (k := k) (m := m) budget) := by
  have hs := measurable_burntTailSnapshot (k := k) (m := m) budget
  have ht := (measurable_of_countable (fun a : ℕ × ℕ => a.1 + a.2)).comp
    (hs.fst.prodMk hs.snd.fst)
  exact (ht.prodMk (measurable_fst.prodMk hs.snd.snd.snd.snd)).prodMk measurable_snd.snd.snd

def burntTailCommand {k m : ℕ} (hk : 0 < k) (p c : Point) (budget : ℕ)
    (z : BurntTailInput k m) : Step k :=
  let s := burntTailSnapshot budget z
  afterListsCommand ((z.2.2.2.1, s.1), s.2.action .burntCake,
    suggestionsNext hk .burntCake p c (fun _ => frontStop) (burntTailSuggestions budget z))

private theorem measurable_burntTailCommand {k m : ℕ} (hk : 0 < k) (p c : Point) (budget : ℕ) :
    Measurable (burntTailCommand (m := m) hk p c budget) := by
  have hs := measurable_burntTailSnapshot (k := k) (m := m) budget
  have hh := measurable_historyLength.comp
    (measurable_snd.snd.snd : Measurable (fun z : BurntTailInput k m => z.2.2.2))
  have ha := (measurable_repairWork_action (k := k) (b := m + 1) (budget := budget)
    .burntCake).comp hs.snd
  have hc := (measurable_suggestionsNext (m := m) hk .burntCake p c
    (later := fun _ => frontStop) measurable_const).comp (measurable_burntTailSuggestions budget)
  exact measurable_afterListsCommand.comp ((hh.prodMk hs.fst).prodMk (ha.prodMk hc))

def burntTailInputAt {k : ℕ} (cfg : BurntListStage.Config k) (m entry : ℕ)
    (h : History k) (retained : ℕ × RepairData k (m + 1)) : BurntTailInput k m :=
  (observedGridCuts m entry h, burntProbeDrawStart m entry + cfg.cap + retained.1, retained.2, h)

private theorem measurable_burntTailInputAt {k : ℕ} (cfg : BurntListStage.Config k) (m : ℕ) :
    Measurable (fun z : (ℕ × History k) × (ℕ × RepairData k (m + 1)) =>
      burntTailInputAt cfg m z.1.1 z.1.2 z.2) := by
  have hg := (measurable_observedGridCuts (k := k) m).comp
    (measurable_fst : Measurable (Prod.fst : (ℕ × History k) × (ℕ × RepairData k (m + 1)) → _))
  have ht : Measurable (fun z : (ℕ × History k) × (ℕ × RepairData k (m + 1)) =>
      burntProbeDrawStart m z.1.1 + cfg.cap + z.2.1) :=
    (measurable_of_countable (fun a : ℕ × ℕ => burntProbeDrawStart m a.1 + cfg.cap + a.2)).comp
      (measurable_fst.fst.prodMk measurable_snd.fst)
  exact hg.prodMk (ht.prodMk (measurable_snd.snd.prodMk measurable_fst.snd))

def burntTrialAfterFront {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point)
    (a : ℝ) (m entry budget : ℕ) (h : History k) : Step k :=
  if h.1 < burntProbeDrawStart m entry + cfg.cap then .inr (.inl ())
  else
    (burntProbeAt cfg a m entry h).elim (fun _ => frontStop)
      (Sum.elim (fun q => .inl (.inl q))
        (fun ret => burntTailCommand cfg.agents_pos p c budget (burntTailInputAt cfg m entry h ret)))

set_option maxHeartbeats 2200000 in
-- The history supplies both a cap-aware probe result and a joint measurable tail input.
theorem measurable_burntTrialAfterFront {k : ℕ} (cfg : BurntListStage.Config k)
    (p c : Point) (m budget : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k => burntTrialAfterFront cfg p c z.1.1 m z.1.2 budget z.2) := by
  let X := (ℝ × ℕ) × History k
  have hh : Measurable (fun z : X => z.2.1) := measurable_historyLength.comp measurable_snd
  have ht : Measurable (fun z : X => burntProbeDrawStart m z.1.2 + cfg.cap) :=
    (measurable_of_countable (fun e : ℕ => burntProbeDrawStart m e + cfg.cap)).comp measurable_fst.snd
  let act (z : X × ProbeSweepResult k (m + 1)) : Step k :=
    z.2.elim (fun _ => frontStop) (Sum.elim (fun q => .inl (.inl q)) (fun ret =>
      burntTailCommand cfg.agents_pos p c budget (burntTailInputAt cfg m z.1.1.2 z.1.2 ret)))
  have htail : Measurable (fun z : X × (ℕ × RepairData k (m + 1)) =>
      burntTailCommand cfg.agents_pos p c budget (burntTailInputAt cfg m z.1.1.2 z.1.2 z.2)) :=
    (measurable_burntTailCommand cfg.agents_pos p c budget).comp
      ((measurable_burntTailInputAt cfg m).comp
        ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd))
  have ha : Measurable act := Replay.measurable_prod_sum measurable_const
    (Replay.measurable_prod_sum (measurable_inl.comp (measurable_inl.comp measurable_snd)) htail)
  exact Measurable.ite (measurableSet_lt hh ht) measurable_const
    (ha.comp (measurable_id.prodMk (measurable_burntProbeAt cfg m)))

/-- Physical burnt observations. Unused private ranks are padded and unused paid slots are skipped. -/
def burntTrialNext {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point)
    (a : ℝ) (m entry budget : ℕ) (h : History k) : Step k :=
  (frontAction cfg.agents_pos m entry h).elim
    (fun _ => burntTrialAfterFront cfg p c a m entry budget h) id

set_option maxHeartbeats 1600000 in
-- Elaborate the measurable history and all nested stage commands.
theorem measurable_burntTrialNext {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point)
    (m budget : ℕ) :
    Measurable (fun z : (ℝ × ℕ) × History k => burntTrialNext cfg p c z.1.1 m z.1.2 budget z.2) := by
  let X := (ℝ × ℕ) × History k
  have hfront : Measurable (fun z : X => frontAction cfg.agents_pos m z.1.2 z.2) :=
    (measurable_frontAction cfg.agents_pos m).comp (measurable_fst.snd.prodMk measurable_snd)
  have hread : Measurable (fun z : X × (Unit ⊕ Step k) => z.2.elim
      (fun _ => burntTrialAfterFront cfg p c z.1.1.1 m z.1.1.2 budget z.1.2) id) :=
    Replay.measurable_prod_sum
      ((measurable_burntTrialAfterFront cfg p c m budget).comp measurable_fst) measurable_snd
  exact hread.comp (measurable_id.prodMk hfront)

set_option maxHeartbeats 1200000 in
-- Specialize the jointly measurable action to its fixed entry parameters.
def burntObservation {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point) (a : ℝ)
    (m entry budget : ℕ) : Protocol k where
  next := burntTrialNext cfg p c a m entry budget
  measurable_next := by
    have args : Measurable (fun h : History k => ((a, entry), h)) :=
      measurable_const.prodMk measurable_id
    exact (measurable_burntTrialNext cfg p c m budget).comp args

set_option maxHeartbeats 1600000 in
-- The repair decoder retains the original ordered grid.
private theorem burntTailCommand_legal {k m : ℕ} (hk : 0 < k) (p c : Point) (budget : ℕ)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (z : BurntTailInput k m) (hg : GridStage.GoodRaw z.1) :
    CommandLegal profile (burntTailCommand hk p c budget z) := by
  let s := (burntTailSnapshot budget z).2
  have hsame : s.2.1 = GridCells.grid z.1 := repairScan_keepsGrid .burntCake _ _ _
  have hG : Grid.Valid s.2.1 := hsame.symm ▸ sampledGrid_valid _ hg
  simp only [burntTailCommand, afterListsCommand]
  split_ifs
  · trivial
  · cases ha : s.action .burntCake with
    | inl _ => exact suggestionsNext_legal hk .burntCake p c profile hn _ hg _ (fun _ => True.intro)
    | inr q => exact s.action_legal .burntCake hG ha

set_option maxHeartbeats 1600000 in
-- Elaborate the measurable history and all nested stage commands.
theorem burntTrialNext_legal {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point) (a : ℝ)
    (m entry budget : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (h : History k) :
    CommandLegal profile (burntTrialNext cfg p c a m entry budget h) := by
  have hfront := frontAction_legal cfg.agents_pos m entry profile hn h
  cases hf : frontAction cfg.agents_pos m entry h with
  | inr cmd =>
    rw [hf] at hfront
    simpa [burntTrialNext, hf] using hfront
  | inl _ =>
    rw [hf] at hfront
    have hg : GridStage.GoodRaw (observedGridCuts m entry h) := hfront
    simp only [burntTrialNext, hf, Sum.elim_inl, burntTrialAfterFront]
    split_ifs
    · trivial
    · cases ha : burntProbeAt cfg a m entry h with
      | inl _ => trivial
      | inr x =>
        cases x with
        | inl req =>
          exact probeSweep_eval_ordered cfg (cfg.cap + 1)
            (burntProbeFrame cfg a m entry h, burntInitialState (observedReferenceMass m entry h)) ha
        | inr ret =>
          exact burntTailCommand_legal cfg.agents_pos p c budget profile hn
            (burntTailInputAt cfg m entry h ret) hg

private def burntCandidateFrom {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point)
    (m budget : ℕ) (i : Agent k) (z : (ℕ × History k) × ProbeSweepResult k (m + 1)) :
    Unit ⊕ (Fin (m + 1) × ℝ) :=
  z.2.elim (fun _ => .inl ()) (Sum.elim (fun _ => .inl ()) (fun ret =>
    suggestCandidate p c (burntTailSuggestions budget (burntTailInputAt cfg m z.1.1 z.1.2 ret)) i))

set_option maxHeartbeats 1200000 in
-- The post-probe decoder operates on the finite measured probe result.
private theorem measurable_burntCandidateFrom {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point)
    (m budget : ℕ) (i : Agent k) : Measurable (burntCandidateFrom cfg p c m budget i) := by
  let X := ℕ × History k
  let Ret := ℕ × RepairData k (m + 1)
  let Out := Unit ⊕ (Fin (m + 1) × ℝ)
  have hargs : Measurable (fun z : X × Ret => burntTailInputAt cfg m z.1.1 z.1.2 z.2) :=
    measurable_burntTailInputAt cfg m
  have hphase : Measurable (fun z : X × Ret =>
      burntTailSuggestions budget (burntTailInputAt cfg m z.1.1 z.1.2 z.2)) :=
    (measurable_burntTailSuggestions (k := k) (m := m) budget).comp hargs
  have htail : Measurable (fun z : X × Ret =>
      suggestCandidate p c (burntTailSuggestions budget (burntTailInputAt cfg m z.1.1 z.1.2 z.2)) i) :=
    (measurable_suggestCandidate (k := k) (m := m) p c i).comp hphase
  have hnone : Measurable (fun (_ : X × EvalQuery k) => (.inl () : Out)) := measurable_const
  have hblocked : Measurable (fun (_ : X × Unit) => (.inl () : Out)) := measurable_const
  unfold burntCandidateFrom
  exact Replay.measurable_prod_sum hblocked (Replay.measurable_prod_sum hnone htail)

/-- Decode only values recorded by the burnt controller after it reaches the repair handoff. -/
def burntCandidate {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point) (a : ℝ)
    (m entry budget : ℕ) (h : History k) (i : Agent k) : Unit ⊕ (Fin (m + 1) × ℝ) :=
  burntCandidateFrom cfg p c m budget i ((entry,h), burntProbeAt cfg a m entry h)

set_option maxHeartbeats 600000 in
-- Combine the measured terminal result with its actual frozen probe entry.
theorem measurable_burntCandidate {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point)
    (m budget : ℕ) (i : Agent k) :
    Measurable (fun z : (ℝ × ℕ) × History k =>
      burntCandidate cfg p c z.1.1 m z.1.2 budget z.2 i) := by
  let X := (ℝ × ℕ) × History k
  let input (z : X) := ((z.1.2,z.2), burntProbeAt cfg z.1.1 m z.1.2 z.2)
  have h : Measurable input := (measurable_fst.snd.prodMk measurable_snd).prodMk
    (measurable_burntProbeAt cfg m)
  change Measurable (burntCandidateFrom cfg p c m budget i ∘ input)
  exact (measurable_burntCandidateFrom cfg p c m budget i).comp h

/-- The same physical front program drives the burnt-specific continuation. -/
theorem burntObservation_eq_front {k : ℕ} (cfg : BurntListStage.Config k) (p c : Point) (a : ℝ)
    (m entry budget : ℕ) :
    burntObservation cfg p c a m entry budget =
      frontProtocol cfg.agents_pos m entry (burntTrialAfterFront cfg p c a m entry budget)
        ((measurable_burntTrialAfterFront cfg p c m budget).comp
          (show Measurable (fun h : History k => ((a, entry), h)) from measurable_const.prodMk measurable_id)) := rfl

end RandomizedProportionalCake.Upper.TrialReplay
