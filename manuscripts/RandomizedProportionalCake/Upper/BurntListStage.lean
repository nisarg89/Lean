import RandomizedProportionalCake.Upper.ProbeBatchReplay
import Mathlib.Probability.Independence.InfinitePi

/-!
# Bounded burnt list stage

A cell probes sizes `1, 2, 4, ...`; its whole next batch must fit before it
spends any queries. The slice starts at the cumulative probe spend (seed
index zero is the start of this stage). Rows are chronological. Retained
rows come from the successful batch alone, sorted by measured cost then
agent index. The existing `ProbeSelection` order and `ProbeStage` rows,
`ProbeSchedule` accounting, and `ProbeBatchReplay` fixed-block law fit this
stage; `OrderedPrefix` handles ordered sets, not observed query rows.
-/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.BurntListStage

open FairDivision.Cake

open MeasureTheory Set
open scoped ENNReal

abbrev Row (k : ℕ) := EvalQuery k × ℝ

structure Cell where
  left : Point
  right : Point
  ordered : left ≤ right

structure Config (k : ℕ) where
  δ : ℝ
  delta_nonneg : 0 ≤ δ
  delta_le_one : δ ≤ 1
  agents_pos : 0 < k
  a : ℝ
  γ : ℝ

def Config.cap {k : ℕ} (cfg : Config k) : ℕ := ProbePool.probeCap cfg.δ k

structure Cursor {k : ℕ} (cfg : Config k) where
  used : Finset (Agent k)
  spent : ℕ
  used_le : used.card ≤ spent
  fits : spent ≤ cfg.cap

def Cursor.initial {k : ℕ} (cfg : Config k) : Cursor cfg := ⟨∅, 0, by simp, Nat.zero_le _⟩

def slice (seed : Seed) (start size : ℕ) : ProbeBatchReplay.Ranks size :=
  fun j => seed (start+j.val)

private theorem charge_succ (i : ℕ) :
    ProbeSchedule.chargeBefore (i+1) = ProbeSchedule.chargeBefore i + 4*2^i := by
  rw [ProbeSchedule.chargeBefore_eq_sum (i+1), Finset.sum_range_succ,
    ← ProbeSchedule.chargeBefore_eq_sum i]

private theorem charge_zero : ProbeSchedule.chargeBefore 0 = 0 := by
  simp [ProbeSchedule.chargeBefore]

structure Input {k : ℕ} (cfg : Config k) where
  cursor : Cursor cfg
  cell : Cell
  profile : Profile k
  seed : Seed

variable {k : ℕ} {cfg : Config k}

def Input.spentAt (x : Input cfg) (i : ℕ) : ℕ := x.cursor.spent + ProbeSchedule.chargeBefore i

theorem Input.spentAt_succ (x : Input cfg) (i : ℕ) :
    x.spentAt (i+1) = x.spentAt i + 4*2^i := by
  simp [Input.spentAt, charge_succ, Nat.add_assoc]

def Input.context (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1) ≤ cfg.cap) :
    ProbeStage.Context k (2^i) where
  left := x.cell.left
  right := x.cell.right
  ordered := x.cell.ordered
  listed := x.cursor.used
  δ := cfg.δ
  delta_nonneg := cfg.delta_nonneg
  delta_le_one := cfg.delta_le_one
  agents_pos := cfg.agents_pos
  size_pos := by positivity
  spent := x.spentAt i
  listed_le := x.cursor.used_le.trans (Nat.le_add_right _ _)
  reserved := x.spentAt_succ i ▸ hg

def Input.cost (x : Input cfg) (j : Agent k) : ℝ :=
  (x.profile j).eval x.cell.left x.cell.right

def Input.batch (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1) ≤ cfg.cap) :
    ProbeStage.Batch k (2^i) :=
  ProbeBatchReplay.run (x.context i hg) x.cost (slice x.seed (x.spentAt i) (2^i))

def Input.decision (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1) ≤ cfg.cap) : Bool :=
  (x.batch i hg).decision cfg.a cfg.γ (by positivity)

/-- Every retry records rejection from the actual batch, not merely a failed flag. -/
inductive Attempts (x : Input cfg) : ℕ → Type
  | blocked (i : ℕ) (hfit : x.spentAt i ≤ cfg.cap)
      (hover : cfg.cap < x.spentAt (i+1)) : Attempts x i
  | accepted (i : ℕ) (hg : x.spentAt (i+1) ≤ cfg.cap)
      (ha : x.decision i hg = true) : Attempts x i
  | retry (i : ℕ) (hg : x.spentAt (i+1) ≤ cfg.cap)
      (hf : x.decision i hg = false) (tail : Attempts x (i+1)) : Attempts x i

def runAttempts (x : Input cfg) (i : ℕ) (hfit : x.spentAt i ≤ cfg.cap) : Attempts x i :=
  if hg : x.spentAt (i+1) ≤ cfg.cap then
    if ha : x.decision i hg = true then .accepted i hg ha
    else .retry i hg (Bool.eq_false_iff.mpr ha) (runAttempts x (i+1) hg)
  else .blocked i hfit (lt_of_not_ge hg)
termination_by cfg.cap - x.spentAt i
decreasing_by
  have hp : 0 < 4*2^i := by positivity
  rw [x.spentAt_succ i] at hg ⊢
  omega

def Attempts.schedule {x : Input cfg} : {i : ℕ} → Attempts x i → ProbeSchedule.Trace cfg.cap
  | _, .blocked i hfit hover => .blocked x.cursor.spent i hfit hover
  | _, .accepted i hg _ => .accepted x.cursor.spent i hg
  | _, .retry _ _ _ rest => rest.schedule

def Attempts.rows {x : Input cfg} : {i : ℕ} → Attempts x i → List (Row k)
  | _, .blocked .. => []
  | _, .accepted i hg _ => (x.batch i hg).rows
  | _, .retry i hg _ rest => (x.batch i hg).rows ++ rest.rows

def cheapest {h : ℕ} (b : ProbeStage.Batch k h) : List (Row k) :=
  List.ofFn fun j : Fin h => b.row (b.order ⟨j.val, by have hj := j.isLt; omega⟩)

theorem cheapest_length {h : ℕ} (b : ProbeStage.Batch k h) : (cheapest b).length = h := by
  simp [cheapest]

theorem cheapest_observed {h : ℕ} (b : ProbeStage.Batch k h) {r : Row k} (hr : r ∈ cheapest b) :
    r ∈ b.rows := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  exact List.mem_ofFn.mpr ⟨b.order ⟨j.val, by have hj := j.isLt; omega⟩, rfl⟩

def Attempts.kept {x : Input cfg} : {i : ℕ} → Attempts x i → Option (List (Row k))
  | _, .blocked .. => none
  | _, .accepted i hg _ => some (cheapest (x.batch i hg))
  | _, .retry _ _ _ rest => rest.kept

def roster (rows : List (Row k)) : Finset (Agent k) := (rows.map fun r => r.1.1).toFinset

theorem Attempts.spend_eq {x : Input cfg} {i : ℕ} (t : Attempts x i) :
    x.spentAt i + t.rows.length = t.schedule.actualAfter := by
  induction t with
  | blocked =>
    simp [Attempts.rows, Attempts.schedule, ProbeSchedule.Trace.actualAfter, Input.spentAt]
  | accepted i hg ha =>
    simp [Attempts.rows, Attempts.schedule, ProbeSchedule.Trace.actualAfter, ProbeStage.Batch.rows,
      Input.spentAt, charge_succ, Nat.add_assoc]
  | retry i hg hf tail ih =>
    simpa [Attempts.rows, Attempts.schedule, ProbeStage.Batch.rows, Nat.add_assoc, x.spentAt_succ i]
      using ih

private theorem batch_avoids {x : Input cfg} {i : ℕ} {hg : x.spentAt (i+1) ≤ cfg.cap}
    {r : Row k} (hr : r ∈ (x.batch i hg).rows) : r.1.1 ∉ x.cursor.used := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  exact (x.context i hg).picked_not_listed _ j

theorem Attempts.kept_valid {x : Input cfg} {i : ℕ} (t : Attempts x i) {out : List (Row k)}
    (ho : t.kept = some out) :
    (∀ r ∈ out, r ∈ t.rows) ∧ Disjoint (roster out) x.cursor.used ∧ out.length ≤ t.rows.length := by
  induction t with
  | blocked => simp [Attempts.kept] at ho
  | accepted i hg ha =>
    have he : cheapest (x.batch i hg) = out := Option.some.inj ho
    subst out
    refine ⟨fun r hr => cheapest_observed _ hr, Finset.disjoint_left.2 ?_, ?_⟩
    · intro a ha' hu
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha')
      exact batch_avoids (cheapest_observed _ hr) hu
    · change (cheapest (x.batch i hg)).length ≤ (x.batch i hg).rows.length
      simp [cheapest_length, ProbeStage.Batch.rows]
  | retry i hg hf tail ih =>
    obtain ⟨hm, hd, hc⟩ := ih ho
    exact ⟨fun r hr => List.mem_append_right _ (hm r hr), hd, by
      simpa [Attempts.rows] using Nat.le_add_left _ _ |>.trans' hc⟩

theorem cheapest_distinct {h : ℕ} (b : ProbeStage.Batch k h) :
    ((cheapest b).map fun r => r.1.1).Nodup := by
  rw [cheapest, List.map_ofFn]
  apply List.nodup_ofFn_ofInjective
  intro i j he
  have hs := b.order.injective (b.picked.injective he)
  exact Fin.ext (congrArg (fun u : Fin (4*h) => u.val) hs)

theorem cheapest_le_selected {h : ℕ} (b : ProbeStage.Batch k h) (hh : 0 < h)
    {r : Row k} (hr : r ∈ cheapest b) :
    r.2 ≤ ProbeSelection.selectedCost b.observed b.order hh := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  have hj := j.isLt
  have h₁ : j.val < 4*h := by omega
  have h₂ : h-1 < 4*h := by omega
  have hle : (⟨j.val, h₁⟩ : Fin (4*h)) ≤ ⟨h-1, h₂⟩ := by
    change j.val ≤ h-1
    omega
  exact (FiniteSorting.sortSlots_cost_mono b.observed b.picked) hle

theorem Attempts.kept_cheapest {x : Input cfg} {i : ℕ} (t : Attempts x i) {out : List (Row k)}
    (ho : t.kept = some out) :
    (∃ j : ℕ, out.length = 2^j) ∧ ((out.map fun r => r.1.1).Nodup) ∧
      ∀ r ∈ out, r.2 ≤ ProbeSelection.threshold cfg.a cfg.γ out.length := by
  induction t with
  | blocked => simp [Attempts.kept] at ho
  | accepted i hg ha =>
    have he : cheapest (x.batch i hg) = out := Option.some.inj ho
    subst out
    refine ⟨⟨i, cheapest_length _⟩, cheapest_distinct _, ?_⟩
    intro r hr
    have hs := ((x.batch i hg).decision_iff cfg.a cfg.γ (by positivity)).1 ha
    rw [cheapest_length]
    exact (cheapest_le_selected _ (by positivity) hr).trans hs
  | retry _ _ _ _ ih => exact ih ho

theorem Attempts.blocked_of_kept_none {x : Input cfg} {i : ℕ} (t : Attempts x i)
    (ho : t.kept = none) : t.schedule.status t.schedule.largest = .blocked := by
  induction t with
  | blocked =>
    simp [Attempts.schedule, ProbeSchedule.Trace.status, ProbeSchedule.Trace.largest,
      ProbeSchedule.statusUntil]
  | accepted => simp [Attempts.kept] at ho
  | retry _ _ _ _ ih => exact ih ho

private theorem status_not_failed_at_or_after {i j : ℕ} (hij : i ≤ j)
    (s : ProbeSchedule.BatchStatus) (hs : s ≠ .failed) :
    ProbeSchedule.statusUntil i s (2^j) ≠ .failed := by
  have hn : ¬ ∃ u < i, (2:ℕ)^j = 2^u := by
    rintro ⟨u, hu, he⟩
    exact (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (hu.trans_le hij)).ne he.symm
  rw [ProbeSchedule.statusUntil, ite_eq_right hn]
  split <;> simp_all

theorem Attempts.failure_record {x : Input cfg} {i : ℕ} (t : Attempts x i) {j : ℕ}
    (hij : i ≤ j) (hf : t.schedule.status (2^j) = .failed) :
    ∃ hg : x.spentAt (j+1) ≤ cfg.cap, x.decision j hg = false := by
  induction t with
  | blocked => exact (status_not_failed_at_or_after hij .blocked (by decide) hf).elim
  | accepted => exact (status_not_failed_at_or_after hij .accepted (by decide) hf).elim
  | retry i hg he _ ih =>
    by_cases hi : j = i
    · subst j
      exact ⟨hg, he⟩
    · exact ih (by omega) hf

theorem Attempts.predecessor_record {x : Input cfg} (t : Attempts x 0) (j : ℕ)
    (hr : t.schedule.status (2^(j+1)) ≠ .unreached) :
    ∃ hg : x.spentAt (j+1) ≤ cfg.cap, x.decision j hg = false :=
  t.failure_record (Nat.zero_le _) (ProbeSchedule.predecessor_failure t.schedule (2^j)
    (by simpa [pow_succ, Nat.mul_comm] using hr))

theorem Attempts.spend_zero {x : Input cfg} (t : Attempts x 0) :
    x.cursor.spent + t.rows.length = t.schedule.actualAfter := by
  simpa [Input.spentAt, charge_zero] using t.spend_eq

/-- Advance the physical spend, retaining only the owners kept by this cell. -/
def Attempts.advance {x : Input cfg} (t : Attempts x 0) (out : List (Row k))
    (ho : t.kept = some out) : Cursor cfg where
  used := x.cursor.used ∪ roster out
  spent := t.schedule.actualAfter
  used_le := by
    have hc : (roster out).card ≤ out.length := by
      simpa [roster] using (List.toFinset_card_le (out.map fun r => r.1.1))
    calc
      _ ≤ x.cursor.used.card + (roster out).card := Finset.card_union_le _ _
      _ ≤ x.cursor.spent + t.rows.length :=
        Nat.add_le_add x.cursor.used_le (hc.trans (t.kept_valid ho).2.2)
      _ = _ := t.spend_zero
  fits := ProbeSchedule.actual_le_cap t.schedule

structure Result (s : Cursor cfg) (cells : List Cell) where
  lists : List (List (Row k))
  rows : List (Row k)
  traces : List (ProbeSchedule.Trace cfg.cap)
  actualAfter : ℕ
  stopped : Bool
  count_eq : s.spent + rows.length = actualAfter
  cap_ok : actualAfter ≤ cfg.cap
  trace_count : traces.length = cells.length
  complete : stopped = false → lists.length = cells.length
  blocked_seen : stopped = true → ∃ t ∈ traces, t.status t.largest = .blocked
  observed : ∀ l ∈ lists, ∀ r ∈ l, r ∈ rows
  avoids : ∀ l ∈ lists, Disjoint (roster l) s.used
  disjoint : lists.Pairwise (fun l m => Disjoint (roster l) (roster m))
  cheapest_ok : ∀ l ∈ lists, (∃ j : ℕ, l.length = 2^j) ∧ ((l.map fun r => r.1.1).Nodup) ∧
    ∀ r ∈ l, r.2 ≤ ProbeSelection.threshold cfg.a cfg.γ l.length

private def Result.empty (s : Cursor cfg) : Result s [] where
  lists := []
  rows := []
  traces := []
  actualAfter := s.spent
  stopped := false
  count_eq := by simp
  cap_ok := s.fits
  trace_count := rfl
  complete := by simp
  blocked_seen := by simp
  observed := by simp
  avoids := by simp
  disjoint := .nil
  cheapest_ok := by simp

private def Result.block {x : Input cfg} (t : Attempts x 0) (ho : t.kept = none)
    (rest : List Cell) : Result x.cursor (x.cell :: rest) where
  lists := []
  rows := t.rows
  traces := t.schedule :: List.replicate rest.length
    (.unreached t.schedule.actualAfter (ProbeSchedule.actual_le_cap t.schedule))
  actualAfter := t.schedule.actualAfter
  stopped := true
  count_eq := t.spend_zero
  cap_ok := ProbeSchedule.actual_le_cap t.schedule
  trace_count := by simp
  complete := by simp
  blocked_seen := fun _ => ⟨t.schedule, by simp, t.blocked_of_kept_none ho⟩
  observed := by simp
  avoids := by simp
  disjoint := .nil
  cheapest_ok := by simp

private def Result.keep {x : Input cfg} (t : Attempts x 0) (out : List (Row k))
    (ho : t.kept = some out) {rest : List Cell} (more : Result (t.advance out ho) rest) :
    Result x.cursor (x.cell :: rest) where
  lists := out :: more.lists
  rows := t.rows ++ more.rows
  traces := t.schedule :: more.traces
  actualAfter := more.actualAfter
  stopped := more.stopped
  count_eq := by
    have ht := t.spend_zero
    have hm : t.schedule.actualAfter + more.rows.length = more.actualAfter := more.count_eq
    simp only [List.length_append]
    omega
  cap_ok := more.cap_ok
  trace_count := by simp [more.trace_count]
  complete := fun h => by simp [more.complete h]
  blocked_seen := fun h => by
    obtain ⟨u, hu, hb⟩ := more.blocked_seen h
    exact ⟨u, List.mem_cons_of_mem _ hu, hb⟩
  observed := by
    intro l hl r hr
    rcases List.mem_cons.1 hl with rfl | hl
    · exact List.mem_append_left _ ((t.kept_valid ho).1 r hr)
    · exact List.mem_append_right _ (more.observed l hl r hr)
  avoids := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact (t.kept_valid ho).2.1
    · exact Finset.disjoint_left.2 fun a hm hu =>
        Finset.disjoint_left.1 (more.avoids l hl) hm (Finset.mem_union_left _ hu)
  disjoint := by
    apply List.pairwise_cons.2
    refine ⟨?_, more.disjoint⟩
    intro l hl
    exact Finset.disjoint_left.2 fun a h₁ h₂ =>
      Finset.disjoint_left.1 (more.avoids l hl) h₂ (Finset.mem_union_right _ h₁)
  cheapest_ok := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact t.kept_cheapest ho
    · exact more.cheapest_ok l hl

/-- A blocked cell stops the stage. Later cells have unreached, zero-charge traces. -/
def runCells (profile : Profile k) (seed : Seed) :
    (s : Cursor cfg) → (cells : List Cell) → Result s cells
  | s, [] => .empty s
  | s, cell :: rest =>
    let x : Input cfg := ⟨s, cell, profile, seed⟩
    let t := runAttempts x 0 (by simpa [x, Input.spentAt, charge_zero] using s.fits)
    match ho : t.kept with
    | none => Result.block t ho rest
    | some out => Result.keep t out ho (runCells profile seed (t.advance out ho) rest)

def run (cfg : Config k) (profile : Profile k) (seed : Seed) (cells : List Cell) :
    Result (Cursor.initial cfg) cells := runCells profile seed (Cursor.initial cfg) cells

theorem run_pathwise (cfg : Config k) (profile : Profile k) (seed : Seed) (cells : List Cell) :
    let r := run cfg profile seed cells
    r.rows.length ≤ cfg.cap ∧
      (∀ l ∈ r.lists, ∀ row ∈ l, row ∈ r.rows) ∧
      r.lists.Pairwise (fun l m => Disjoint (roster l) (roster m)) := by
  let r := run cfg profile seed cells
  have hc : r.rows.length = r.actualAfter := by simpa [Cursor.initial] using r.count_eq
  exact ⟨hc.le.trans r.cap_ok, r.observed, r.disjoint⟩

theorem measurable_slice (start size : ℕ) : Measurable (fun seed : Seed => slice seed start size) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (start+i.val)

/-- Every fixed contiguous block has the batch law. This does not claim the
same fact for a cursor chosen using the tape. -/
theorem slice_map_seedLaw (start size : ℕ) :
    seedLaw.map (fun seed => slice seed start size) = ProbeBatchReplay.law size := by
  have hi : Function.Injective (fun i : Fin (4*size) => start+i.val) := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel he)
  unfold seedLaw slice ProbeBatchReplay.law
  rw [Measure.map_infinitePi_infinitePi_of_inj hi, Measure.infinitePi_eq_pi]

/-- A caller with a conditional fresh-slice law can apply the rejection bound
at this frozen cell and cursor, without supplying within-batch independence. -/
theorem frozen_rejection_le (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1) ≤ cfg.cap)
    (μ : Measure Seed) (hfresh : μ.map (fun seed => slice seed (x.spentAt i) (2^i)) =
      ProbeBatchReplay.law (2^i)) (ha : 0 < cfg.a) (hγ : 0 < cfg.γ)
    (hb : ProbeMoments.baseSize cfg.γ cfg.a (ProbePool.meanCost x.cost) ≤ 2^i) :
    μ {seed | ({x with seed := seed} : Input cfg).decision i hg = false} ≤
      (4 : ℝ≥0∞)⁻¹ ^ (2^i) := by
  let c := x.context i hg
  have hm := ProbeBatchReplay.measurable_rejected c x.cost cfg.a cfg.γ
  change μ ((fun seed => slice seed (x.spentAt i) (2^i)) ⁻¹'
    ProbeBatchReplay.rejected c x.cost cfg.a cfg.γ) ≤ _
  rw [← Measure.map_apply (measurable_slice _ _) hm, hfresh]
  exact ProbeBatchReplay.rw_rejection_le c x.profile ha hγ hb

end RandomizedProportionalCake.Upper.BurntListStage
