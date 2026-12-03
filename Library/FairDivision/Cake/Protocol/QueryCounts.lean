import FairDivision.Cake.Protocol.Replay

/-! Separate accounting for paid cut and evaluation events in seeded replay. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024

noncomputable section

namespace FairDivision.Cake

open MeasureTheory
open scoped BigOperators ENNReal

def Event.cutCount {n : ℕ} : Event n → ℕ
  | .inr (.inl _) => 1
  | _ => 0

def Event.evalCount {n : ℕ} : Event n → ℕ
  | .inl _ => 1
  | _ => 0

def History.cutCount {n : ℕ} (h : History n) : ℕ :=
  ∑ j : Fin h.1, (h.2 j).cutCount

def History.evalCount {n : ℕ} (h : History n) : ℕ :=
  ∑ j : Fin h.1, (h.2 j).evalCount

def RunState.eventHistory {n : ℕ} : RunState n → History n
  | .running h _ _ => h
  | .returned h _ _ => h

def RunState.cutCount {n : ℕ} (state : RunState n) : ℕ :=
  state.eventHistory.cutCount

def RunState.evalCount {n : ℕ} (state : RunState n) : ℕ :=
  state.eventHistory.evalCount

def Protocol.cutCost {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) : ℝ≥0∞ :=
  ⨆ t : ℕ, ((p.run profile policy seed t).cutCount : ℝ≥0∞)

def Protocol.evalCost {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) : ℝ≥0∞ :=
  ⨆ t : ℕ, ((p.run profile policy seed t).evalCount : ℝ≥0∞)

def Protocol.expectedEvals {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) : ℝ≥0∞ :=
  ∫⁻ seed, p.evalCost profile policy seed ∂seedLaw

namespace History

@[simp] theorem cutCount_empty {n : ℕ} : (History.empty (n := n)).cutCount = 0 := by
  simp [History.cutCount, History.empty]

@[simp] theorem evalCount_empty {n : ℕ} : (History.empty (n := n)).evalCount = 0 := by
  simp [History.evalCount, History.empty]

@[simp] theorem cutCount_push {n : ℕ} (h : History n) (e : Event n) :
    (h.push e).cutCount = e.cutCount + h.cutCount := by
  unfold History.cutCount History.push
  rw [Fin.sum_univ_succ]
  simp

@[simp] theorem evalCount_push {n : ℕ} (h : History n) (e : Event n) :
    (h.push e).evalCount = e.evalCount + h.evalCount := by
  unfold History.evalCount History.push
  rw [Fin.sum_univ_succ]
  simp

end History

namespace Replay

private theorem monotone_eventHistory_runFrom {n : ℕ} (p : Protocol n)
    (profile : Profile n) (policy : CutPolicy n) (seed : Seed) (initial : RunState n)
    (count : History n → ℕ) (push_le : ∀ h e, count h ≤ count (h.push e)) :
    Monotone (fun t : ℕ => count (p.runFrom profile policy seed initial t).eventHistory) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [Protocol.runFrom]
  cases p.runFrom profile policy seed initial t with
  | returned => exact le_rfl
  | running h transcript d =>
    cases next : p.next h with
    | inl query =>
      cases query <;> simp [Protocol.advance, next, RunState.eventHistory, push_le]
    | inr action =>
      cases action <;> simp [Protocol.advance, next, RunState.eventHistory, push_le]

theorem monotone_cutCount_runFrom {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (initial : RunState n) :
    Monotone (fun t : ℕ => (p.runFrom profile policy seed initial t).cutCount) :=
  monotone_eventHistory_runFrom p profile policy seed initial History.cutCount
    (fun h e => by simp)

theorem monotone_evalCount_runFrom {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (initial : RunState n) :
    Monotone (fun t : ℕ => (p.runFrom profile policy seed initial t).evalCount) :=
  monotone_eventHistory_runFrom p profile policy seed initial History.evalCount
    (fun h e => by simp)

private theorem eventHistory_cost_of_return {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (count : History n → ℕ)
    (mono : Monotone (fun t : ℕ => count (p.run profile policy seed t).eventHistory))
    {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.run profile policy seed t = .returned h D q) :
    (⨆ u : ℕ, (count (p.run profile policy seed u).eventHistory : ℝ≥0∞)) =
      (count h : ℝ≥0∞) := by
  apply le_antisymm
  · refine iSup_le fun u => ?_
    rcases le_total u t with hut | htu
    · have hle := mono hut
      change count (p.run profile policy seed u).eventHistory ≤
        count (p.run profile policy seed t).eventHistory at hle
      rw [ht] at hle
      exact_mod_cast hle
    · have hu : p.run profile policy seed u = .returned h D q :=
        runFrom_return_absorbing p profile policy seed _ ht htu
      rw [hu]
      exact le_rfl
  · have hle := le_iSup (fun u : ℕ =>
        (count (p.run profile policy seed u).eventHistory : ℝ≥0∞)) t
    rwa [ht] at hle

theorem cutCost_of_return {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.run profile policy seed t = .returned h D q) :
    p.cutCost profile policy seed = (h.cutCount : ℝ≥0∞) :=
  eventHistory_cost_of_return p profile policy seed History.cutCount
    (monotone_cutCount_runFrom p profile policy seed _) ht

theorem evalCost_of_return {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.run profile policy seed t = .returned h D q) :
    p.evalCost profile policy seed = (h.evalCount : ℝ≥0∞) :=
  eventHistory_cost_of_return p profile policy seed History.evalCount
    (monotone_evalCount_runFrom p profile policy seed _) ht

theorem queryCount_split_run {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (t : ℕ) :
    let state := p.run profile policy seed t
    state.queryCount = state.cutCount + state.evalCount := by
  induction t with
  | zero => simp [Protocol.run, Protocol.runFrom, RunState.queryCount, RunState.cutCount,
      RunState.evalCount, RunState.eventHistory, QueryHistory.empty]
  | succ t ih =>
    rw [Protocol.run, Protocol.runFrom]
    rw [← Protocol.run]
    cases old : p.run profile policy seed t with
    | returned => simpa [old, Protocol.advance] using ih
    | running h transcript draws =>
      cases next : p.next h with
      | inl query =>
        cases query <;>
          simp only [old, Protocol.advance, next, RunState.queryCount, RunState.cutCount,
            RunState.evalCount, RunState.eventHistory, QueryHistory.push, History.cutCount_push,
            History.evalCount_push, Event.cutCount, Event.evalCount] at ih ⊢ <;> omega
      | inr action =>
        cases action <;>
          simpa [old, Protocol.advance, next, RunState.queryCount, RunState.cutCount,
            RunState.evalCount, RunState.eventHistory, Event.cutCount, Event.evalCount] using ih

private theorem measurable_eventHistory {n : ℕ} :
    Measurable (@RunState.eventHistory n) := by
  let history : StateCode n → History n :=
    Sum.elim Prod.fst Prod.fst
  have measurableCode : Measurable history := measurable_fst.sumElim measurable_fst
  convert measurableCode.comp (comap_measurable (@stateCode n)) using 1
  funext state
  cases state <;> rfl

private theorem measurable_historyCount {n : ℕ} (count : Event n → ℕ)
    (measurableCount : Measurable count) :
    Measurable (fun h : History n => ∑ j : Fin h.1, count (h.2 j)) := by
  apply Measurable.of_comap_le
  refine le_iInf fun m => MeasurableSpace.comap_le_iff_le_map.2 ?_
  change Measurable (fun h : Fin m → Event n => ∑ j : Fin m, count (h j))
  fun_prop

private theorem measurable_eventHistoryCost {n : ℕ} (p : Protocol n)
    (profile : Profile n) (policy : CutPolicy n) (count : Event n → ℕ)
    (measurableCount : Measurable count) :
    Measurable (fun seed : Seed =>
      ⨆ t : ℕ, ((∑ j : Fin (p.run profile policy seed t).eventHistory.1,
        count ((p.run profile policy seed t).eventHistory.2 j) : ℕ) : ℝ≥0∞)) := by
  refine Measurable.iSup fun t => ?_
  exact (measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp
    ((measurable_historyCount count measurableCount).comp (measurable_eventHistory.comp
      ((measurable_runFrom p profile policy t).comp (measurable_id.prodMk measurable_const))))

theorem measurable_cutCost {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) : Measurable (p.cutCost profile policy) :=
  measurable_eventHistoryCost p profile policy Event.cutCount
    (measurable_const.sumElim (measurable_const.sumElim measurable_const))

theorem measurable_evalCost {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) : Measurable (p.evalCost profile policy) :=
  measurable_eventHistoryCost p profile policy Event.evalCount
    (measurable_const.sumElim measurable_const)

end Replay
end FairDivision.Cake
