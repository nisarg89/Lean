import FairDivision.Cake.Algorithms.EvenPazController
import FairDivision.Cake.Protocol.Calls
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false
noncomputable section
namespace FairDivision.Cake.Fallback

open MeasureTheory Set
open scoped ENNReal

def globalCap (n : ℕ) : ℕ := ⌈(n : ℝ) * Real.logb 2 (2 * (n : ℝ))⌉₊

abbrev evenPazBudget := EvenPaz.budget

theorem globalCap_bounds {n : ℕ} (hn : 0 < n) :
    n ≤ globalCap n ∧ evenPazBudget n ≤ 2 * globalCap n := by
  have hn₁ : 1 ≤ n := hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hlog1 : 1 ≤ Real.logb 2 (2 * (n : ℝ)) := by
    have ht := Real.logb_le_logb_of_le hbase (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ 2 * (n : ℝ) by linarith)
    simpa using ht
  have hcap : (n : ℝ) * Real.logb 2 (2 * (n : ℝ)) ≤ globalCap n := Nat.le_ceil _
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) := by
    by_cases h : n = 1
    · subst n
      simp
    · have hn' : 1 < n := by omega
      have hpowNat := (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn').le
      have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn'
      have hpow : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * (n : ℝ) := by
        calc
          _ = (2 : ℝ) ^ ((Nat.clog 2 n).pred + 1) :=
            congrArg (fun j : ℕ => (2 : ℝ)^j) (Nat.succ_pred_eq_of_pos hc).symm
          _ = 2 * ((2 : ℝ) ^ (Nat.clog 2 n).pred) := by rw [pow_succ']
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hpowNat) (by norm_num)
      have hh := Real.logb_le_logb_of_le hbase (by positivity : 0 < (2 : ℝ)^Nat.clog 2 n) hpow
      simpa [Real.logb_pow] using hh
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (n : ℝ) ≤ globalCap n from
      (le_mul_of_one_le_right (Nat.cast_nonneg n) hlog1).trans hcap)
  · have hh : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ globalCap n :=
      (mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg n)).trans hcap
    exact_mod_cast (show (2 : ℝ) * (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ 2 * (globalCap n : ℝ) by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by norm_num))

theorem cap_charge {C R extra : ℕ} (switched : Bool) (hR : R ≤ C)
    (hSwitch : switched = true → R = C ∧ extra ≤ 2 * C)
    (hNoSwitch : switched = false → extra = 0) :
    R + extra ≤ 3 * R ∧ R + extra ≤ 3 * C := by
  cases switched
  · have h := hNoSwitch rfl
    omega
  · have ⟨h, he⟩ := hSwitch rfl
    omega

def LegalStep {n : ℕ} (profile : Profile n) : Step n → Prop
  | .inl (.inl req) => req.2.1 ≤ req.2.2
  | .inl (.inr req) => req.Feasible profile
  | .inr _ => True

/-- A measurable fallback whose first argument is its frozen switch history. -/
structure FallbackProgram (n : ℕ) where
  next : History n × History n → Step n
  measurable_next : Measurable next

def FallbackProgram.fromHistory {n : ℕ} (f : FallbackProgram n) (start : History n) : Protocol n where
  next h := f.next (start, h)
  measurable_next := f.measurable_next.comp (measurable_const.prodMk measurable_id)

def FallbackProgram.Correct {n : ℕ} (f : FallbackProgram n) (kind : Kind) : Prop :=
  ∀ profile policy, policy.Legal profile → ∀ seed start (transcript : QueryHistory n) draws,
    let p := f.fromHistory start
    let replay := p.runFrom profile policy seed (.running start transcript draws)
    (∀ t h tr d, replay t = .running h tr d →
      LegalStep profile (p.next h) ∧ p.next h ≠ .inr (.inl ())) ∧
    ∃ t h D q, replay t = .returned h D q ∧ transcript.1 ≤ q ∧
      q ≤ transcript.1 + evenPazBudget n ∧ D.Complete ∧ D.Connected ∧
      D.Proportional kind profile ∧ D.1 ≤ n

/-- Reaching the raw query cap freezes the run before performing another action. -/
def prefixRun {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) : ℕ → RunState n
  | 0 => .running History.empty QueryHistory.empty 0
  | t + 1 =>
      let state := prefixRun p profile policy seed t
      if globalCap n ≤ state.queryCount then state else p.advance profile policy seed state

def prefixTime (n gap : ℕ) : ℕ := (globalCap n + 1) * (gap + 1)

def prefixCost {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (gap : ℕ) (seed : Seed) : ℕ :=
  (prefixRun p profile policy seed (prefixTime n gap)).queryCount

def PrefixReady {n : ℕ} (p : Protocol n) (kind : Kind) (gap maxIntervals : ℕ) : Prop :=
  ∀ profile policy, policy.Legal profile → ∀ seed,
    let replay := prefixRun p profile policy seed
    (∀ t h (tr : QueryHistory n) d, replay t = .running h tr d → tr.1 < globalCap n →
      LegalStep profile (p.next h) ∧
      ∃ u ≤ gap + 1, tr.1 < (replay (t + u)).queryCount ∨
        ∃ h' D q', replay (t + u) = .returned h' D q') ∧
    ∀ t h D q, replay t = .returned h D q →
      D.Complete ∧ D.Proportional kind profile ∧ D.1 ≤ maxIntervals

def PaidProgress {n : ℕ} (p : Protocol n) (gap : ℕ) : Prop :=
  ∀ profile policy, policy.Legal profile → ∀ seed t h (tr : QueryHistory n) d,
    p.run profile policy seed t = .running h tr d → tr.1 < globalCap n →
    ∃ u ≤ gap + 1, tr.1 < (p.run profile policy seed (t + u)).queryCount ∨
      ∃ h' D q', p.run profile policy seed (t + u) = .returned h' D q'

section Prefix

variable {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n) (seed : Seed)

private theorem advance_count_upper (s : RunState n) :
    (p.advance profile policy seed s).queryCount ≤ s.queryCount + 1 := by
  cases s with
  | returned => simp [Protocol.advance]
  | running h tr d =>
    simp only [Protocol.advance]
    cases p.next h with
    | inl q => cases q <;> simp [RunState.queryCount, QueryHistory.push]
    | inr step => cases step <;> simp [RunState.queryCount]

private theorem advance_count_lower (s : RunState n) :
    s.queryCount ≤ (p.advance profile policy seed s).queryCount :=
  Replay.monotone_queryCount_runFrom p profile policy seed s (by decide : 0 ≤ 1)

private theorem advance_count_return (s : RunState n) {h : History n} {D : Division n} {q : ℕ}
    (hs : p.advance profile policy seed s = .returned h D q) : s.queryCount = q := by
  cases s with
  | returned => cases hs; rfl
  | running h' tr d =>
    simp only [Protocol.advance] at hs
    split at hs
    · cases hs
    · cases hs
    · cases hs
    · cases hs
      rfl

private theorem prefix_below_eq_run {t : ℕ}
    (h : (prefixRun p profile policy seed t).queryCount < globalCap n) :
    prefixRun p profile policy seed t = p.run profile policy seed t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hcap : ¬globalCap n ≤ (prefixRun p profile policy seed t).queryCount := by
      intro h'
      rw [prefixRun, ite_eq_left h'] at h
      exact h.not_ge h'
    rw [prefixRun, ite_eq_right hcap, ih (lt_of_not_ge hcap)]
    rfl

private theorem prefix_return_lt {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (hr : prefixRun p profile policy seed t = .returned h D q) : q < globalCap n := by
  induction t with
  | zero => cases hr
  | succ t ih =>
    by_cases hcap : globalCap n ≤ (prefixRun p profile policy seed t).queryCount
    · rw [prefixRun, ite_eq_left hcap] at hr
      exact ih hr
    · rw [prefixRun, ite_eq_right hcap] at hr
      rw [← advance_count_return p profile policy seed _ hr]
      exact lt_of_not_ge hcap

theorem prefixRun_queryCount (t : ℕ) :
    (prefixRun p profile policy seed t).queryCount =
      min (globalCap n) (p.run profile policy seed t).queryCount := by
  induction t with
  | zero => simp [prefixRun, Protocol.run, Protocol.runFrom, QueryHistory.empty, RunState.queryCount]
  | succ t ih =>
    by_cases hcap : globalCap n ≤ (prefixRun p profile policy seed t).queryCount
    · have holder : globalCap n ≤ (p.run profile policy seed t).queryCount := by
        exact hcap.trans (ih ▸ min_le_right _ _)
      have hnew : globalCap n ≤ (p.run profile policy seed (t + 1)).queryCount :=
        holder.trans (Replay.monotone_queryCount_runFrom p profile policy seed _ (Nat.le_succ t))
      rw [prefixRun, ite_eq_left hcap, ih, min_eq_left holder, min_eq_left hnew]
    · rw [prefixRun, ite_eq_right hcap,
        prefix_below_eq_run p profile policy seed (lt_of_not_ge hcap)]
      change (p.run profile policy seed (t + 1)).queryCount =
        min (globalCap n) (p.run profile policy seed (t + 1)).queryCount
      apply Eq.symm
      apply min_eq_right
      have hupper := advance_count_upper p profile policy seed (p.run profile policy seed t)
      have hprev := prefix_below_eq_run p profile policy seed (lt_of_not_ge hcap)
      rw [hprev] at hcap
      exact hupper.trans (Nat.succ_le_of_lt (lt_of_not_ge hcap))

private theorem prefix_monotone :
    Monotone (fun t : ℕ => (prefixRun p profile policy seed t).queryCount) := by
  intro t u htu
  simp only [prefixRun_queryCount]
  exact min_le_min_left _ (Replay.monotone_queryCount_runFrom p profile policy seed _ htu)

private def DrawsAt (t : ℕ) : RunState n → Prop
  | .running _ _ d => d ≤ t
  | .returned .. => True

private theorem prefix_draws_bound (t : ℕ) : DrawsAt t (prefixRun p profile policy seed t) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    cases he : prefixRun p profile policy seed t with
    | returned h D q => simp [prefixRun, he, Protocol.advance, DrawsAt]
    | running h tr d =>
      rw [he] at ih
      by_cases hcap : globalCap n ≤ tr.1
      · simp only [prefixRun, he, RunState.queryCount, ite_eq_left hcap, DrawsAt]
        exact Nat.le_succ_of_le ih
      · simp only [prefixRun, he, RunState.queryCount, ite_eq_right hcap, Protocol.advance]
        cases p.next h with
        | inl query => cases query <;> exact Nat.le_succ_of_le ih
        | inr cmd => cases cmd <;> first | exact Nat.succ_le_succ ih | exact trivial

theorem prefixRun_seed_prefix (seed' : Seed) (t : ℕ)
    (agree : ∀ i < t, seed i = seed' i) :
    prefixRun p profile policy seed t = prefixRun p profile policy seed' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (fun i hi => agree i (by omega))
    simp only [prefixRun, ← he]
    split
    · rfl
    · cases hp : prefixRun p profile policy seed t with
      | returned => rfl
      | running h tr d =>
        have hle := prefix_draws_bound p profile policy seed t
        rw [hp] at hle
        have hlt : d < t + 1 := Nat.lt_succ_of_le hle
        simp only [Protocol.advance]
        cases p.next h with
        | inl query => cases query <;> rfl
        | inr cmd => cases cmd <;> simp [agree d hlt]

theorem prefixCost_le_queryCost (gap : ℕ) :
    (prefixCost p profile policy gap seed : ℝ≥0∞) ≤ p.queryCost profile policy seed := by
  unfold prefixCost
  rw [prefixRun_queryCount]
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans
    (le_iSup (fun t : ℕ => ((p.run profile policy seed t).queryCount : ℝ≥0∞)) _)

end Prefix

theorem prefixCost_measurable {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (gap : ℕ) : Measurable (prefixCost p profile policy gap) := by
  have hm := Replay.measurable_queryCount_run p profile policy (prefixTime n gap)
  have he : prefixCost p profile policy gap = fun seed =>
      min (globalCap n) (p.run profile policy seed (prefixTime n gap)).queryCount :=
    funext fun seed => prefixRun_queryCount p profile policy seed _
  rw [he]
  exact measurable_const.min hm

theorem prefixMean_le_expectedQueries {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (gap : ℕ) :
    (∫⁻ seed, (prefixCost p profile policy gap seed : ℝ≥0∞) ∂seedLaw) ≤
      p.expectedQueries profile policy :=
  lintegral_mono (fun seed => prefixCost_le_queryCost p profile policy seed gap)

theorem prefixReady_of_run {n : ℕ} {p : Protocol n} {kind : Kind} {gap maxIntervals : ℕ}
    (legal : ∀ profile policy, policy.Legal profile → p.Legal profile policy)
    (sound : ∀ profile policy, policy.Legal profile → ∀ seed t h D q,
      p.run profile policy seed t = .returned h D q →
      D.Complete ∧ D.Proportional kind profile ∧ D.1 ≤ maxIntervals)
    (progress : PaidProgress p gap) : PrefixReady p kind gap maxIntervals := by
  intro profile policy hl seed
  dsimp only
  constructor
  · intro t h tr d hr hcap
    have hbelow : (prefixRun p profile policy seed t).queryCount < globalCap n := by rwa [hr]
    have hcur := prefix_below_eq_run p profile policy seed hbelow
    have hu := hcur.symm.trans hr
    refine ⟨legal profile policy hl seed t h tr d hu, ?_⟩
    obtain ⟨u, hu', h | ⟨h', D', q', h'R⟩⟩ := progress profile policy hl seed t h tr d hu hcap
    · refine ⟨u, hu', Or.inl ?_⟩
      rw [prefixRun_queryCount]
      exact lt_min hcap h
    · by_cases hq : q' < globalCap n
      · have he : (prefixRun p profile policy seed (t + u)).queryCount < globalCap n := by
          rwa [prefixRun_queryCount, h'R, RunState.queryCount, min_eq_right hq.le]
        exact ⟨u, hu', Or.inr ⟨h', D', q',
          (prefix_below_eq_run p profile policy seed he).trans h'R⟩⟩
      · refine ⟨u, hu', Or.inl ?_⟩
        rwa [prefixRun_queryCount, h'R, RunState.queryCount, min_eq_left (le_of_not_gt hq)]
  · intro t h D q hr
    have hq := prefix_return_lt p profile policy seed hr
    have hbelow : (prefixRun p profile policy seed t).queryCount < globalCap n := by rwa [hr]
    exact sound profile policy hl seed t h D q
      ((prefix_below_eq_run p profile policy seed hbelow).symm.trans hr)

private def PrefixTerminal {n : ℕ} : RunState n → Prop
  | .running _ tr _ => globalCap n ≤ tr.1
  | .returned .. => True

private theorem prefix_absorb {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) {t u : ℕ}
    (ht : PrefixTerminal (prefixRun p profile policy seed t)) (htu : t ≤ u) :
    prefixRun p profile policy seed u = prefixRun p profile policy seed t := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    rw [prefixRun, ih]
    cases he : prefixRun p profile policy seed t with
    | returned => simp [Protocol.advance]
    | running h tr d =>
      rw [he] at ht
      exact ite_eq_left (show globalCap n ≤ tr.1 from ht)

private theorem terminal_by_prefixTime {n : ℕ} {p : Protocol n} {kind : Kind}
    {gap maxIntervals : ℕ} (ready : PrefixReady p kind gap maxIntervals)
    (profile : Profile n) (policy : CutPolicy n) (legal : policy.Legal profile) (seed : Seed) :
    PrefixTerminal (prefixRun p profile policy seed (prefixTime n gap)) := by
  let run := prefixRun p profile policy seed
  let span := gap + 1
  have hready := (ready profile policy legal seed).1
  have hstep (j : ℕ) : PrefixTerminal (run (j * span)) ∨ j ≤ (run (j * span)).queryCount := by
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      have hle : j * span ≤ (j + 1) * span := Nat.mul_le_mul_right _ (Nat.le_succ _)
      by_cases ht : PrefixTerminal (run (j * span))
      · apply Or.inl
        change PrefixTerminal (prefixRun p profile policy seed _)
        rw [prefix_absorb p profile policy seed ht hle]
        exact ht
      · have hcount := ih.resolve_left ht
        cases hr : run (j * span) with
        | returned h D q => exact (ht (hr.symm ▸ trivial)).elim
        | running h tr d =>
          have hcap : tr.1 < globalCap n := by
            rw [hr] at ht
            exact lt_of_not_ge ht
          obtain ⟨u, hu, hnext⟩ := (hready _ h tr d hr hcap).2
          have hle' : j * span + u ≤ (j + 1) * span := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_le_add_left hu _
          rcases hnext with hg | ⟨h', D', q', hout⟩
          · have hj : j + 1 ≤ (run (j * span + u)).queryCount := by
              rw [hr] at hcount
              change j ≤ tr.1 at hcount
              have hg' : tr.1 < (run (j * span + u)).queryCount := hg
              omega
            exact Or.inr (hj.trans (prefix_monotone p profile policy seed hle'))
          · have hterm : PrefixTerminal (prefixRun p profile policy seed (j * span + u)) := by
              rw [hout]
              trivial
            apply Or.inl
            change PrefixTerminal (prefixRun p profile policy seed _)
            rw [prefix_absorb p profile policy seed hterm hle']
            exact hterm
  rcases hstep (globalCap n + 1) with h | h
  · exact h
  · have hbound : (run (prefixTime n gap)).queryCount ≤ globalCap n := by
      change (prefixRun p profile policy seed _).queryCount ≤ _
      rw [prefixRun_queryCount]
      exact min_le_left _ _
    have hl : globalCap n + 1 ≤ (run (prefixTime n gap)).queryCount := h
    omega

theorem prefixRun_stops {n : ℕ} (_hn : 0 < n) {p : Protocol n} {kind : Kind}
    {gap maxIntervals : ℕ} (ready : PrefixReady p kind gap maxIntervals)
    (profile : Profile n) (policy : CutPolicy n) (legal : policy.Legal profile) (seed : Seed) :
    let replay := prefixRun p profile policy seed
    ∃ t ≤ prefixTime n gap,
      ((∃ (h : History n) (tr : QueryHistory n) (d : ℕ),
          replay t = .running h tr d ∧ tr.1 = globalCap n ∧ d ≤ t) ∨
        (∃ h D q, replay t = .returned h D q ∧ q < globalCap n)) ∧
      ∀ u, t ≤ u → replay u = replay t := by
  dsimp only
  have h := terminal_by_prefixTime ready profile policy legal seed
  let t := prefixTime n gap
  refine ⟨t, le_rfl, ?_, fun u hu => prefix_absorb p profile policy seed h hu⟩
  cases he : prefixRun p profile policy seed t with
  | running hist tr d =>
    have hCount := prefixRun_queryCount p profile policy seed t
    have hdraw := prefix_draws_bound p profile policy seed t
    change PrefixTerminal (prefixRun p profile policy seed t) at h
    rw [he] at hCount hdraw h
    exact Or.inl ⟨hist, tr, d, rfl, le_antisymm (hCount.trans_le (min_le_left _ _)) h, hdraw⟩
  | returned hist D q => exact Or.inr ⟨hist, D, q, rfl, prefix_return_lt p profile policy seed he⟩

/-- A saved prefix stores the complete observed history at the first cap query. -/
private abbrev Saved (n : ℕ) := Unit ⊕ History n
private abbrev CapMemory (n : ℕ) := History n × ℕ × Saved n

private def eventCharge {n : ℕ} : Event n → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private theorem measurable_eventCharge {n : ℕ} : Measurable (@eventCharge n) :=
  measurable_const.sumElim (measurable_const.sumElim measurable_const)

private def saveAt {n : ℕ} (cap : ℕ) (z : (History n × ℕ) × Saved n) : Saved n :=
  match z.2 with
  | .inl _ => if cap ≤ z.1.2 then .inr z.1.1 else .inl ()
  | .inr start => .inr start

private theorem measurable_saveAt {n : ℕ} (cap : ℕ) : Measurable (@saveAt n cap) := by
  apply Replay.measurable_prod_sum
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst.snd)
      (measurable_inr.comp measurable_fst.fst) measurable_const
  · exact measurable_inr.comp measurable_snd

private def memoryStep {n : ℕ} (z : CapMemory n × Event n) : CapMemory n :=
  let h := z.1.1.push z.2
  let q := z.1.2.1 + eventCharge z.2
  (h, q, saveAt (globalCap n) ((h, q), z.1.2.2))

private theorem measurable_memoryStep {n : ℕ} : Measurable (@memoryStep n) := by
  have hh : Measurable (fun z : CapMemory n × Event n => z.1.1.push z.2) :=
    Replay.measurable_historyPush.comp (measurable_fst.fst.prodMk measurable_snd)
  have hq : Measurable (fun z : CapMemory n × Event n => z.1.2.1 + eventCharge z.2) :=
    measurable_fst.snd.fst.add (measurable_eventCharge.comp measurable_snd)
  exact hh.prodMk (hq.prodMk ((measurable_saveAt (globalCap n)).comp
    ((hh.prodMk hq).prodMk measurable_fst.snd.snd)))

private def memoryInitial (n : ℕ) : CapMemory n :=
  (History.empty, 0, if globalCap n = 0 then .inr History.empty else .inl ())

private def memory {n : ℕ} (h : History n) : CapMemory n :=
  Calls.scan memoryStep 0 (memoryInitial n) h

private theorem memory_push {n : ℕ} (h : History n) (e : Event n) :
    memory (h.push e) = memoryStep (memory h, e) :=
  Calls.scan_push _ _ _ _ _ (Nat.zero_le _)

private def route {n : ℕ} (p : Protocol n) (f : FallbackProgram n)
    (z : History n × Saved n) : Step n :=
  match z.2 with
  | .inl _ => p.next z.1
  | .inr start => f.next (start, z.1)

private theorem measurable_route {n : ℕ} (p : Protocol n) (f : FallbackProgram n) :
    Measurable (route p f) := by
  apply Replay.measurable_prod_sum
  · exact p.measurable_next.comp measurable_fst
  · exact f.measurable_next.comp (measurable_snd.prodMk measurable_fst)

/-- The wrapper emits its step from the observed transcript alone. -/
def wrapperProtocol {n : ℕ} (p : Protocol n) (f : FallbackProgram n) : Protocol n :=
  Calls.compile memoryStep (fun s => route p f (s.1, s.2.2)) measurable_memoryStep
    ((measurable_route p f).comp (measurable_fst.prodMk measurable_snd.snd)) 0 (memoryInitial n)

private def HistCount {n : ℕ} (h : History n) (q : ℕ) : Prop :=
  (memory h).1 = h ∧ (memory h).2.1 = q ∧ ((memory h).2.2 = .inl () ↔ q < globalCap n)

private theorem hist_count_empty (n : ℕ) : HistCount (History.empty (n := n)) 0 := by
  change (memoryInitial n).1 = History.empty ∧ (memoryInitial n).2.1 = 0 ∧
    ((memoryInitial n).2.2 = .inl () ↔ 0 < globalCap n)
  by_cases he : globalCap n = 0
  · simp [memoryInitial, he]
  · simp [memoryInitial, he, Nat.pos_of_ne_zero he]

private theorem hist_count_push {n : ℕ} {h : History n} {q : ℕ} (hs : HistCount h q) (e : Event n) :
    HistCount (h.push e) (q + eventCharge e) := by
  obtain ⟨hh, hc, he⟩ := hs
  unfold HistCount
  rw [memory_push]
  simp only [memoryStep, hh, hc, true_and]
  cases hr : (memory h).2.2 with
  | inl u =>
    cases u
    by_cases h' : globalCap n ≤ q + eventCharge e
    · simp [saveAt, h', not_lt_of_ge h']
    · simp [saveAt, h', lt_of_not_ge h']
  | inr start =>
    have hq : globalCap n ≤ q := by
      apply le_of_not_gt
      intro hq
      rw [hr] at he
      cases he.mpr hq
    have hp : ¬ (q + eventCharge e < globalCap n) := not_lt_of_ge (by omega)
    simp [saveAt, hp]

private theorem saved_after_push {n : ℕ} {h start : History n} (hs : (memory h).2.2 = .inr start)
    (e : Event n) : (memory (h.push e)).2.2 = .inr start := by
  rw [memory_push]
  simp [memoryStep, hs, saveAt]

private theorem first_save_on_push {n : ℕ} {h : History n} {q : ℕ} (hs : HistCount h q)
    (hq : q < globalCap n) (e : Event n) (hn : globalCap n ≤ q + eventCharge e) :
    (memory (h.push e)).2.2 = .inr (h.push e) := by
  rw [memory_push]
  simp [memoryStep, hs.1, hs.2.1, hs.2.2.mpr hq, saveAt, hn]

private def stateHistory {n : ℕ} : RunState n → History n
  | .running h _ _ => h
  | .returned h _ _ => h

private theorem advance_hist_count {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (s : RunState n) (hs : HistCount (stateHistory s) s.queryCount) :
    HistCount (stateHistory (p.advance profile policy seed s))
      (p.advance profile policy seed s).queryCount := by
  cases s with
  | returned => exact hs
  | running h tr d =>
    simp only [Protocol.advance]
    split
    · rename_i req _
      exact hist_count_push hs (.inl (req, (profile req.1).eval req.2.1 req.2.2))
    · rename_i req _
      exact hist_count_push hs (.inr (.inl (req, policy.reply (tr, req))))
    · simpa [stateHistory, RunState.queryCount, eventCharge] using
        hist_count_push hs (.inr (.inr (seed d)))
    · exact hs

private theorem prefix_hist_count {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (t : ℕ) :
    HistCount (stateHistory (prefixRun p profile policy seed t))
      (prefixRun p profile policy seed t).queryCount := by
  induction t with
  | zero => exact hist_count_empty n
  | succ t ih =>
    simp only [prefixRun]
    split
    · exact ih
    · exact advance_hist_count p profile policy seed _ ih

private theorem wrapper_next_before {n : ℕ} (p : Protocol n) (f : FallbackProgram n)
    {h : History n} {q : ℕ} (hh : HistCount h q) (hq : q < globalCap n) :
    (wrapperProtocol p f).next h = p.next h := by
  change route p f ((memory h).1, (memory h).2.2) = _
  rw [hh.1, hh.2.2.mpr hq]
  rfl

private theorem wrapper_next_after {n : ℕ} (p : Protocol n) (f : FallbackProgram n)
    {h start : History n} (hh : (memory h).1 = h) (hr : (memory h).2.2 = .inr start) :
    (wrapperProtocol p f).next h = (f.fromHistory start).next h := by
  change route p f ((memory h).1, (memory h).2.2) = _
  rw [hh, hr]
  rfl

private theorem first_save_on_advance {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) {h h' : History n} {tr tr' : QueryHistory n} {d d' : ℕ}
    (hh : HistCount h tr.1) (hpre : tr.1 < globalCap n) (hpost : tr'.1 = globalCap n)
    (hs : p.advance profile policy seed (.running h tr d) = .running h' tr' d') :
    (memory h').2.2 = .inr h' := by
  simp only [Protocol.advance] at hs
  split at hs
  · rename_i req _
    cases hs
    exact first_save_on_push hh hpre (.inl (req, (profile req.1).eval req.2.1 req.2.2)) hpost.ge
  · rename_i req _
    cases hs
    exact first_save_on_push hh hpre (.inr (.inl (req, policy.reply (tr, req)))) hpost.ge
  · cases hs
    exact (hpre.ne hpost).elim
  · cases hs

private theorem advance_preserves_save {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (s : RunState n) {start : History n}
    (hs : (memory (stateHistory s)).2.2 = .inr start) :
    (memory (stateHistory (p.advance profile policy seed s))).2.2 = .inr start := by
  cases s with
  | returned => exact hs
  | running h tr d =>
    simp only [Protocol.advance]
    split
    · rename_i req _
      exact saved_after_push hs (.inl (req, (profile req.1).eval req.2.1 req.2.2))
    · rename_i req _
      exact saved_after_push hs (.inr (.inl (req, policy.reply (tr, req))))
    · exact saved_after_push hs (.inr (.inr (seed d)))
    · exact hs

private theorem wrapper_run_before {n : ℕ} (p : Protocol n) (f : FallbackProgram n)
    (profile : Profile n) (policy : CutPolicy n) (seed : Seed) {t : ℕ}
    (ht : ∀ j < t, ¬PrefixTerminal (prefixRun p profile policy seed j)) :
    ∀ u ≤ t, (wrapperProtocol p f).run profile policy seed u = prefixRun p profile policy seed u := by
  intro u hu
  induction u with
  | zero => rfl
  | succ u ih =>
    have ht' := ht u (by omega)
    have hcount := prefix_hist_count p profile policy seed u
    cases hr : prefixRun p profile policy seed u with
    | returned h D q => exact (ht' (by rw [hr]; trivial)).elim
    | running h tr d =>
      rw [hr] at hcount ht'
      have hbelow : tr.1 < globalCap n := lt_of_not_ge ht'
      have hguard : ¬globalCap n ≤ (RunState.running h tr d).queryCount := not_le.mpr hbelow
      rw [prefixRun, hr, ite_eq_right hguard]
      change (wrapperProtocol p f).advance profile policy seed
        ((wrapperProtocol p f).run profile policy seed u) = _
      rw [ih (by omega), hr]
      have he : (wrapperProtocol p f).next h = p.next h :=
        wrapper_next_before p f hcount hbelow
      simp only [Protocol.advance, he]

private theorem first_at_cap {n : ℕ} (hn : 0 < n) (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) {t : ℕ} {h : History n} {tr : QueryHistory n} {d : ℕ}
    (hstop : prefixRun p profile policy seed t = .running h tr d) (hcap : tr.1 = globalCap n)
    (ht : ∀ j < t, ¬PrefixTerminal (prefixRun p profile policy seed j)) :
    (memory h).2.2 = .inr h := by
  cases t with
  | zero =>
    cases hstop
    have hpos := hn.trans_le (globalCap_bounds hn).1
    exact (hpos.ne' hcap.symm).elim
  | succ t =>
    have ht' := ht t (Nat.lt_succ_self _)
    have hcount := prefix_hist_count p profile policy seed t
    cases hr : prefixRun p profile policy seed t with
    | returned => exact (ht' (by rw [hr]; trivial)).elim
    | running hist prev draws =>
      rw [hr] at hcount ht'
      have hpre : prev.1 < globalCap n := lt_of_not_ge ht'
      have hguard : ¬globalCap n ≤ (RunState.running hist prev draws).queryCount := not_le.mpr hpre
      rw [prefixRun, hr, ite_eq_right hguard] at hstop
      exact first_save_on_advance p profile policy seed hcount hpre hcap hstop

private theorem wrapper_run_after {n : ℕ} (p : Protocol n) (f : FallbackProgram n)
    (profile : Profile n) (policy : CutPolicy n) (seed : Seed)
    (start : History n) (tr : QueryHistory n) (d : ℕ)
    (hc : HistCount start tr.1) (hcap : (memory start).2.2 = .inr start) (u : ℕ) :
    (wrapperProtocol p f).runFrom profile policy seed (.running start tr d) u =
        (f.fromHistory start).runFrom profile policy seed (.running start tr d) u ∧
      HistCount (stateHistory ((f.fromHistory start).runFrom profile policy seed (.running start tr d) u))
        ((f.fromHistory start).runFrom profile policy seed (.running start tr d) u).queryCount ∧
      (memory (stateHistory ((f.fromHistory start).runFrom profile policy seed (.running start tr d) u))).2.2 =
        .inr start := by
  induction u with
  | zero => exact ⟨rfl, hc, hcap⟩
  | succ u ih =>
    obtain ⟨he, hcount, hsave⟩ := ih
    simp only [Protocol.runFrom]
    rw [he]
    refine ⟨?_, advance_hist_count (f.fromHistory start) profile policy seed _ hcount,
      advance_preserves_save (f.fromHistory start) profile policy seed _ hsave⟩
    cases hu : (f.fromHistory start).runFrom profile policy seed (.running start tr d) u with
    | returned => rfl
    | running h tr' d' =>
      rw [hu] at hcount hsave
      have he' : (wrapperProtocol p f).next h = (f.fromHistory start).next h :=
        wrapper_next_after p f hcount.1 hsave
      simp only [Protocol.advance, he']

private theorem run_add {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) (t u : ℕ) : p.run profile policy seed (t + u) =
      p.runFrom profile policy seed (p.run profile policy seed t) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Nat.add_succ, Protocol.runFrom]
    change p.advance profile policy seed (p.run profile policy seed (t + u)) = _
    rw [ih]

private theorem switch_paths {n : ℕ} (hn : 0 < n) {p : Protocol n} {kind : Kind}
    {gap maxIntervals : ℕ} (ready : PrefixReady p kind gap maxIntervals) (f : FallbackProgram n)
    (profile : Profile n) (policy : CutPolicy n) (legal : policy.Legal profile) (seed : Seed) :
    let run := prefixRun p profile policy seed
    ∃ t ≤ prefixTime n gap,
      (∀ u < t, ¬PrefixTerminal (run u)) ∧
      (∀ u ≤ t, (wrapperProtocol p f).run profile policy seed u = run u) ∧
      ((∃ h D q, run t = .returned h D q ∧ q < globalCap n) ∨
        ∃ (h : History n) (tr : QueryHistory n) (d : ℕ), run t = .running h tr d ∧
          tr.1 = globalCap n ∧ ∀ u,
            (wrapperProtocol p f).run profile policy seed (t + u) =
              (f.fromHistory h).runFrom profile policy seed (.running h tr d) u) := by
  classical
  dsimp only
  have hterminal := terminal_by_prefixTime ready profile policy legal seed
  let H : ∃ t : ℕ, PrefixTerminal (prefixRun p profile policy seed t) :=
    ⟨prefixTime n gap, hterminal⟩
  let t := Nat.find H
  have hbound : t ≤ prefixTime n gap := Nat.find_min' H hterminal
  have hfirst : PrefixTerminal (prefixRun p profile policy seed t) := Nat.find_spec H
  have hbefore (u : ℕ) (hu : u < t) : ¬PrefixTerminal (prefixRun p profile policy seed u) :=
    Nat.find_min H hu
  have hmatch := wrapper_run_before p f profile policy seed hbefore
  refine ⟨t, hbound, hbefore, hmatch, ?_⟩
  cases hrun : prefixRun p profile policy seed t with
  | returned h D q => exact Or.inl ⟨h, D, q, rfl, prefix_return_lt p profile policy seed hrun⟩
  | running h tr d =>
    have hcount := prefix_hist_count p profile policy seed t
    have hQuery := prefixRun_queryCount p profile policy seed t
    rw [hrun] at hfirst hcount hQuery
    have hcap : tr.1 = globalCap n := le_antisymm (hQuery.trans_le (min_le_left _ _)) hfirst
    have hsave := first_at_cap hn p profile policy seed hrun hcap hbefore
    refine Or.inr ⟨h, tr, d, rfl, hcap, fun u => ?_⟩
    rw [run_add, hmatch t le_rfl, hrun]
    exact (wrapper_run_after p f profile policy seed h tr d hcount hsave u).1

private theorem wrapper_is_legal {n : ℕ} (hn : 0 < n) {p : Protocol n} {kind : Kind}
    {gap maxIntervals : ℕ} (ready : PrefixReady p kind gap maxIntervals)
    {f : FallbackProgram n} (fallback : f.Correct kind)
    (profile : Profile n) (policy : CutPolicy n) (legal : policy.Legal profile) :
    (wrapperProtocol p f).Legal profile policy := by
  intro seed u h tr d hu
  obtain ⟨t, _, hbefore, hpre, hpath⟩ := switch_paths hn ready f profile policy legal seed
  by_cases hut : u < t
  · have hb := hbefore u hut
    have hm := prefix_hist_count p profile policy seed u
    have hr := (hpre u hut.le).symm.trans hu
    rw [hr] at hb hm
    have hcap : tr.1 < globalCap n := lt_of_not_ge hb
    have he : (wrapperProtocol p f).next h = p.next h := wrapper_next_before p f hm hcap
    rw [he]
    exact ((ready profile policy legal seed).1 u h tr d hr hcap).1
  · have htu : t ≤ u := le_of_not_gt hut
    rcases hpath with ⟨hf, D, q, hr, _⟩ | ⟨start, tr₀, d₀, hr, cap, hafter⟩
    · have he := Replay.runFrom_return_absorbing (wrapperProtocol p f) profile policy seed _
        ((hpre t le_rfl).trans hr) htu
      change (wrapperProtocol p f).run profile policy seed u = .returned hf D q at he
      rw [hu] at he
      cases he
    · have he : t + (u - t) = u := by omega
      have hp := hafter (u - t)
      rw [he, hu] at hp
      have hs := (fallback profile policy legal seed start tr₀ d₀).1 _ _ _ _ hp.symm
      have hm := (wrapper_run_after p f profile policy seed start tr₀ d₀
        (by have H := prefix_hist_count p profile policy seed t; rwa [hr] at H)
        (first_at_cap hn p profile policy seed hr cap hbefore) (u - t)).2
      rw [← hp] at hm
      have hnxt : (wrapperProtocol p f).next h = (f.fromHistory start).next h :=
        wrapper_next_after p f hm.1.1 hm.2
      rw [hnxt]
      exact hs.1

/-- Execute the fallback after the first cap response, preserving the full history and query count. -/
theorem capWrapper {n : ℕ} (hn : 0 < n) {p : Protocol n} {kind : Kind}
    {gap maxIntervals : ℕ} (ready : PrefixReady p kind gap maxIntervals)
    {f : FallbackProgram n} (fallback : f.Correct kind) :
    ∃ wrapper : Protocol n, ∀ profile policy, policy.Legal profile →
      wrapper.Legal profile policy ∧ ∀ seed,
      let replay := prefixRun p profile policy seed
      let R := prefixCost p profile policy gap seed
      ∃ t ≤ prefixTime n gap,
        (∀ u ≤ t, wrapper.run profile policy seed u = replay u) ∧
        ∃ h D q s, wrapper.run profile policy seed (t + s) = .returned h D q ∧
          wrapper.queryCost profile policy seed = (q : ℝ≥0∞) ∧
          D.Complete ∧ D.Proportional kind profile ∧
          D.1 ≤ max maxIntervals n ∧ q ≤ 3 * R ∧ q ≤ 3 * globalCap n ∧
          ((replay t = .returned h D R ∧ q = R ∧ s = 0) ∨
            (∃ (start : History n) (tr : QueryHistory n) (draws : ℕ),
              replay t = .running start tr draws ∧ tr.1 = globalCap n ∧ R = globalCap n ∧
              D.Connected ∧ ∀ u ≤ s,
              wrapper.run profile policy seed (t + u) =
                (f.fromHistory start).runFrom profile policy seed
                  (.running start tr draws) u)) := by
  let wrapper := wrapperProtocol p f
  refine ⟨wrapper, fun profile policy legal => ⟨wrapper_is_legal hn ready fallback profile policy legal, ?_⟩⟩
  intro seed
  dsimp only
  obtain ⟨t, ht, _, hpre, hpath⟩ := switch_paths hn ready f profile policy legal seed
  refine ⟨t, ht, hpre, ?_⟩
  rcases hpath with ⟨h, D, q, hr, hq⟩ | ⟨start, tr, draws, hr, htr, hafter⟩
  · have hdone : PrefixTerminal (prefixRun p profile policy seed t) := by rw [hr]; trivial
    have hprefix : prefixCost p profile policy gap seed = q := by
      rw [prefixCost, prefix_absorb p profile policy seed hdone ht, hr]
      rfl
    have hReturn : wrapper.run profile policy seed (t + 0) = .returned h D q :=
      (hpre t le_rfl).trans hr
    have hCost := Replay.queryCost_of_return wrapper profile policy seed hReturn
    obtain ⟨hComp, hProp, hInt⟩ := (ready profile policy legal seed).2 t h D q hr
    refine ⟨h, D, q, 0, hReturn, hCost, hComp, hProp,
      hInt.trans (le_max_left _ _), ?_, by omega, Or.inl ?_⟩
    · rw [hprefix]
      omega
    · rw [hprefix]
      exact ⟨hr, rfl, rfl⟩
  · have hdone : PrefixTerminal (prefixRun p profile policy seed t) := by
      rw [hr]
      exact htr.ge
    have hprefix : prefixCost p profile policy gap seed = globalCap n := by
      rw [prefixCost, prefix_absorb p profile policy seed hdone ht, hr]
      exact htr
    obtain ⟨_, s, h, D, q, hReturn, _, hBudget, hComp, hConn, hProp, hInt⟩ :=
      fallback profile policy legal seed start tr draws
    have hR : wrapper.run profile policy seed (t + s) = .returned h D q :=
      (hafter s).trans hReturn
    have hCost := Replay.queryCost_of_return wrapper profile policy seed hR
    have hq : q ≤ 3 * globalCap n := by
      have hEven := (globalCap_bounds hn).2
      omega
    refine ⟨h, D, q, s, hR, hCost, hComp, hProp, hInt.trans (le_max_right _ _), ?_, hq,
      Or.inr ⟨start, tr, draws, hr, htr, hprefix, hConn, fun u _ => hafter u⟩⟩
    rwa [hprefix]

theorem evenPaz_spec {n : ℕ} (hn : 0 < n) (kind : Kind) :
    ∃ f : FallbackProgram n, f.Correct kind := by
  let f : FallbackProgram n :=
    ⟨EvenPazController.next kind Finset.univ EvenPaz.whole,
      EvenPazController.measurable_next kind Finset.univ EvenPaz.whole⟩
  refine ⟨f, fun profile policy hlegal seed start transcript draws => ?_⟩
  dsimp only
  have hnonempty : (Finset.univ : Finset (Agent n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hordered : EvenPaz.whole.1 ≤ EvenPaz.whole.2.1 := show (0 : Point) ≤ 1 from bot_le
  obtain ⟨D, g, paid, _, _, hRun, hPaid, hD, hNext⟩ :=
    EvenPazController.evenPazOn_spec kind Finset.univ EvenPaz.whole hnonempty hordered
      profile policy hlegal start transcript seed draws
  rw [Finset.card_univ, Fintype.card_fin] at hPaid
  change paid ≤ evenPazBudget n at hPaid
  have hSize : D.1 = n := by simpa using hD.1
  have hComp : D.Complete := fun x =>
    hD.2.2.2.1 x (by rw [EvenPaz.whole_points]; exact mem_univ x)
  have hProp : D.Proportional kind profile := by
    intro i
    have hc := hD.2.2.2.2 i (Finset.mem_univ i)
    rw [EvenPaz.whole_points, Finset.card_univ, Fintype.card_fin] at hc
    cases kind <;> exact hc
  refine ⟨?_, paid + 1, g.2.1, D, transcript.1 + paid, hRun, by omega, Nat.add_le_add_left hPaid _,
    hComp, hD.2.1, hProp, hSize.le⟩
  intro t h tr d hR
  rcases hNext t h tr d hR with ⟨q, he, hq⟩ | he
  · change (f.fromHistory start).next h = .inl q at he
    rw [he]
    constructor
    · cases q <;> exact hq
    · simp
  · change (f.fromHistory start).next h = .inr (.inr D) at he
    simp [he, LegalStep]

theorem expectedQueries_of_prefix {n : ℕ} (wrapper : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (R : Seed → ℕ) (A : ℕ) (hmeas : Measurable R)
    (hpoint : ∀ seed, wrapper.queryCost profile policy seed ≤ (3 * R seed : ℕ))
    (hmean : (∫⁻ seed, (R seed : ℝ≥0∞) ∂seedLaw) ≤ (A * n : ℕ)) :
    wrapper.expectedQueries profile policy ≤ (3 * A * n : ℕ) := by
  have hm : AEMeasurable (fun seed => (R seed : ℝ≥0∞)) seedLaw :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hmeas).aemeasurable
  calc
    wrapper.expectedQueries profile policy ≤ ∫⁻ seed, 3 * (R seed : ℝ≥0∞) ∂seedLaw :=
      lintegral_mono fun seed => by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpoint seed
    _ = 3 * (∫⁻ seed, (R seed : ℝ≥0∞) ∂seedLaw) := lintegral_const_mul'' _ hm
    _ ≤ 3 * ((A * n : ℕ) : ℝ≥0∞) := by gcongr
    _ = _ := by simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]

end FairDivision.Cake.Fallback
