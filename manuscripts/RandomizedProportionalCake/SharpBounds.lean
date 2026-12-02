import RandomizedProportionalCake.SharpBoundsModel
import RandomizedProportionalCake.Lower.ConnectedLowerBound
import RandomizedProportionalCake.Lower.DeterministicLowerBound
import RandomizedProportionalCake.Upper.CapWrapper
import FairDivision.Cake.Protocol.LegalCutPolicy

/-! # Sharp query orders for the revised manuscript -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake

open FairDivision.Cake

open MeasureTheory TranscriptExtension
open scoped ENNReal

private instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

/-- A fictitious draw on an out-of-play history becomes a return. No legal run
of the divide-and-conquer protocol visits this branch. -/
private def deterministicStep {n : ℕ} : Step n → Step n
  | .inl q => .inl q
  | .inr (.inl _) => .inr (.inr ⟨0,Fin.elim0⟩)
  | .inr (.inr D) => .inr (.inr D)

private theorem measurable_deterministicStep {n : ℕ} : Measurable (@deterministicStep n) := by
  have hQuery : Measurable (Sum.inl : Query n → Step n) := measurable_inl
  have hDraw : Measurable (fun _ : Unit => (.inr (.inr ⟨0,Fin.elim0⟩) : Step n)) :=
    measurable_const
  have hReturn : Measurable (fun D : Division n => (.inr (.inr D) : Step n)) :=
    measurable_inr.comp measurable_inr
  exact hQuery.sumElim (hDraw.sumElim hReturn)

private def deterministicProtocol {n : ℕ} (p : Protocol n) : Protocol n :=
  ⟨deterministicStep ∘ p.next, measurable_deterministicStep.comp p.measurable_next⟩

private theorem deterministicProtocol_isDeterministic {n : ℕ} (p : Protocol n) :
    IsDeterministic (deterministicProtocol p) := by
  intro h
  change deterministicStep (p.next h) ≠ .inr (.inl ())
  rcases p.next h with q | u | D <;> simp [deterministicStep]

private theorem deterministicStep_eq {n : ℕ} (s : Step n) (h : s ≠ .inr (.inl ())) :
    deterministicStep s = s := by
  rcases s with q | ⟨⟩ | D
  · rfl
  · exact (h rfl).elim
  · rfl

private theorem deterministicProtocol_replay {n : ℕ} (p : Protocol n) (μ : Profile n)
    (policy : CutPolicy n) (seed : Seed)
    (hDraw : ∀ t h tr d, p.run μ policy seed t = .running h tr d →
      p.next h ≠ .inr (.inl ())) :
    ∀ t, (deterministicProtocol p).run μ policy seed t = p.run μ policy seed t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    change (deterministicProtocol p).advance μ policy seed
        ((deterministicProtocol p).run μ policy seed t) =
      p.advance μ policy seed (p.run μ policy seed t)
    rw [ih]
    cases ht : p.run μ policy seed t with
    | returned => rfl
    | running h tr d =>
      have h : (deterministicProtocol p).next h = p.next h :=
        deterministicStep_eq _ (hDraw t h tr d ht)
      simp only [Protocol.advance, h]

/-- Divide-and-conquer for both problems. The returned division is complete and
connected, and the bound holds at every legal profile, oracle and tape. -/
theorem divide_and_conquer_queries {n : ℕ} (kind : Kind) (hn : 0 < n) :
    ∃ p : Protocol n, IsDeterministic p ∧ p.Solves kind (fun _ D => D.Connected) ∧
      ∀ profile policy, policy.Legal profile → ∀ seed,
        p.queryCost profile policy seed ≤ ((2 * n * Nat.clog 2 n : ℕ) : ℝ≥0∞) := by
  obtain ⟨f,hf⟩ := Fallback.evenPaz_spec hn kind
  let raw := f.fromHistory History.empty
  let p := deterministicProtocol raw
  have hReplay (μ : Profile n) (policy : CutPolicy n) (hPol : policy.Legal μ) (seed : Seed) :
      ∀ t, p.run μ policy seed t = raw.run μ policy seed t := by
    apply deterministicProtocol_replay
    intro t h tr d ht
    exact ((hf μ policy hPol seed History.empty QueryHistory.empty 0).1 t h tr d ht).2
  have hReturn (μ : Profile n) (policy : CutPolicy n) (hPol : policy.Legal μ) (seed : Seed) :
      ∃ t h D q, p.run μ policy seed t = .returned h D q ∧
        q ≤ 2 * n * Nat.clog 2 n ∧ D.Complete ∧ D.Proportional kind μ ∧ D.Connected := by
    obtain ⟨t,h,D,q,ht,_,hq,hD,hC,hP,_⟩ :=
      (hf μ policy hPol seed History.empty QueryHistory.empty 0).2
    change q ≤ 0 + (2 * n * Nat.clog 2 n) at hq
    exact ⟨t,h,D,q,(hReplay μ policy hPol seed t).trans ht,
      by simpa only [Nat.zero_add] using hq,hD,hP,hC⟩
  refine ⟨p,deterministicProtocol_isDeterministic raw,?_,?_⟩
  · intro μ policy hPol
    constructor
    · intro seed t h tr d ht
      rw [hReplay μ policy hPol seed t] at ht
      have hc := (hf μ policy hPol seed History.empty QueryHistory.empty 0).1 t h tr d ht
      change Fallback.LegalStep μ (deterministicStep (raw.next h))
      rw [deterministicStep_eq _ hc.2]
      exact hc.1
    · intro seed
      obtain ⟨t,h,D,q,ht,_,hD,hP,hC⟩ := hReturn μ policy hPol seed
      exact ⟨t,h,D,q,ht,hD,hP,hC⟩
  · intro μ policy hPol seed
    obtain ⟨t,h,D,q,ht,hq,_,_,_⟩ := hReturn μ policy hPol seed
    rw [Replay.queryCost_of_return p μ policy seed ht]
    exact_mod_cast hq

private theorem log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private theorem budget_le_log {n : ℕ} (hn : 2 ≤ n) :
    ((2 * n * Nat.clog 2 n : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 / Real.log 2) * (n : ℝ) * Real.log n) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : Real.log (2 : ℝ) ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hunit : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ log_two_pos, one_mul]
    exact hsmall
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have h := Real.natCeil_logb_natCast 2 n
    norm_num at h
    rw [← h]
    exact (Nat.ceil_lt_add_one (zero_le_one.trans hunit)).le
  have hr : (((2 * n * Nat.clog 2 n : ℕ)) : ℝ) ≤
      (4 / Real.log 2) * (n : ℝ) * Real.log n := by
    push_cast
    calc
      (2 : ℝ) * n * (Nat.clog 2 n : ℝ) ≤ (2 : ℝ) * n * (Real.logb 2 n + 1) :=
        mul_le_mul_of_nonneg_left hclog (by positivity)
      _ ≤ (2 : ℝ) * n * (2 * Real.logb 2 n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [Real.logb]; ring
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hr

theorem connected_log_queries_upper : ∀ kind : Kind, ConnectedLogUpper kind := by
  intro kind
  refine ⟨4 / Real.log 2, div_pos (by norm_num) log_two_pos, ?_⟩
  intro n hn
  obtain ⟨p,_,hSolves,hCost⟩ := divide_and_conquer_queries kind (by omega : 0 < n)
  refine ⟨p,hSolves,?_⟩
  intro μ policy hPol
  change (∫⁻ seed, p.queryCost μ policy seed ∂seedLaw) ≤ _
  calc
    _ ≤ ∫⁻ _ : Seed, ENNReal.ofReal ((4 / Real.log 2) * (n : ℝ) * Real.log n) ∂seedLaw :=
      lintegral_mono fun seed => (hCost μ policy hPol seed).trans (budget_le_log hn)
    _ = _ := by simp

theorem deterministic_log_queries_upper : ∀ kind : Kind, DeterministicLogUpper kind := by
  intro kind
  refine ⟨4 / Real.log 2, div_pos (by norm_num) log_two_pos, ?_⟩
  intro n hn
  obtain ⟨p,hDet,hSolves,hCost⟩ := divide_and_conquer_queries kind (by omega : 0 < n)
  exact ⟨p,hDet,hSolves,fun μ pol hl => (hCost μ pol hl deterministicSeed).trans (budget_le_log hn)⟩

/-- Revised Theorem 3 with its matching upper bound. -/
theorem connected_queries_theta : ∀ kind : Kind, ConnectedSharp kind := by
  intro kind
  obtain ⟨c,hc,n₀,hn₀,hlower⟩ := connected_queries_lower_bound
  exact ⟨connected_log_queries_upper kind, c,hc,n₀,hn₀,
    fun n hn p hp => hlower n hn kind p hp⟩

/-- Revised Theorem 4. The ordinary-cake lower bound allows partial output. -/
theorem deterministic_queries_theta : ∀ kind : Kind, DeterministicSharp kind := by
  intro kind
  refine ⟨deterministic_log_queries_upper kind,?_⟩
  cases kind with
  | cake => exact deterministic_cake_queries_lower_bound 1 (by norm_num) le_rfl
  | burntCake => exact deterministic_burnt_cake_queries_lower_bound

/-- Integrate the audited a.s. n-query bound on the uniform-length profile. -/
theorem linear_expected_queries_lower_bound : ∀ kind : Kind, LinearLower kind := by
  intro kind n hn p hp
  obtain ⟨μ,hμ⟩ := LinearLowerBound.exists_uniform_length n
  obtain ⟨policy,hPol⟩ := Replay.exists_legal_cutPolicy μ
  refine ⟨μ,policy,hPol,?_⟩
  have hAE := LinearLowerBound.linear_query_lower_bound hn p kind hp μ hμ policy hPol
  change (n : ℝ≥0∞) ≤ (∫⁻ seed, p.queryCost μ policy seed ∂seedLaw)
  calc
    _ = ∫⁻ _ : Seed, (n : ℝ≥0∞) ∂seedLaw := by simp
    _ ≤ _ := lintegral_mono_ae (hAE.mono fun _ ⟨_,_,_,_,_,_,_,hCount⟩ => hCount)

theorem cake_queries_theta_of_linearUpper (h : LinearUpper .cake) : LinearSharp .cake :=
  ⟨h,linear_expected_queries_lower_bound .cake⟩

theorem burnt_cake_queries_theta_of_linearUpper (h : LinearUpper .burntCake) :
    LinearSharp .burntCake :=
  ⟨h,linear_expected_queries_lower_bound .burntCake⟩

end RandomizedProportionalCake
