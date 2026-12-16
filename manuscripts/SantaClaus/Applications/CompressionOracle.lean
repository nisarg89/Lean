import SantaClaus.Applications.RandomBuilder
import SantaClaus.Hardness.ListRates
import SantaClaus.Hardness.ScoreVerifier

/-! A single timed decision stage for every lifted compressed instance. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity Filter RateCompiler RunEnvelope
open scoped Classical

def Post (M : RandomMachine) (check : Word → Bool) (P : Prop) (out : Word) :=
  ∃ (v : Word) (T : ℕ), out = pack [v,List.replicate T true] ∧ TrialClaim M check P v T

def AfterTest (α : ℕ → ℝ) :=
  ∃ (M : RandomMachine) (check : Word → Bool), (fun w => [check w]) ∈ FP ∧
    ∀ {X : Type} {raw : X → Word} {P : X → Prop},
      (∀ x, GroupDecision.Testable .agents α (P x) (raw x)) →
        Poly raw (fun x => Post M check (P x))

def Inputs := {s : Source // s.lists ∧ 1 ≤ s.k ∧ s.bounded 14}

def Oracle (ε : ℝ) :=
  ∃ (F : Stage) (K : ℕ), StageFP F ∧ ∀ s : Source, s.lists → 1 ≤ s.k → s.bounded 14 →
    StageAccurate F s.bits s.yes ∧
    ∀ b : ℕ, (2:ℝ) ^ (K * bill ε s) ≤ b → ∀ c, F s.bits b c ≠ none

variable {α : ℕ → ℝ} {ε : ℝ}

-- uses:
theorem power_bound (ha : Factor α)
    (h : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → α n ≤ (2 : ℝ) ^ (C * lg n ^ (1 - ε))) :
    PowerFactor α ε := by
  obtain ⟨C,hC⟩ := h
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < α n := zero_lt_one.trans_le (ha n (by omega))
  have hl : 0 ≤ lg n := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast (show 1 ≤ n by omega))
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).mpr
  exact (hC n hn).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

-- uses: GroupDecision.decide scoreVerifier Poly.bind poly_of_fp frame_fp
theorem exact_post (h : Approx .agents α) : AfterTest α := by
  obtain ⟨D,_⟩ := h.2
  refine ⟨ignoreCoins D,fun _ => false,constFn_mem_FP [false],?_⟩
  intro X raw P ht
  apply (GroupDecision.decide scoreVerifier h ht).bind
  apply poly_of_fp (Cobham.appendFn_mem_FP (frame_fp id_mem_FP)
    (constFn_mem_FP (frame [] ++ [])))
  intro p
  refine ⟨p.val.2,0,rfl,?_⟩
  obtain ⟨b,hb,hh⟩ := p.property
  cases b
  · exact .inr (.inl ⟨hb,fun hp => Bool.false_ne_true (hh.mpr hp)⟩)
  · exact .inl ⟨hb,hh.mp rfl⟩

-- uses: scoreTest scoreVerifier
theorem random_post (h : RandomApprox .agents α) : AfterTest α := by
  obtain ⟨B,M,check,C,d,hc,hB⟩ := scoreTest scoreVerifier h
  refine ⟨M,check,hc,?_⟩
  intro X raw P ht
  refine ⟨B,C,d,?_⟩
  intro x
  obtain ⟨v,T,hv,hh⟩ := hB _ _ (ht x)
  exact ⟨_,hv,v,T,rfl,hh⟩

-- uses: ListRates.packet ListScale.positive ListScale.lower ListLengths.positive RunEnvelope.exp_small RunEnvelope.poly RunEnvelope.absorb Scale.Call.size Scale.Call.trans Scale.Call.time fixedAccurate fixedStops trialStage_fp
theorem build_oracle (he : 0 < ε) (he' : ε ≤ 1)
    (hr₄ : PowerRounding (ε/(4+ε))) (hr₆ : PowerRounding (ε/(6+ε)))
    (ha : Factor α) (hf : PowerFactor α ε) (hp : AfterTest α) :
    Oracle ε := by
  obtain ⟨G,L,hG⟩ := ListRates.packet α ε he he' hr₄ hr₆ ha hf 14
  obtain ⟨M,check,hc,hM⟩ := hp
  let f := fun s : Inputs => bill ε s.val
  have hl (s : Inputs) : 1 ≤ f s := by
    have hv := ListLengths.positive s.property.2.1
    rw [show f s = _ from (ListScale.positive (ε:=ε) s.property.2.1 hv).symm]
    exact (by norm_num : (1:ℝ) ≤ 2).trans (ListScale.lower he hv).2.2
  choose w hw ht using fun s : Inputs =>
    hG s.val s.property.1 s.property.2.1 s.property.2.2
  have run : (scale f hl).Call (fun s : Inputs => s.val.bits) w :=
    ⟨G,_,exp_small hl L,hw⟩
  obtain ⟨v,hv,hv'⟩ := RunEnvelope.poly run.size (hM ht)
  obtain ⟨B,C,d,hB⟩ := (run.trans hv).time
  refine ⟨_,C+d,trialStage_fp B M hc true,?_⟩
  intro s hs hk hb
  let x : Inputs := ⟨s,hs,hk,hb⟩
  obtain ⟨y,T,hy,hh⟩ := hv' x
  have hr := (hB x).mono (absorb (hl x) C d)
  rw [hy] at hr
  exact ⟨fixedAccurate hr hh,fixedStops hr hh⟩

end SantaClaus.Compression
