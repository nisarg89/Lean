import SantaClaus.Applications.MinDecision
import Algorithms.SC.TrialStages

/-! Packaging a single application trial with a unary upper bound on
expected time. An early negative certificate needs no solver call. -/
noncomputable section
namespace SantaClaus.MinGroup
open Complexity
open scoped Classical ENNReal

variable {d : ℕ} {R : GapSource → Word → Prop} {good : Source → ℕ → ℕ → Prop}

def requestTest (a : ℕ) (w : Word) :=
  if 0 < w.length then pack [fieldAt w 0,w,List.replicate a true] else [false]

def budgetTest (C k : ℕ) (w : Word) := C*((fieldAt w 0).length+1)^k

def fullTest (a C k : ℕ) (w : Word) := pack [requestTest a w,List.replicate (budgetTest C k w) true]

def Trials (d : ℕ) (good : Source → ℕ → ℕ → Prop) : Prop :=
  ∃ (P : Machine) (K : ℕ) (M : RandomMachine) (check : Word → Bool),
    (fun w => [check w]) ∈ FP ∧ ∀ (s : Source) (t H : ℕ), Allowed s d t H → good s t H →
    ∃ w T, Runs P (EqualityMachine.input s t H) (pack [w,List.replicate T true])
      ((2:ℝ)^((K:ℝ)*H)) ∧ TrialClaim M check s.yes w T

def Passes (M : RandomMachine) (test : Word → Prop) (a C k : ℕ)
    (s : Source) (w : Word) : Prop :=
  MeanTime M (fieldAt w 0) ≤ (C:ℝ≥0∞)*((fieldAt w 0).length + 1 : ℝ≥0∞)^k ∧
  (s.yes → 1/(a:ℝ) ≤ Mass M (fieldAt w 0) (fun z => test (frame w ++ z))) ∧
  (¬s.yes → Mass M (fieldAt w 0) (fun z => ¬test (frame w ++ z)) = 1)

theorem fullTest_fp (a C k : ℕ) : fullTest a C k ∈ FP := by
  have h₀ := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have it := Cobham.appendFn_mem_FP (frame_fp h₀)
    (Cobham.appendFn_mem_FP (frame_fp id_mem_FP)
      (constFn_mem_FP (pack [List.replicate a true])))
  have p := FPPred.lt (UnaryFn.const 0) (UnaryFn.length id_mem_FP)
  have hr : requestTest a ∈ FP := p.ite_mem_FP it (constFn_mem_FP [false])
  have hb : UnaryFn (budgetTest C k) :=
    (UnaryFn.const C).mul (((UnaryFn.length h₀).add (UnaryFn.const 1)).pow_const k)
  exact Cobham.appendFn_mem_FP (frame_fp hr)
    (Cobham.appendFn_mem_FP (frame_fp hb.mem_FP) (constFn_mem_FP []))

-- uses: fullTest_fp runs_of_fp renderTime
theorem trials (builder : Builder d R) {test : Word → Prop} (hc : FPPred test)
    {M : RandomMachine} {a C k : ℕ} (ha : 0 < a)
    (algorithm : ∀ j : Job d R good, j.w ≠ [] → Passes M test a C k j.s j.w) :
    Trials d good := by
  obtain ⟨A,U,e,encode⟩ := runs_of_fp (fullTest_fp a C k)
  obtain ⟨P,B,hB,b⟩ := builder
  obtain ⟨K,_,time⟩ := renderTime (by exact_mod_cast hB : (0:ℝ)<B) U e
  obtain ⟨D,hD⟩ := exists_nat_ge K
  refine ⟨compose P A,D,M,fun w => decide (test w),hc.flag_mem_FP,?_⟩
  intro s t H hv hg
  obtain ⟨w,hw,result⟩ := b s t H hv
  have run := time (hv.2.1.trans hv.2.2.2.1) hw (encode w)
  refine ⟨requestTest a w,budgetTest C k w,run.mono (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (mul_le_mul_of_nonneg_right hD (by positivity))),?_⟩
  by_cases h : w = []
  · have no : ¬s.yes := by
      rcases result with ⟨_,no⟩ | ⟨_,_,_,_,_,_,ne,_⟩
      · exact no
      · exact (ne h).elim
    exact Or.inr (Or.inl ⟨by simp [requestTest,h],no⟩)
  obtain ⟨ht,yes,no⟩ := algorithm ⟨s,t,H,w,hv,hg,result⟩ h
  refine Or.inr (Or.inr ⟨fieldAt w 0,w,a,?_,ha,?_,?_,?_⟩)
  · simp [requestTest,h]
  · rw [ENNReal.ofReal_natCast]
    simpa only [budgetTest,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
      Nat.cast_one] using ht
  · simpa only [decide_eq_true_eq] using yes
  · simpa only [decide_eq_false_iff_not] using no

end SantaClaus.MinGroup
