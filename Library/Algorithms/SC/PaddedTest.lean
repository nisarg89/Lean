import Algorithms.SC.TrialRace

/-! Fixed-time compilation of a polynomial Boolean test supplied with a
unary budget and an explicitly bounded block of unbiased random bits. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical ENNReal

abbrev PaddedTest := Word → ℕ → Word → Bool

def PaddedTestFP (F : PaddedTest) : Prop :=
  ∀ {x c : Word → Word} {s : Word → ℕ}, x ∈ FP → UnaryFn s → c ∈ FP →
    (fun z => [F (x z) (s z) (c z)]) ∈ FP

def tapePlan (b k : ℕ) := pack [List.replicate b true,List.replicate k true]

def paddedBatch (F : PaddedTest) (x : Word) (b k s : ℕ) (coins : Word) :=
  repeatTape (stageClock s) (fun c => some (F x b (c.take k))) (stageTrials s) coins

def paddedStage (B : Machine) (F : PaddedTest) : Stage := fun x s c =>
  let w := constructorResult B x (s+1)
  if w.length = 0 then none else
    some (decide (paddedBatch F x (fieldAt w.tail 0).length (fieldAt w.tail 1).length s c = some true))

variable {B : Machine} {F : PaddedTest} {x : Word} {b k s : ℕ} {T : ℝ} {P : Prop}

-- uses: bitAverage_append bitAverage_const
theorem prefix_probability (P : Word → Prop) (h : k ≤ s) :
    eventProb s (fun c => P (c.take k)) = eventProb k P := by
  unfold eventProb
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bitAverage_append]
  conv_rhs => unfold bitAverage
  rw [bitAverage]
  apply congrArg (· / (2:ℝ)^k)
  apply Finset.sum_congr rfl
  intro b _
  have he (w : Word) : (List.ofFn b ++ w).take k = List.ofFn b := by simp
  simp only [he,bitAverage_const]

-- uses: repeatTape_flags stageUnary
theorem paddedBatch_fp (hf : PaddedTestFP F)
    {x c : Word → Word} {b k s : Word → ℕ} (hx : x ∈ FP) (hb : UnaryFn b)
    (hk : UnaryFn k) (hs : UnaryFn s) (hc : c ∈ FP) :
    FPPred (fun z => paddedBatch F (x z) (b z) (k z) (s z) (c z) = some true) := by
  let input := fun z => (tapeSlice (stageClock (s (pairFst z))) (c (pairFst z))
    (pairSnd z).length).take (k (pairFst z))
  have ht := (stageUnary hs).1
  have hi : input ∈ FP := take_mem_FP
    (take_mem_FP (drop_mem_FP (mem_FP_comp pairFst_mem_FP hc)
      (UnaryFn.index.mul ht.lift)) ht.lift) hk.lift
  have h := FPPred.of_flag (hf (mem_FP_comp pairFst_mem_FP hx) hb.lift hi)
  refine (FPPred.exists_lt (stageUnary hs).2.1 h).of_iff fun z => ?_
  simp only [paddedBatch,(repeatTape_flags ..).1,input,Function.comp_apply,pairFst_pair,pairSnd_pair,
    List.length_replicate,Option.some.injEq]

-- uses: constructorComplete fieldAt_pack
theorem paddedStage_complete (hb : Runs B x (tapePlan b k) T) (hs : T ≤ ↑(s+1 : ℕ)) (c : Word) :
    paddedStage B F x s c = some (decide (paddedBatch F x b k s c = some true)) := by
  simp (disch := simp) only [paddedStage,constructorComplete hb hs,List.length_cons,
    Nat.succ_ne_zero,↓reduceIte,List.tail_cons,tapePlan,fieldAt_pack,
    List.getElem_cons_zero,List.getElem_cons_succ,List.length_replicate]

-- uses: paddedBatch_fp constructorResult_fp fieldAt_fp
theorem paddedStage_fp (B : Machine) (hf : PaddedTestFP F) : StageFP (paddedStage B F) := by
  intro a w n ha hn hw
  have hv := constructorResult_fp B ha (hn.add (UnaryFn.const 1))
  have ht := stackAction_fp hv .pop
  have hf' := paddedBatch_fp hf ha (UnaryFn.length (fieldAt_fp ht (UnaryFn.const 0)))
    (UnaryFn.length (fieldAt_fp ht (UnaryFn.const 1))) hn hw
  apply mem_FP_of_eq ((FPPred.eq (UnaryFn.length hv) (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP []) hf'.flag_mem_FP)
  intro z
  by_cases h : (constructorResult B (a z) (n z+1)).length = 0 <;>
    simp only [paddedStage,h,↓reduceIte] <;> rfl

-- uses: prefix_probability allVotes eventProb_not eventProb_nonneg stageAmplify
theorem paddedBatch_error (hl : b ≤ s+1) (hk : k ≤ s+1)
    (hp : 1 / ((b:ℝ)+1) ≤ eventProb k (fun c => F x b c = true)) :
    eventProb (stageWidth s) (fun c => paddedBatch F x b k s c ≠ some true) ≤
      stageError s := by
  let f := fun c : Word => some (F x b (c.take k))
  have hk' : k ≤ stageClock s := hk.trans (by
    apply (Nat.le_succ (s+1)).trans
    exact Nat.le_self_pow (by decide) (s+2))
  have hp' : 1 / (2*((s:ℝ)+1)) ≤ eventProb k (fun c => F x b c = true) := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hp
    have : (b:ℝ) ≤ s+1 := by exact_mod_cast hl
    linarith
  have eq : eventProb (stageClock s) (fun c => f c ≠ some true) =
      1 - eventProb k (fun c => F x b c = true) := by
    simp only [f,ne_eq,Option.some.injEq,eventProb_not]
    rw [prefix_probability (fun c => F x b c = true) hk']
  change eventProb (stageTrials s * stageClock s)
    (fun c => repeatTape (stageClock s) f (stageTrials s) c ≠ some true) ≤ _
  rw [(allVotes _ _ _).2]
  exact (pow_le_pow_left₀ (eventProb_nonneg ..)
    (eq.le.trans (sub_le_sub_left hp' 1)) _).trans (stageAmplify s)

-- uses: paddedStage_complete constructorSound Runs.unique Runs.length_le paddedBatch_error repeatTape_flags bitAverage_const
theorem paddedStage_accurate (hb : Runs B x (tapePlan b k) T)
    (hy : P → 1 / ((b:ℝ)+1) ≤ eventProb k (fun c => F x b c = true))
    (hn : ¬ P → ∀ c, F x b c ≠ true) : StageAccurate (paddedStage B F) x P := by
  intro n
  rcases constructorSound B x (n+1) with hh | ⟨v,_,hu⟩
  · simp [paddedStage,hh,eventProb,bitAverage_const]
    unfold stageError
    intros
    positivity
  obtain rfl := hu.unique hb
  have hl : (tapePlan b k).length ≤ n+1 := by exact_mod_cast hu.length_le
  simp [tapePlan,pack,frame] at hl
  simp only [paddedStage_complete hu le_rfl,Option.some.injEq,decide_eq_false_iff_not]
  refine ⟨fun hp => paddedBatch_error (by omega) (by omega) (hy hp),?_⟩
  intro hP c
  simp only [ne_eq,Option.some.injEq,decide_eq_true_eq,paddedBatch,(repeatTape_flags ..).1]
  exact fun ⟨_,_,h⟩ => hn hP _ h

-- uses: paddedStage_fp paddedStage_complete paddedStage_accurate compileStages fixedTimeout StageMachine.halts StageMachine.accurate StageMachine.expected Runs.pos
theorem paddedDecision (hf : PaddedTestFP F) (B : Machine) :
    ∃ (M : RandomMachine) (C d : ℕ), ∀ (x : Word) (P : Prop) (b k : ℕ) (T : ℝ),
      Runs B x (tapePlan b k) T →
      (P → 1 / ((b:ℝ)+1) ≤ eventProb k (fun c => F x b c = true)) →
      (¬ P → ∀ c, F x b c ≠ true) →
      HaltsBy M x ((C:ℝ)*(x.length + T + 1 : ℝ)^d) ∧
      (P → 2 / 3 ≤ Mass M x (· = [true])) ∧
      (¬ P → Mass M x (· = [false]) = 1) := by
  obtain ⟨Q,A,d,h⟩ := compileStages (paddedStage_fp B hf)
  refine ⟨raceMachine Q,A*3^(d+1)+2,d+1,?_⟩
  intro x P b k T hb hy hn
  have hs (s : ℕ) (hh : T ≤ s) (w : Word) : paddedStage B F x s w ≠ none := by
    rw [paddedStage_complete hb (hh.trans (by exact_mod_cast Nat.le_succ s))]
    simp
  have he := h.expected hb.pos.le (fixedTimeout hb.pos.le hs)
  exact ⟨h.halts hb.pos.le hs,h.accurate (paddedStage_accurate hb hy hn)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)⟩

end SantaClaus

