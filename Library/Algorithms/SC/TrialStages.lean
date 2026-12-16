import Algorithms.SC.BatchFP
import Algorithms.SC.Search
import Algorithms.SC.Unary

/-! One clocked attempt to run a verified decision test. -/
namespace SantaClaus
noncomputable section
open Complexity
open scoped ENNReal

def TrialClaim (M : RandomMachine) (check : Word → Bool) (P : Prop) (w : Word) (T : ℝ) : Prop :=
  (w = [true] ∧ P) ∨ (w = [false] ∧ ¬P) ∨
  ∃ (x y : Word) (a : ℕ), w = pack [x,y,List.replicate a true] ∧ 0 < a ∧
    MeanTime M x ≤ ENNReal.ofReal T ∧
    (P → 1 / (a : ℝ) ≤ Mass M x (fun z => check (frame y ++ z) = true)) ∧
    (¬P → Mass M x (fun z => check (frame y ++ z) = false) = 1)

def stageClock (s : ℕ) := (s+2)^5
def stageTrials (s : ℕ) := 2*(s+1)*(3*(s+1)*(s+2))
def stageWidth (s : ℕ) := stageTrials s * stageClock s
def stageError (s : ℕ) := 1 / (3 * ((s:ℝ)+1) * (s+2))

abbrev Stage := Word → ℕ → Word → Option Bool

def StageFP (F : Stage) : Prop :=
  ∀ {x w : Word → Word} {s : Word → ℕ}, x ∈ FP → UnaryFn s → w ∈ FP →
    (fun z => (F (x z) (s z) (w z)).toList) ∈ FP

def StageAccurate (F : Stage) (x : Word) (P : Prop) : Prop :=
  ∀ s, (P → eventProb (stageWidth s) (fun b => F x s b = some false) ≤ stageError s) ∧
    (¬P → ∀ b, F x s b ≠ some true)

def StageTimeout (F : Stage) (x : Word) (t : ℕ) (T : ℝ) : Prop :=
  ∀ b : ℕ, t ≤ b → T ≤ b →
    let s := Nat.pair b t
    (s+2 : ℝ) * eventProb (stageWidth s) (fun w => F x s w = none) ≤ 6*T

def batchCheck (M : RandomMachine) (check : Word → Bool) (fixed : Bool) (s : ℕ)
    (w coins : Word) : Option Bool :=
  if w.length = 0 then none else if w.length = 1 then w.head? else
  let f := vote M (fieldAt w 0) (fun r => check (frame (fieldAt w 1) ++ r))
  let a := repeatTape (stageClock s) f (stageTrials s) coins
  if fixed then some (a.getD false) else a

def pollConstructor (B : Machine) (fixed : Bool) (x : Word) (s : ℕ) :=
  let y := if fixed then x else searchInput x (Nat.unpair s).2
  let q := (constructorResult B y (s+1)).tail
  if fixed then fieldAt q 0 else q

def trialStage (B : Machine) (M : RandomMachine) (check : Word → Bool) (fixed : Bool) : Stage :=
  fun x s coins => batchCheck M check fixed s (pollConstructor B fixed x s) coins

theorem stageUnary {s : Word → ℕ} (hs : UnaryFn s) :
    UnaryFn (fun z => stageClock (s z)) ∧ UnaryFn (fun z => stageTrials (s z)) ∧
    UnaryFn (fun z => stageWidth (s z)) := by
  have h1 := hs.add (UnaryFn.const 1)
  have h2 := hs.add (UnaryFn.const 2)
  have hc := h2.pow_const 5
  have hr := ((UnaryFn.const 2).mul h1).mul (((UnaryFn.const 3).mul h1).mul h2)
  exact ⟨hc,hr,hr.mul hc⟩

theorem stageTrials_bound (s : ℕ) : stageTrials s ≤ 6*(s+2)^3 := by
  unfold stageTrials
  calc
    _ ≤ 2*(s+2)*(3*(s+2)*(s+2)) := by gcongr <;> omega
    _ = _ := by ring

theorem stageClock_lower (s : ℕ) :
    ((s+1 : ℕ) : ℝ) ≤ (stageClock s : ℝ) * (1 / (2*((s : ℝ)+1))) := by
  have hu : 2*(s+1)*(s+1) ≤ stageClock s := by
    calc
      _ ≤ (s+2)*(s+2)*(s+2) := by gcongr <;> omega
      _ = (s+2)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < s+2) (by decide : 3 ≤ 5)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hv : (2:ℝ)*(s+1)*(s+1) ≤ stageClock s := by exact_mod_cast hu
  push_cast
  linarith

-- uses: amplify_inverse
theorem stageAmplify (s : ℕ) :
    (1 - 1 / (2*((s : ℝ)+1)))^stageTrials s ≤ stageError s := by
  have he := amplify_inverse (show 0 < 2*(s+1) by omega) (3*(s+1)*(s+2))
  push_cast at he
  unfold stageError stageTrials
  exact he.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

-- uses: fieldAt_pack
theorem packetDecode (M : RandomMachine) (check : Word → Bool) (fixed : Bool)
    (s : ℕ) (x y : Word) (a : ℕ) (coins : Word) :
    batchCheck M check fixed s (pack [x,y,List.replicate a true]) coins =
      let f := vote M x (fun r => check (frame y ++ r))
      let b := repeatTape (stageClock s) f (stageTrials s) coins
      if fixed then some (b.getD false) else b := by
  have hl : 1 < (pack [x,y,List.replicate a true]).length := by
    simp [pack,frame]
    omega
  rw [batchCheck,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp (disch := simp) only [fieldAt_pack,List.getElem_cons_succ,List.getElem_cons_zero]

-- uses: stageTrials_bound
theorem stageWidth_bound (s : ℕ) : stageWidth s ≤ 6*(s+2)^8 := by
  rw [stageWidth,stageClock]
  exact (Nat.mul_le_mul_right _ (stageTrials_bound s)).trans (le_of_eq (by ring))

-- uses: repeatVote_fp constructorResult_fp stageUnary unary_unpair fieldAt_fp stackAction_fp
theorem trialStage_fp (B : Machine) (M : RandomMachine) {check : Word → Bool}
    (hc : (fun w => [check w]) ∈ FP) (fixed : Bool) : StageFP (trialStage B M check fixed) := by
  intro x w s hx hs hw
  have hy : (fun z => if fixed then x z else searchInput (x z) (Nat.unpair (s z)).2) ∈ FP := by
    cases fixed
    · exact Cobham.appendFn_mem_FP (unary_unpair hs).2.mem_FP
        (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hx)
    · exact hx
  have hq := stackAction_fp (constructorResult_fp B hy (hs.add (UnaryFn.const 1))) .pop
  let p := fun z => pollConstructor B fixed (x z) (s z)
  have hp : p ∈ FP := by
    cases fixed
    · exact hq
    · exact fieldAt_fp hq (UnaryFn.const 0)
  let v := fun z => repeatTape (stageClock (s z))
    (vote M (fieldAt (p z) 0) (fun r => check (frame (fieldAt (p z) 1) ++ r)))
      (stageTrials (s z)) (w z)
  have hv : (fun z => (v z).toList) ∈ FP := repeatVote_fp M hc (stageUnary hs).1
    (stageUnary hs).2.1 (fieldAt_fp hp (UnaryFn.const 0)) (fieldAt_fp hp (UnaryFn.const 1)) hw
  have hd (b : Bool) : (fun z => (if b then some ((v z).getD false) else v z).toList) ∈ FP := by
    cases b
    · exact hv
    · refine mem_FP_of_eq ((FPPred.getBit hv (UnaryFn.const 0)).flag_mem_FP) fun z => ?_
      rcases v z with _|(_|_) <;> rfl
  refine mem_FP_of_eq ((FPPred.eq (UnaryFn.length hp) (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP []) ((FPPred.eq (UnaryFn.length hp) (UnaryFn.const 1)).ite_mem_FP hp
      (hd fixed))) fun z => ?_
  change (if (p z).length = 0 then [] else if (p z).length = 1 then p z else _) =
    (batchCheck M check fixed (s z) (p z) (w z)).toList
  rw [batchCheck]
  by_cases h : (p z).length = 0
  · rw [ite_eq_left h,ite_eq_left h]; rfl
  rw [ite_eq_right h,ite_eq_right h]
  by_cases h1 : (p z).length = 1
  · rw [ite_eq_left h1,ite_eq_left h1]
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp h1
    rw [ha]; rfl
  rw [ite_eq_right h1,ite_eq_right h1]

-- uses: earlyFailure fixedFailure noFalsePositive stageClock_lower stageAmplify packetDecode
theorem batchCheck_correct {M : RandomMachine} {check : Word → Bool} {P : Prop}
    {w : Word} {s : ℕ} {T : ℝ} (fixed : Bool) (ht : fixed = true → T ≤ (s+1:ℕ))
    (hl : w.length ≤ s+1) (h : TrialClaim M check P w T) :
    (P → eventProb (stageWidth s) (fun b => batchCheck M check fixed s w b = some false)
      ≤ stageError s) ∧ (¬P → ∀ b, batchCheck M check fixed s w b ≠ some true) := by
  rcases h with ⟨rfl,hP⟩|⟨rfl,hP⟩|⟨x,y,a,rfl,ha,hr,hy,hn⟩
  · simp [batchCheck,hP,eventProb,bitAverage_const]
    unfold stageError
    positivity
  · simp [batchCheck,hP]
  have ha' : a ≤ s+1 := by simp [pack,frame] at hl; omega
  let p := 1 / (2*((s : ℝ)+1))
  let c := fun w => check (frame y ++ w)
  have ff (u : Option Bool) : some (u.getD false) = some false ↔ u ≠ some true := by
    rcases u with _|(_|_) <;> decide
  have ft (u : Option Bool) : some (u.getD false) ≠ some true ↔ u ≠ some true := by
    rcases u with _|(_|_) <;> decide
  constructor
  · intro hP
    have hp : 2*p ≤ Mass M x (fun w => c w = true) := by
      apply le_trans _ (hy hP)
      have he : 2*p = 1 / ((s:ℝ)+1) := by unfold p; field_simp
      rw [he]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ha')
    cases fixed
    · simp only [packetDecode,Bool.false_eq_true,ite_false,stageWidth]
      exact (earlyFailure (check:=c) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr)
        (p:=p) (by linarith [show 0 ≤ p by unfold p; positivity]) _ _).trans (stageAmplify s)
    · simp only [packetDecode,ite_true,ff,stageWidth]
      exact (fixedFailure (T:=((s+1:ℕ):ℝ)) (check:=c) (by positivity)
        (hr.trans (ENNReal.ofReal_le_ofReal (ht rfl))) hp
        (by unfold stageClock; positivity) (stageClock_lower s) _).trans (stageAmplify s)
  · intro hP b
    cases fixed <;> simp only [packetDecode,ite_true,Bool.false_eq_true,ite_false,ft] <;>
      exact noFalsePositive (check:=c) (hn hP) _ _ b

-- uses: timeoutBound stageTrials_bound packetDecode
theorem batchCheck_timeout {M : RandomMachine} {check : Word → Bool} {P : Prop}
    {w : Word} {T : ℝ} (s : ℕ) (ht : 0 ≤ T) (h : TrialClaim M check P w T) :
    (s+2 : ℝ) * eventProb (stageWidth s) (fun b => batchCheck M check false s w b = none) ≤
      6*T := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨x,y,a,rfl,_,hr,_,_⟩
  · simp [batchCheck,eventProb,bitAverage_const]; positivity
  · simp [batchCheck,eventProb,bitAverage_const]; positivity
  simp only [packetDecode,Bool.false_eq_true,ite_false,stageWidth]
  have hu := timeoutBound ht hr (fun w => check (frame y ++ w)) (stageClock s) (stageTrials s)
  have hl : ((s:ℝ)+2) * stageTrials s ≤ 6 * (stageClock s : ℝ) := by
    have hh : (s+2) * stageTrials s ≤ 6 * stageClock s := by
      calc
        _ ≤ (s+2) * (6*(s+2)^3) := Nat.mul_le_mul_left _ (stageTrials_bound s)
        _ = 6*(s+2)^4 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5))
    exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < stageClock s by unfold stageClock; positivity)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hl ht).trans (le_of_eq (by ring))

variable {B : Machine} {M : RandomMachine} {check : Word → Bool} {x w : Word}
  {P : Prop} {S : ℝ} {T : ℕ}

-- uses: batchCheck_correct constructorSound Runs.length_le
theorem raceAccurate (h : ∀ i v u, Runs B (searchInput x i) v u →
    v = [] ∨ ∃ U, TrialClaim M check P v U) :
    StageAccurate (trialStage B M check false) x P := by
  intro s
  have he : pollConstructor B false x s = [] ∨
      (pollConstructor B false x s).length ≤ s+1 ∧
        ∃ U, TrialClaim M check P (pollConstructor B false x s) U := by
    simp only [pollConstructor,Bool.false_eq_true,ite_false]
    rcases constructorSound B (searchInput x (Nat.unpair s).2) (s+1) with hh|⟨v,hv,hu⟩
    · exact .inl (by rw [hh]; rfl)
    rw [hv,List.tail_cons]
    exact (h _ _ _ hu).imp_right (fun hv => ⟨by exact_mod_cast hu.length_le,hv⟩)
  rcases he with he|⟨hl,U,hv⟩
  · simp [trialStage,he,batchCheck,eventProb,bitAverage_const]
    unfold stageError
    intros; positivity
  · exact batchCheck_correct false (by simp) hl hv

-- uses: batchCheck_timeout constructorComplete Runs.pos
theorem raceTimeout {t : ℕ} (hB : Runs B (searchInput x t) w S)
    (h : TrialClaim M check P w S) : StageTimeout (trialStage B M check false) x t S := by
  intro b _ hb
  let s := Nat.pair b t
  have hl : S ≤ ((s+1 : ℕ):ℝ) := hb.trans (by
    exact_mod_cast (Nat.left_le_pair b t).trans (Nat.le_succ _))
  have he : pollConstructor B false x s = w := by
    simp only [pollConstructor,Bool.false_eq_true,ite_false,s,Nat.unpair_pair,
      constructorComplete hB hl,List.tail_cons]
  change ((s:ℝ)+2) * eventProb (stageWidth s)
    (fun v => batchCheck M check false s (pollConstructor B false x s) v = none) ≤ 6*S
  rw [he]
  exact batchCheck_timeout s hB.pos.le h

-- uses: batchCheck_correct constructorSound Runs.length_le Runs.unique
theorem fixedAccurate (hB : Runs B x (pack [w,List.replicate T true]) S)
    (h : TrialClaim M check P w T) : StageAccurate (trialStage B M check true) x P := by
  intro s
  rcases constructorSound B x (s+1) with hh|⟨v,hv,hu⟩
  · have he : pollConstructor B true x s = [] := by
      simp only [pollConstructor,ite_true,hh]
      rfl
    simp [trialStage,he,batchCheck,eventProb,bitAverage_const]
    unfold stageError
    intros; positivity
  · obtain rfl := hu.unique hB
    have hl : (pack [w,List.replicate T true]).length ≤ s+1 := by exact_mod_cast hu.length_le
    simp [pack,frame] at hl
    have he : pollConstructor B true x s = w := by
      simp only [pollConstructor,ite_true,hv,List.tail_cons]
      rw [fieldAt_pack _ _ (by simp)]; rfl
    simp only [trialStage,he]
    exact batchCheck_correct true (fun _ => by exact_mod_cast (show T ≤ s+1 by omega))
      (by omega) h

-- uses: constructorComplete
theorem fixedStops (hB : Runs B x (pack [w,List.replicate T true]) S)
    (h : TrialClaim M check P w T) (s : ℕ) (hs : S ≤ s) (b : Word) :
    trialStage B M check true x s b ≠ none := by
  have hw : w.length ≠ 0 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨i,j,a,rfl,_⟩ <;> simp [pack,frame]
  have h1 : S ≤ ((s+1:ℕ) : ℝ) := by push_cast; linarith
  have he : pollConstructor B true x s = w := by
    simp only [pollConstructor,ite_true,constructorComplete hB h1,List.tail_cons]
    rw [fieldAt_pack _ _ (by simp)]
    rfl
  rw [trialStage,he,batchCheck,ite_eq_right hw]
  split
  · simpa using hw
  · simp

end
end SantaClaus
