import Algorithms.SC.Oracle.Dialogue
import Algorithms.SC.Compose
import Algorithms.SC.Frame
import Algorithms.SC.Prefix
import Algorithms.SC.Retain

/-! Composition of charged dialogues and discharge of the oracle against an explicit table. -/

namespace SantaClaus

open Complexity

def branchInput (takeTrue : Bool) (input : Word) : Word := pack [[takeTrue], input]

def oracleLoopInput (fuel : ℕ) (state : Word) : Word := pack [natBits fuel, state]

def oracleLoopDone (output : Word) : Word := pack [[false], output]

def oracleLoopNext (state : Word) : Word := pack [[true], state]

/-- Every reached state is processed by the same body. A stopping body returns an output;
a continuing body consumes one unit of fuel and supplies the exact next state. -/
inductive OracleLoopTrace (body : OracleProgram) (oracle : WordOracle) :
    ℕ → Word → Word → ℕ → ℝ → Prop where
  | done {fuel state output q t} : OracleRuns body oracle state (oracleLoopDone output) q t →
      OracleLoopTrace body oracle (fuel + 1) state output q t
  | next {fuel state state' output q q' t t'} :
      OracleRuns body oracle state (oracleLoopNext state') q t →
      OracleLoopTrace body oracle fuel state' output q' t' →
      OracleLoopTrace body oracle (fuel + 1) state output (q + q') (t + t')

namespace OracleProgram

private def chooseMachine (M N : Machine) (b : Bool) : Machine := if b then M else N

private abbrev SelectStacks (M N : Machine) :=
  Option (Σ b : Bool, Fin ((chooseMachine M N b).extra))

private abbrev SelectPhase (M N : Machine) :=
  Option (Σ b : Bool, Fin ((chooseMachine M N b).states))

private def selectSlot (M N : Machine) (b : Bool) :
    Fin ((chooseMachine M N b).extra + 1) → SelectStacks M N :=
  Fin.cases none (fun i => some ⟨b, i⟩)

private def selectStore {M N : Machine} (b : Bool)
    (s : Fin ((chooseMachine M N b).extra + 1) → Word) : SelectStacks M N → Word
  | none => s 0
  | some ⟨a, i⟩ => if h : a = b then s (h ▸ i).succ else []

private def selectAction {M N : Machine} (b : Bool)
    (u : Fin ((chooseMachine M N b).extra + 1) → StackAction) :
    SelectStacks M N → StackAction
  | none => u 0
  | some ⟨a, i⟩ => if h : a = b then u (h ▸ i).succ else .keep

private theorem selectStore_slot {M N : Machine} (b : Bool)
    (s : Fin ((chooseMachine M N b).extra + 1) → Word)
    (i : Fin ((chooseMachine M N b).extra + 1)) :
    selectStore b s (selectSlot M N b i) = s i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [selectStore, selectSlot]

private def selectNativeProgram (M N : Machine) :
    FiniteProgram (SelectPhase M N) (SelectStacks M N) where
  start := none
  input := none
  step
    | none, top =>
      let b := (top none).getD false
      (some (some ⟨b, (chooseMachine M N b).start⟩),
        fun i => if i = none then .pop else .keep, none)
    | some ⟨b, q⟩, top =>
      let a := (chooseMachine M N b).step q (fun i => top (selectSlot M N b i)) ()
      (a.1.map (fun q' => some ⟨b, q'⟩), selectAction b a.2.1, a.2.2)

private theorem selectNative_advance {M N : Machine} {b : Bool}
    (q : Fin (chooseMachine M N b).states)
    (s : Fin ((chooseMachine M N b).extra + 1) → Word) (r : Word) :
    (selectNativeProgram M N).transition (some ⟨b, q⟩) (selectStore b s) r =
      let c := advance (M := chooseMachine M N b) ⟨some q, s, r⟩ ()
      (c.state.map (fun q => some ⟨b, q⟩), selectStore b c.workStacks, c.revOut) := by
  simp only [FiniteProgram.transition, selectNativeProgram, advance, selectStore_slot]
  congr 1
  apply congrArg (fun x => (x, _))
  funext k
  rcases k with _ | ⟨a, i⟩
  · rfl
  · by_cases h : a = b
    · subst a
      simp [selectStore, selectAction]
    · simp [selectStore, selectAction, h, StackAction.apply]

private theorem fold_halted {M : Machine} (s : Fin (M.extra + 1) → Word) (r : Word)
    (xs : List Unit) : xs.foldl advance (⟨none, s, r⟩ : Config M) = ⟨none, s, r⟩ := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simpa [advance] using ih

private theorem selectNative_done {M N : Machine} {b : Bool} {output : Word}
    (c : Config (chooseMachine M N b)) (n : ℕ)
    (h : let d := (List.replicate n ()).foldl advance c
         d.state = none ∧ d.revOut.reverse = output) :
    (selectNativeProgram M N).Done (c.state.map (fun q => some ⟨b, q⟩))
      (selectStore b c.workStacks) c.revOut output n := by
  induction n generalizing c with
  | zero =>
    rcases c with ⟨_|q, s, r⟩
    · exact .halt h.2
    · exact False.elim (Option.some_ne_none q h.1)
  | succ n ih =>
    rcases c with ⟨_|q, s, r⟩
    · dsimp only at h
      rw [fold_halted] at h
      exact .halt h.2
    · rw [List.replicate_succ, List.foldl_cons] at h
      apply FiniteProgram.Done.step
      rw [selectNative_advance]
      exact ih _ h

private noncomputable def nativeSelect (M N : Machine) : Machine :=
  (selectNativeProgram M N).compile

private theorem nativeSelect_runs (M N : Machine) (b : Bool) {input output : Word} {t : ℝ}
    (h : Runs (chooseMachine M N b) input output t) :
    Runs (nativeSelect M N) (b :: input) output (t + 1) := by
  obtain ⟨steps, hs, hrun⟩ := h
  let c : Config (chooseMachine M N b) :=
    ⟨some (chooseMachine M N b).start, fun j => if j.val = 0 then input else [], []⟩
  have hdone := selectNative_done c steps hrun
  have hstack : (fun i : SelectStacks M N => (if i = none then b :: input else []).tail) =
      selectStore b c.workStacks := by
    funext k
    rcases k with _ | ⟨a, j⟩
    · rfl
    · by_cases h : a = b
      · subst a
        simp [selectStore, c]
      · simp [selectStore, h]
  have hn : Runs (nativeSelect M N) (b :: input) output (steps + 1 : ℕ) := by
    apply (selectNativeProgram M N).runs
    apply FiniteProgram.Done.step
    change (selectNativeProgram M N).Done (some (some ⟨b, (chooseMachine M N b).start⟩))
      (fun i => StackAction.apply (if i = none then .pop else .keep)
        (if i = none then b :: input else [])) [] output steps
    have h' : (fun i : SelectStacks M N => StackAction.apply (if i = none then .pop else .keep)
        (if i = none then b :: input else [])) =
        (fun i : SelectStacks M N => (if i = none then b :: input else []).tail) := by
      funext i
      cases i <;> rfl
    rw [h', hstack]
    exact hdone
  exact hn.mono (by push_cast; linarith)

private theorem encodeDone_fp {f : Word → Word} (hf : f ∈ FP) :
    (fun input => (OracleStep.done (f input)).encode) ∈ FP := by
  simpa [OracleStep.encode, pack] using
    (Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false])) (frame_fp hf))

private theorem output_le_doneLength (output : Word) :
    output.length ≤ (OracleStep.done output).encode.length := by
  simp [OracleStep.encode, pack, frame]
  omega

private theorem encodeAsk_fp {packet state : Word → Word} (hPacket : packet ∈ FP)
    (hState : state ∈ FP) : (fun input => (OracleStep.ask (packet input) (state input)).encode) ∈ FP := by
  simpa [OracleStep.encode, pack] using
    (Cobham.appendFn_mem_FP (constFn_mem_FP (frame [true]))
      (Cobham.appendFn_mem_FP (frame_fp hPacket) (frame_fp hState)))

private theorem ask_length (packet state : Word) :
    (OracleStep.ask packet state).encode.length = 2 * packet.length + 2 * state.length + 5 := by
  simp [OracleStep.encode, pack, frame]
  omega

private theorem resume_length (state reply : Word) :
    (OracleProgram.resumeInput state reply).length = 2 * state.length + 2 * reply.length + 2 := by
  simp [OracleProgram.resumeInput, pack, frame]
  omega

private theorem pack_pair_fp {left right : Word → Word} (hLeft : left ∈ FP) (hRight : right ∈ FP) :
    (fun input => pack [left input, right input]) ∈ FP := by
  simpa [pack] using (Cobham.appendFn_mem_FP (frame_fp hLeft) (frame_fp hRight))

private theorem read_frame_prefix (x y : Word) :
    frameBody (frame x ++ y) = x ∧ frameRest (frame x ++ y) = y := by
  have hsize : frameSize (frame x ++ y) = x.length := by
    unfold frameSize frame
    rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
    simp
  constructor
  · unfold frameBody
    rw [hsize]
    change (((List.replicate x.length true ++ (false :: x)) ++ y).drop
      (x.length + 1)).take x.length = x
    rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
    simp
  · unfold frameRest
    rw [hsize]
    change (((List.replicate x.length true ++ (false :: x)) ++ y).drop
      (x.length + 1)).drop x.length = y
    rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
    simp

private def retainedResult (keep : Bool) (carry output : Word) : Word :=
  if keep then pack [carry, output] else output

private def retainedStep (keep : Bool) (carry : Word) : OracleStep → OracleStep
  | .done output => .done (retainedResult keep carry output)
  | .ask packet state => .ask packet (pack [carry, state])

private def retainOutput (keepOutput : Bool) (carry : Word → Word) (stream : Word) : Word :=
  let raw := frameRest stream
  let keep := carry (frameBody stream)
  if (fieldAt raw 0)[0]?.getD false then
    (OracleStep.ask (fieldAt raw 1) (pack [keep, fieldAt raw 2])).encode
  else
    (OracleStep.done (retainedResult keepOutput keep (fieldAt raw 1))).encode

private theorem retainOutput_fp (keepOutput : Bool) {carry : Word → Word} (hCarry : carry ∈ FP) :
    retainOutput keepOutput carry ∈ FP := by
  have hKeep := mem_FP_comp frameBody_fp hCarry
  have hField (i : ℕ) := fieldAt_fp frameRest_fp (UnaryFn.const i)
  have hResult : (fun w => retainedResult keepOutput (carry (frameBody w))
      (fieldAt (frameRest w) 1)) ∈ FP := by
    cases keepOutput
    · exact hField 1
    · exact pack_pair_fp hKeep (hField 1)
  exact (FPPred.getBit (hField 0) (UnaryFn.const 0)).ite_mem_FP
    (encodeAsk_fp (hField 1) (pack_pair_fp hKeep (hField 2)))
    (encodeDone_fp hResult)

private theorem retainOutput_exact (keepOutput : Bool) (carry : Word → Word) (input : Word)
    (step : OracleStep) : retainOutput keepOutput carry (frame input ++ step.encode) =
      (retainedStep keepOutput (carry input) step).encode := by
  cases step with
  | done output =>
    change retainOutput keepOutput carry (pack [input, [false], output]) = _
    simp [retainOutput, frameRest_pack, frameBody_pack, fieldAt_pack, retainedStep]
  | ask packet state =>
    change retainOutput keepOutput carry (pack [input, [true], packet, state]) = _
    simp [retainOutput, frameRest_pack, frameBody_pack, fieldAt_pack, retainedStep]

private theorem word_budget (A d k : ℕ) (w : Word) {L : ℝ} (hL : 1 ≤ L)
    (hlen : (w.length : ℝ) ≤ k * L) :
    (A : ℝ) * (w.length + 1 : ℝ) ^ d ≤ ((A * (k + 1) ^ d : ℕ) : ℝ) * L ^ d := by
  have hbound : (w.length + 1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * L := by
    push_cast
    linarith
  calc
    _ ≤ (A : ℝ) * (((k + 1 : ℕ) : ℝ) * L) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound d) (by positivity)
    _ = _ := by push_cast; rw [mul_pow, mul_assoc]

private theorem retainStepProgram (M : Machine) (keepOutput : Bool) {before carry : Word → Word}
    (hBefore : before ∈ FP) (hCarry : carry ∈ FP) :
    ∃ N : Machine, ∃ C d : ℕ, ∀ (input : Word) (action : OracleStep) (t L : ℝ),
      1 ≤ L → (input.length : ℝ) ≤ 8 * L → ((before input).length : ℝ) ≤ L → t ≤ L →
      Runs M (before input) action.encode t →
      Runs N input (retainedStep keepOutput (carry input) action).encode (C * L ^ d) := by
  obtain ⟨Prep, A, a, hPrep⟩ := runs_of_fp hBefore
  obtain ⟨Read, B, b, hRead⟩ := runs_of_fp (retainOutput_fp keepOutput hCarry)
  let ca := A * 9 ^ a
  let cb := B * 19 ^ b
  let D := a + b + 1
  refine ⟨compose (SantaClaus.retain (compose Prep M)) Read, ca + cb + 49, D, ?_⟩
  intro input action t L hL hi hj ht hRun
  let stream := frame input ++ action.encode
  have hstream : (stream.length : ℝ) ≤ 18 * L := by
    simp only [stream, frame, List.length_append, List.length_replicate, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    linarith [hRun.length_le]
  have hpre := word_budget A a 8 input hL hi
  have hpost := word_budget B b 18 stream hL hstream
  have hpD : ((ca : ℕ) : ℝ) * L ^ a ≤ (ca : ℝ) * L ^ D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show a ≤ D by dsimp [D]; omega)) (by positivity)
  have hqD : ((cb : ℕ) : ℝ) * L ^ b ≤ (cb : ℝ) * L ^ D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show b ≤ D by dsimp [D]; omega)) (by positivity)
  have hLin : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega)
  have hNative := ((hPrep input).comp hRun).retain.comp (hRead stream)
  rw [retainOutput_exact] at hNative
  apply hNative.mono
  push_cast
  linarith

private def prependBranch (pick : Word → Word) (w : Word) : Word :=
  (pick w)[0]?.getD false :: w

private theorem prependBranch_fp {pick : Word → Word} (hPick : pick ∈ FP) :
    prependBranch pick ∈ FP := by
  refine mem_FP_of_eq ((FPPred.getBit hPick (UnaryFn.const 0)).ite_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) id_mem_FP)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) id_mem_FP)) ?_
  intro w
  unfold prependBranch
  generalize (pick w)[0]?.getD false = b
  cases b <;> rfl

private theorem retainChoice (Yes No : Machine) {before pick : Word → Word}
    (hBefore : before ∈ FP) (hPick : pick ∈ FP) :
    ∃ R : Machine, ∃ C d : ℕ, ∀ (b : Bool) (input : Word) (action : OracleStep) (t L : ℝ),
      1 ≤ L → (input.length : ℝ) ≤ 8 * L → ((before input).length : ℝ) ≤ L →
      pick input = [b] → t ≤ L → Runs (chooseMachine Yes No b) (before input) action.encode t →
      Runs R input (retainedStep false [b] action).encode (C * L ^ d) := by
  obtain ⟨I, A, a, hI⟩ := retainStepProgram Yes false hBefore hPick
  obtain ⟨F, B, d, hF⟩ := retainStepProgram No false hBefore hPick
  obtain ⟨Prep, T, j, hPrep⟩ := runs_of_fp (prependBranch_fp hPick)
  let D := a + d + j + 1
  let U := T * 9 ^ j
  refine ⟨compose Prep (nativeSelect I F), A + B + U + 11, D, ?_⟩
  intro b input action t L hL hi hj hb ht hRun
  let W : ℝ := ((A + B : ℕ) : ℝ) * L ^ D
  have hA : (A : ℝ) * L ^ a ≤ W := by
    apply mul_le_mul
    · push_cast
      linarith [Nat.cast_nonneg (α := ℝ) B]
    · exact pow_le_pow_right₀ hL (show a ≤ D by dsimp [D]; omega)
    · positivity
    · positivity
  have hB : (B : ℝ) * L ^ d ≤ W := by
    apply mul_le_mul
    · push_cast
      linarith [Nat.cast_nonneg (α := ℝ) A]
    · exact pow_le_pow_right₀ hL (show d ≤ D by dsimp [D]; omega)
    · positivity
    · positivity
  have hCase : Runs (chooseMachine I F b) input (retainedStep false [b] action).encode W := by
    cases b
    · have h := hF input action t L hL hi hj ht hRun
      rw [hb] at h
      exact h.mono hB
    · have h := hI input action t L hL hi hj ht hRun
      rw [hb] at h
      exact h.mono hA
  have hPrepExact : prependBranch pick input = b :: input := by
    cases b <;> simp [prependBranch, hb]
  have hprep := hPrep input
  rw [hPrepExact] at hprep
  have hcost := (hprep.comp (nativeSelect_runs I F b hCase))
  have hsmall := word_budget T j 8 input hL hi
  change (T : ℝ) * (input.length + 1 : ℝ) ^ j ≤ (U : ℝ) * L ^ j at hsmall
  have hUD : (U : ℝ) * L ^ j ≤ (U : ℝ) * L ^ D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show j ≤ D by dsimp [D]; omega)) (by positivity)
  have hLD : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega)
  apply hcost.mono
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one, W] at *
  norm_num
  linarith [hsmall.trans hUD]

private def retainCall (carry : Word) (call : OracleCall) : OracleCall :=
  ⟨call.packet, pack [carry, call.state], call.reply⟩

private theorem selectPrefix (Yes No : Machine) {pick : Word → Word} (hPick : pick ∈ FP) :
    ∃ R : Machine, ∃ C d : ℕ, ∀ (b : Bool) (input output : Word) (s L : ℝ),
      1 ≤ L → (input.length : ℝ) ≤ 8 * L → pick input = [b] →
      Runs (chooseMachine Yes No b) input output s → Runs R input output (s + C * L ^ d) := by
  obtain ⟨Prep, A, a, hPrep⟩ := runs_of_fp (prependBranch_fp hPick)
  let K := A * 9 ^ a
  refine ⟨compose Prep (nativeSelect Yes No), K + 11, a + 1, ?_⟩
  intro b input output s L hL hi hb hr
  have hPre := hPrep input
  have hPreExact : prependBranch pick input = b :: input := by
    cases b <;> simp [prependBranch, hb]
  rw [hPreExact] at hPre
  have hc : (A : ℝ) * (input.length + 1 : ℝ) ^ a ≤ (K : ℝ) * L ^ a := word_budget A a 8 input hL hi
  have hnext := hc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL (Nat.le_succ a)) (show (0 : ℝ) ≤ K by positivity))
  change (A : ℝ) * (input.length + 1 : ℝ) ^ a ≤ (K : ℝ) * L ^ (a + 1) at hnext
  have hL' : L ≤ L ^ (a + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ a + 1 by omega)
  apply (hPre.comp (nativeSelect_runs Yes No b hr)).mono
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  norm_num
  linarith

private theorem call_length_bound (a : OracleCall) {W : ℝ} (hW : 1 ≤ W)
    (htag : ((OracleStep.ask a.packet a.state).encode.length : ℝ) ≤ W)
    (hreply : (a.reply.length : ℝ) ≤ W) : (a.transferCost : ℝ) ≤ 9 * W := by
  have hp : a.packet.length ≤ (OracleStep.ask a.packet a.state).encode.length := by
    rw [ask_length]
    omega
  have hs : a.state.length ≤ (OracleStep.ask a.packet a.state).encode.length := by
    rw [ask_length]
    omega
  have hpacket := (show (a.packet.length : ℝ) ≤ _ by exact_mod_cast hp).trans htag
  have hstate := (show (a.state.length : ℝ) ≤ _ by exact_mod_cast hs).trans htag
  unfold OracleCall.transferCost
  rw [resume_length]
  push_cast
  linarith

private theorem trace_queries_le_steps {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {input output : Word} {calls : List OracleCall} {time : ℕ}
    (h : OracleTrace P oracle M input output calls time) : calls.length ≤ time := by
  induction h with
  | done => simp
  | @ask _ _ _ steps more a calls _ _ _ ih =>
    change calls.length + 1 ≤ steps + a.transferCost + more
    have ha : 1 ≤ a.transferCost := by
      unfold OracleCall.transferCost
      rw [ask_length]
      omega
    omega

private theorem retainTrace {P R : OracleProgram} {oracle : WordOracle}
    (keepOutput : Bool) (carry : Word) {L W : ℝ}
    (hLW : L ≤ W) (hW : 1 ≤ W)
    (resumeStep : ∀ (state reply : Word) (action : OracleStep) (s : ℕ),
      ((OracleProgram.resumeInput state reply).length : ℝ) ≤ L → (s : ℝ) ≤ L →
      ExactRuns P.resume (OracleProgram.resumeInput state reply) action.encode s →
      Runs R.resume (OracleProgram.resumeInput (pack [carry, state]) reply)
        (retainedStep keepOutput carry action).encode W)
    {M M' : Machine} {input input' output : Word} {calls : List OracleCall} {steps : ℕ}
    (htrace : OracleTrace P oracle M input output calls steps) (ht : (steps : ℝ) ≤ L)
    (currentStep : ∀ (action : OracleStep) (s : ℕ), (s : ℝ) ≤ L →
      ExactRuns M input action.encode s →
        Runs M' input' (retainedStep keepOutput carry action).encode W) :
    ∃ work, OracleTrace R oracle M' input' (retainedResult keepOutput carry output)
      (calls.map (retainCall carry)) work ∧
      (work : ℝ) ≤ ((calls.length : ℝ) + 1) * (10 * W) := by
  induction htrace generalizing M' input' with
  | @done M input output steps hRun =>
    push_cast at ht
    have hs : (steps : ℝ) ≤ L := by
      linarith [Nat.cast_nonneg (α := ℝ) (OracleStep.done output).encode.length,
        Nat.cast_nonneg (α := ℝ) output.length]
    have hr := currentStep (.done output) steps hs hRun
    obtain ⟨s, htime, he⟩ := hr.exact
    refine ⟨_, .done he, ?_⟩
    have hword := hr.length_le
    have hout : ((retainedResult keepOutput carry output).length : ℝ) ≤
        ((OracleStep.done (retainedResult keepOutput carry output)).encode.length : ℝ) := by
      exact_mod_cast output_le_doneLength _
    simp only [List.length_nil, Nat.cast_zero, zero_add, one_mul, Nat.cast_add]
    change (s : ℝ) + (OracleStep.done (retainedResult keepOutput carry output)).encode.length +
      (retainedResult keepOutput carry output).length ≤ 10 * W
    change ((OracleStep.done (retainedResult keepOutput carry output)).encode.length : ℝ) ≤ W at hword
    linarith
  | @ask M input output steps more call calls hRun hreply hTail ih =>
    let held := retainCall carry call
    have hsteps : (steps : ℝ) ≤ L := by
      exact le_trans (by exact_mod_cast (show steps ≤ steps + call.transferCost + more by omega)) ht
    have hmore : (more : ℝ) ≤ L := by
      exact le_trans (by exact_mod_cast (show more ≤ steps + call.transferCost + more by omega)) ht
    have hframe : ((OracleProgram.resumeInput call.state call.reply).length : ℝ) ≤ L := by
      refine le_trans ?_ ht
      exact_mod_cast (show (OracleProgram.resumeInput call.state call.reply).length ≤
        steps + call.transferCost + more by unfold OracleCall.transferCost; omega)
    have hrep : (call.reply.length : ℝ) ≤ W := by
      refine le_trans ?_ (ht.trans hLW)
      exact_mod_cast (show call.reply.length ≤ steps + call.transferCost + more by
        unfold OracleCall.transferCost
        omega)
    obtain ⟨work, hw, hwtime⟩ := ih hmore
      (fun action s hs hstage => resumeStep call.state call.reply action s hframe hs hstage)
    have hr := currentStep (.ask call.packet call.state) steps hsteps hRun
    have htag : ((OracleStep.ask held.packet held.state).encode.length : ℝ) ≤ W := hr.length_le
    obtain ⟨s, hs, hx⟩ := hr.exact
    refine ⟨_, .ask hx hreply hw, ?_⟩
    have hcharge := call_length_bound held hW htag hrep
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    change (s : ℝ) + held.transferCost + work ≤ ((calls.length : ℝ) + 1 + 1) * (10 * W)
    linarith

private def WrappedResume (P R : OracleProgram) (carry : Word) (L W : ℝ) : Prop :=
  ∀ (state reply : Word) (action : OracleStep) (s : ℕ),
    ((OracleProgram.resumeInput state reply).length : ℝ) ≤ L → (s : ℝ) ≤ L →
    ExactRuns P.resume (OracleProgram.resumeInput state reply) action.encode s →
    Runs R.resume (OracleProgram.resumeInput (pack [carry, state]) reply)
      (retainedStep false carry action).encode W

private theorem sequenceTrace {P Q R : OracleProgram} {oracle : WordOracle} {L W : ℝ}
    (hLW : L ≤ W) (hW : 1 ≤ W)
    (resumeQ : WrappedResume Q R [true] L W)
    (resumePAsk : ∀ (state reply packet' state' : Word) (s : ℕ),
      ((OracleProgram.resumeInput state reply).length : ℝ) ≤ L → (s : ℝ) ≤ L →
      ExactRuns P.resume (OracleProgram.resumeInput state reply)
        (OracleStep.ask packet' state').encode s →
      Runs R.resume (OracleProgram.resumeInput (pack [[false], state]) reply)
        (retainedStep false [false] (.ask packet' state')).encode W)
    (resumePDone : ∀ (state reply middle : Word) (action : OracleStep) (s r : ℕ),
      ((OracleProgram.resumeInput state reply).length : ℝ) ≤ L → (s : ℝ) ≤ L → (r : ℝ) ≤ L →
      ExactRuns P.resume (OracleProgram.resumeInput state reply) (OracleStep.done middle).encode s →
      ExactRuns Q.initial middle action.encode r →
      Runs R.resume (OracleProgram.resumeInput (pack [[false], state]) reply)
        (retainedStep false [true] action).encode W)
    {M M' : Machine} {input input' middle output : Word} {calls calls' : List OracleCall}
    {t u : ℕ} (first : OracleTrace P oracle M input middle calls t)
    (second : OracleTrace Q oracle Q.initial middle output calls' u) (ht : (t : ℝ) ≤ L)
    (hu : (u : ℝ) ≤ L)
    (currentAsk : ∀ (packet state : Word) (s : ℕ), (s : ℝ) ≤ L →
      ExactRuns M input (OracleStep.ask packet state).encode s →
      Runs M' input' (retainedStep false [false] (.ask packet state)).encode W)
    (currentDone : ∀ (action : OracleStep) (s r : ℕ), (s : ℝ) ≤ L → (r : ℝ) ≤ L →
      ExactRuns M input (OracleStep.done middle).encode s → ExactRuns Q.initial middle action.encode r →
      Runs M' input' (retainedStep false [true] action).encode W) :
    ∃ work, OracleTrace R oracle M' input' output
      (calls.map (retainCall [false]) ++ calls'.map (retainCall [true])) work ∧
      (work : ℝ) ≤ ((calls.length : ℝ) + calls'.length + 1) * (10 * W) := by
  induction first generalizing M' input' with
  | @done M input middle s hP =>
    push_cast at ht
    have hs : (s : ℝ) ≤ L := by
      linarith [Nat.cast_nonneg (α := ℝ) (OracleStep.done middle).encode.length,
        Nat.cast_nonneg (α := ℝ) middle.length]
    simpa [retainedResult] using (retainTrace false [true] hLW hW resumeQ second hu
      (fun action r hr hQ => currentDone action s r hs hr hP hQ))
  | @ask M input middle s t call calls hP hreply hTail ih =>
    let held := retainCall [false] call
    have hs : (s : ℝ) ≤ L := (by exact_mod_cast (show s ≤ s + call.transferCost + t by omega) :
      (s : ℝ) ≤ _).trans ht
    have ht' : (t : ℝ) ≤ L := (by exact_mod_cast (show t ≤ s + call.transferCost + t by omega) :
      (t : ℝ) ≤ _).trans ht
    have hframe : ((OracleProgram.resumeInput call.state call.reply).length : ℝ) ≤ L := by
      refine le_trans ?_ ht
      exact_mod_cast (show (OracleProgram.resumeInput call.state call.reply).length ≤
        s + call.transferCost + t by unfold OracleCall.transferCost; omega)
    have hrep : (call.reply.length : ℝ) ≤ W := by
      refine le_trans ?_ (ht.trans hLW)
      exact_mod_cast (show call.reply.length ≤ s + call.transferCost + t by
        unfold OracleCall.transferCost
        omega)
    obtain ⟨nextWork, hnext, hnextTime⟩ := ih second ht'
      (fun pkt st i hi h => resumePAsk call.state call.reply pkt st i hframe hi h)
      (fun stage i j hi hj h hq => resumePDone call.state call.reply middle stage i j hframe hi hj h hq)
    have hw := currentAsk call.packet call.state s hs hP
    have hword : ((OracleStep.ask held.packet held.state).encode.length : ℝ) ≤ W := hw.length_le
    obtain ⟨curr, hcurr, hexact⟩ := hw.exact
    refine ⟨_, .ask hexact hreply hnext, ?_⟩
    have hcharge := call_length_bound held hW hword hrep
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

-- uses: runs_of_fp
theorem implementPure {f : Word → Word} (hf : f ∈ Complexity.FP) :
    ∃ P : OracleProgram, ∃ C d : ℕ, ∀ oracle input,
      OracleRuns P oracle input (f input) 0 ((C : ℝ) * (input.length + 1 : ℝ) ^ d) := by
  obtain ⟨M, C, d, hM⟩ := runs_of_fp (encodeDone_fp hf)
  refine ⟨⟨M, M⟩, 3 * C, d, fun oracle input => ?_⟩
  obtain ⟨steps, htime, hexact⟩ := (hM input).exact
  refine ⟨[], _, .done hexact, rfl, ?_⟩
  have hword := (hM input).length_le
  have hout : ((f input).length : ℝ) ≤ (OracleStep.done (f input)).encode.length :=
    by exact_mod_cast output_le_doneLength _
  push_cast
  linarith

-- uses: runs_of_fp
theorem implementQuery {packet state finish : Word → Word} (hPacket : packet ∈ Complexity.FP)
    (hState : state ∈ Complexity.FP) (hFinish : finish ∈ Complexity.FP) :
    ∃ P : OracleProgram, ∃ C d : ℕ, ∀ (oracle : WordOracle) input reply,
      oracle (packet input) = some reply →
      OracleRuns P oracle input (finish (OracleProgram.resumeInput (state input) reply)) 1
        ((C : ℝ) * (input.length + reply.length + 1 : ℝ) ^ d) := by
  obtain ⟨M, A, a, hM⟩ := runs_of_fp (encodeAsk_fp hPacket hState)
  obtain ⟨N, B, b, hN⟩ := runs_of_fp (encodeDone_fp hFinish)
  let e := a + 1
  let d := e * b + e
  let K := 2 * A + 5
  let U := B * K ^ b
  let P : OracleProgram := ⟨M, N⟩
  refine ⟨P, 5 * A + 5 + 3 * U, d, ?_⟩
  intro oracle input reply hAnswer
  let x : ℝ := input.length + reply.length + 1
  let packetWord := packet input
  let stateWord := state input
  let resumeWord := OracleProgram.resumeInput stateWord reply
  let out := finish resumeWord
  let call : OracleCall := ⟨packetWord, stateWord, reply⟩
  have hx : 1 ≤ x := by
    dsimp [x]
    linarith [Nat.cast_nonneg (α := ℝ) input.length, Nat.cast_nonneg (α := ℝ) reply.length]
  have hinput : (input.length : ℝ) + 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) reply.length]
  have hreply : (reply.length : ℝ) ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) input.length]
  have hn0 : (A : ℝ) * (input.length + 1 : ℝ) ^ a ≤ (A : ℝ) * x ^ a := by gcongr
  have hlen0 := (hM input).length_le.trans hn0
  have hpacket : (packetWord.length : ℝ) ≤ (A : ℝ) * x ^ a := by
    apply le_trans _ hlen0
    exact_mod_cast (show packetWord.length ≤ (OracleStep.ask packetWord stateWord).encode.length by
      rw [ask_length]
      omega)
  have hstate : (stateWord.length : ℝ) ≤ (A : ℝ) * x ^ a := by
    apply le_trans _ hlen0
    exact_mod_cast (show stateWord.length ≤ (OracleStep.ask packetWord stateWord).encode.length by
      rw [ask_length]
      omega)
  have hxe : x ≤ x ^ e := by
    simpa only [pow_one] using (pow_le_pow_right₀ hx (show 1 ≤ e by dsimp [e]; omega))
  have hOne : 1 ≤ x ^ e := hx.trans hxe
  have hstate' : (stateWord.length : ℝ) ≤ (A : ℝ) * x ^ e :=
    hstate.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_succ a)) (by positivity))
  have hresume : (resumeWord.length : ℝ) + 1 ≤ (K : ℝ) * x ^ e := by
    change ((OracleProgram.resumeInput stateWord reply).length : ℝ) + 1 ≤ _
    rw [resume_length]
    dsimp only [K]
    push_cast
    linarith [hstate', hreply.trans hxe, hOne]
  have hn1 : (B : ℝ) * (resumeWord.length + 1 : ℝ) ^ b ≤ (U : ℝ) * x ^ (e * b) := by
    calc
      _ ≤ (B : ℝ) * ((K : ℝ) * x ^ e) ^ b := by gcongr
      _ = _ := by
        dsimp only [U]
        push_cast
        rw [mul_pow, pow_mul, mul_assoc]
  have hcall : (call.transferCost : ℝ) ≤ 4 * ((A : ℝ) * x ^ a) + 3 * x + 2 := by
    unfold OracleCall.transferCost
    dsimp only [call]
    rw [resume_length]
    push_cast
    linarith [hlen0, hpacket, hstate, hreply]
  obtain ⟨s0, hs0, hRun0⟩ := (hM input).exact
  obtain ⟨s1, hs1, hRun1⟩ := (hN resumeWord).exact
  have htail : OracleTrace P oracle P.resume resumeWord out []
      (s1 + (OracleStep.done out).encode.length + out.length) := .done hRun1
  refine ⟨[call], _, .ask hRun0 hAnswer htail, rfl, ?_⟩
  have hInitial := hs0.trans hn0
  have hFinal := hs1.trans hn1
  have hFinalWord := (hN resumeWord).length_le.trans hn1
  have hout : (out.length : ℝ) ≤ (OracleStep.done out).encode.length :=
    by exact_mod_cast output_le_doneLength _
  have hed : e ≤ d := by dsimp [d]; omega
  have h0d : (A : ℝ) * x ^ a ≤ (A : ℝ) * x ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx ((Nat.le_succ a).trans hed)) (by positivity)
  have h1d : (U : ℝ) * x ^ (e * b) ≤ (U : ℝ) * x ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_right _ _)) (by positivity)
  have hxd : x ≤ x ^ d := hxe.trans (pow_le_pow_right₀ hx hed)
  have hD : 1 ≤ x ^ d := hx.trans hxd
  change (((s0 + call.transferCost + (s1 + (OracleStep.done out).encode.length + out.length) : ℕ)) : ℝ) ≤
    ((5 * A + 5 + 3 * U : ℕ) : ℝ) * x ^ d
  push_cast
  linarith

private def firstStepRoute (wire : Word) : Word :=
  if (fieldAt wire 0)[0]?.getD false then
    true :: retainOutput false (fun _ => [false]) (frame [] ++ wire)
  else
    false :: pack [[true], fieldAt wire 1]

private theorem firstStepRoute_fp : firstStepRoute ∈ FP := by
  have field (i : ℕ) := fieldAt_fp id_mem_FP (UnaryFn.const i)
  have hc : (fun _ : Word => [false]) ∈ FP := constFn_mem_FP [false]
  have hHold : (fun w => retainOutput false (fun _ => [false]) (frame [] ++ w)) ∈ FP :=
    mem_FP_comp (Cobham.appendFn_mem_FP (constFn_mem_FP (frame [])) id_mem_FP)
      (retainOutput_fp false hc)
  exact (FPPred.getBit (field 0) (UnaryFn.const 0)).ite_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hHold)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false])
      (pack_pair_fp (constFn_mem_FP [true]) (field 1)))

private theorem firstStepRoute_ask (packet state : Word) :
    firstStepRoute (OracleStep.ask packet state).encode =
      true :: (retainedStep false [false] (.ask packet state)).encode := by
  unfold firstStepRoute
  have htag : (fieldAt (OracleStep.ask packet state).encode 0)[0]?.getD false = true := by
    simp [OracleStep.encode, fieldAt_pack]
  rw [ite_eq_left htag, retainOutput_exact]

private theorem firstStepRoute_done (middle : Word) :
    firstStepRoute (OracleStep.done middle).encode = false :: pack [[true], middle] := by
  simp [firstStepRoute, OracleStep.encode, fieldAt_pack]

private theorem afterFirstProgram (Q : OracleProgram) :
    ∃ M : Machine, ∃ C d : ℕ,
      (∀ (packet state : Word) (L : ℝ),
        1 ≤ L → ((OracleStep.ask packet state).encode.length : ℝ) ≤ L →
        Runs M (OracleStep.ask packet state).encode (retainedStep false [false] (.ask packet state)).encode
          (C * L ^ d)) ∧
      (∀ (middle : Word) (action : OracleStep) (r L : ℝ),
        1 ≤ L → ((OracleStep.done middle).encode.length : ℝ) ≤ L → r ≤ L →
        Runs Q.initial middle action.encode r →
        Runs M (OracleStep.done middle).encode (retainedStep false [true] action).encode
          (C * L ^ d)) := by
  let before (input : Word) := fieldAt input 1
  have hBefore : before ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  obtain ⟨Go, A, a, hGo⟩ := retainStepProgram Q.initial false hBefore frameBody_fp
  obtain ⟨Stop, B, b, hStop⟩ := runs_of_fp id_mem_FP
  obtain ⟨Route, C, c, hRoute⟩ := runs_of_fp firstStepRoute_fp
  let S := B * 9 ^ b
  let T := C * 2 ^ c
  let D := a + b + c + 1
  refine ⟨compose Route (nativeSelect Stop Go), S + T + A + 12, D, ?_, ?_⟩
  · intro packet state L hL hlen
    let raw := (OracleStep.ask packet state).encode
    let tagged := (retainedStep false [false] (.ask packet state)).encode
    have htag : (tagged.length : ℝ) ≤ 8 * L := by
      change ((OracleStep.ask packet (OracleProgram.resumeInput [false] state)).encode.length : ℝ) ≤ _
      rw [ask_length, resume_length]
      change ((OracleStep.ask packet state).encode.length : ℝ) ≤ L at hlen
      rw [ask_length] at hlen
      simp only [List.length_singleton, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at *
      linarith [Nat.cast_nonneg (α := ℝ) packet.length]
    have hr := hRoute raw
    change Runs Route raw (firstStepRoute (OracleStep.ask packet state).encode)
      ((C : ℝ) * (raw.length + 1 : ℝ) ^ c) at hr
    rw [firstStepRoute_ask] at hr
    have hcost := hr.comp (nativeSelect_runs Stop Go true (hStop tagged))
    have hRouteTime := word_budget C c 1 raw hL (by simpa using hlen)
    have hStopTime := word_budget B b 8 tagged hL htag
    change (C : ℝ) * (raw.length + 1 : ℝ) ^ c ≤ (T : ℝ) * L ^ c at hRouteTime
    change (B : ℝ) * (tagged.length + 1 : ℝ) ^ b ≤ (S : ℝ) * L ^ b at hStopTime
    have hTD : (T : ℝ) * L ^ c ≤ (T : ℝ) * L ^ D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show c ≤ D by dsimp [D]; omega)) (by positivity)
    have hSD : (S : ℝ) * L ^ b ≤ (S : ℝ) * L ^ D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show b ≤ D by dsimp [D]; omega)) (by positivity)
    have hLD : L ≤ L ^ D := by
      simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega))
    apply hcost.mono
    change (C : ℝ) * (raw.length + 1 : ℝ) ^ c + ((true :: tagged).length : ℝ) + 1 +
      ((B : ℝ) * (tagged.length + 1 : ℝ) ^ b + 1) ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    norm_num
    have hAD : 0 ≤ (A : ℝ) * L ^ D := by positivity
    calc
      _ ≤ (T : ℝ) * L ^ D + (S : ℝ) * L ^ D + 12 * L ^ D := by
        linarith only [hRouteTime.trans hTD, hStopTime.trans hSD, htag, hLD, hL]
      _ ≤ _ := by linarith only [hAD]
  · intro middle action r L hL hlen hr hQ
    let raw := (OracleStep.done middle).encode
    let chosen := pack [[true], middle]
    have hmid : (middle.length : ℝ) ≤ L :=
      (by exact_mod_cast output_le_doneLength middle : (middle.length : ℝ) ≤ raw.length).trans hlen
    have hbox : (chosen.length : ℝ) ≤ 8 * L := by
      change ((OracleProgram.resumeInput [true] middle).length : ℝ) ≤ _
      rw [resume_length]
      simp only [List.length_singleton, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      linarith
    have hbefore : before chosen = middle := by simp [before, chosen, fieldAt_pack]
    have hcarry : frameBody chosen = [true] := frameBody_pack _ _
    have hgo := hGo chosen action r L hL hbox (by rw [hbefore]; exact hmid) hr
      (by rw [hbefore]; exact hQ)
    rw [hcarry] at hgo
    have hroute := hRoute raw
    change Runs Route raw (firstStepRoute (OracleStep.done middle).encode)
      ((C : ℝ) * (raw.length + 1 : ℝ) ^ c) at hroute
    rw [firstStepRoute_done] at hroute
    have hcost := hroute.comp (nativeSelect_runs Stop Go false hgo)
    have hRouteTime := word_budget C c 1 raw hL (by simpa using hlen)
    change (C : ℝ) * (raw.length + 1 : ℝ) ^ c ≤ (T : ℝ) * L ^ c at hRouteTime
    have hTD : (T : ℝ) * L ^ c ≤ (T : ℝ) * L ^ D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show c ≤ D by dsimp [D]; omega)) (by positivity)
    have hAD : (A : ℝ) * L ^ a ≤ (A : ℝ) * L ^ D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show a ≤ D by dsimp [D]; omega)) (by positivity)
    have hLD : L ≤ L ^ D := by
      simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega))
    apply hcost.mono
    change (C : ℝ) * (raw.length + 1 : ℝ) ^ c + ((false :: chosen).length : ℝ) + 1 +
      ((A : ℝ) * L ^ a + 1) ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    norm_num
    have hSD : 0 ≤ (S : ℝ) * L ^ D := by positivity
    calc
      _ ≤ (T : ℝ) * L ^ D + (A : ℝ) * L ^ D + 12 * L ^ D := by
        linarith only [hRouteTime.trans hTD, hAD, hbox, hLD, hL]
      _ ≤ _ := by linarith only [hSD]

theorem seq (P Q : OracleProgram) :
    ∃ R : OracleProgram, ∃ C d : ℕ, ∀ oracle input mid output q q' t u,
      OracleRuns P oracle input mid q t → OracleRuns Q oracle mid output q' u →
      OracleRuns R oracle input output (q + q') ((C : ℝ) * (t + u + 1) ^ d) := by
  let before (w : Word) := OracleProgram.resumeInput (fieldAt (frameBody w) 1) (fieldAt w 1)
  let phase (w : Word) := frameBody (frameBody w)
  have hBefore : before ∈ FP := pack_pair_fp (fieldAt_fp frameBody_fp (UnaryFn.const 1))
    (fieldAt_fp id_mem_FP (UnaryFn.const 1))
  have hPhase : phase ∈ FP := mem_FP_comp frameBody_fp frameBody_fp
  obtain ⟨Post, A, a, hAsk, hDone⟩ := afterFirstProgram Q
  obtain ⟨Prep, B, b, hPrep⟩ := runs_of_fp hBefore
  obtain ⟨Late, C, c, hLate⟩ := retainStepProgram Q.resume false hBefore hPhase
  let early := compose Prep (compose P.resume Post)
  obtain ⟨Resume, E, e, hResume⟩ := selectPrefix Late early hPhase
  let R : OracleProgram := ⟨compose P.initial Post, Resume⟩
  let B' := B * 9 ^ b
  let K := A + B' + C + E + 8
  let D := a + b + c + e + 1
  refine ⟨R, 10 * K, D + 1, ?_⟩
  intro oracle input middle output q q' t u hP hQ
  obtain ⟨calls, steps, hP, rfl, ht⟩ := hP
  obtain ⟨calls', steps', hQ, rfl, hu⟩ := hQ
  let L : ℝ := t + u + 1
  let W : ℝ := K * L ^ D
  have ht0 := (Nat.cast_nonneg steps : (0 : ℝ) ≤ steps).trans ht
  have hu0 := (Nat.cast_nonneg steps' : (0 : ℝ) ≤ steps').trans hu
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have htL : t ≤ L := by dsimp [L]; linarith
  have huL : u ≤ L := by dsimp [L]; linarith
  have hpow (r : ℕ) (hr : r ≤ D) (U : ℕ) :
      (U : ℝ) * L ^ r ≤ (U : ℝ) * L ^ D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hr) (by positivity)
  have hLD : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega)
  have hK : (1 : ℝ) ≤ K := by
    exact_mod_cast (show 1 ≤ K by dsimp [K]; omega)
  have hLW : L ≤ W := hLD.trans (le_mul_of_one_le_left (by positivity) hK)
  have hW : 1 ≤ W := hL.trans hLW
  have hAW := hpow a (show a ≤ D by dsimp [D]; omega) A
  have hBW := hpow b (show b ≤ D by dsimp [D]; omega) B'
  have hCW := hpow c (show c ≤ D by dsimp [D]; omega) C
  have hEW := hpow e (show e ≤ D by dsimp [D]; omega) E
  have hAnon : 0 ≤ (A : ℝ) * L ^ a := by positivity
  have hBnon : 0 ≤ (B' : ℝ) * L ^ b := by positivity
  have hCnon : 0 ≤ (C : ℝ) * L ^ c := by positivity
  have hEnon : 0 ≤ (E : ℝ) * L ^ e := by positivity
  have hsmall : (A : ℝ) * L ^ a + 3 * L + (B' : ℝ) * L ^ b + 2 * L +
      (C : ℝ) * L ^ c + (E : ℝ) * L ^ e ≤ W := by
    dsimp only [W, K]
    push_cast
    linarith [hL.trans hLD]
  have postRun {M : Machine} {i : Word} {action target : OracleStep} {s : ℕ}
      (hs : (s : ℝ) ≤ L) (h : ExactRuns M i action.encode s)
      (next : ((action.encode.length : ℕ) : ℝ) ≤ L →
        Runs Post action.encode target.encode ((A : ℝ) * L ^ a)) :
      Runs (compose M Post) i target.encode ((A : ℝ) * L ^ a + 3 * L) := by
    have hlen := h.1.length_le.trans hs
    apply (h.1.comp (next hlen)).mono
    linarith
  have postAsk {M : Machine} {i : Word} (p st : Word) (s : ℕ) (hs : (s : ℝ) ≤ L)
      (h : ExactRuns M i (OracleStep.ask p st).encode s) :
      Runs (compose M Post) i (retainedStep false [false] (.ask p st)).encode
        ((A : ℝ) * L ^ a + 3 * L) :=
    postRun hs h (hAsk p st L hL)
  have postDone {M : Machine} {i mid : Word} (action : OracleStep) (s r : ℕ)
      (hs : (s : ℝ) ≤ L) (hr : (r : ℝ) ≤ L) (h : ExactRuns M i (OracleStep.done mid).encode s)
      (hq : ExactRuns Q.initial mid action.encode r) :
      Runs (compose M Post) i (retainedStep false [true] action).encode
        ((A : ℝ) * L ^ a + 3 * L) :=
    postRun hs h (fun hlen => hDone mid action r L hL hlen hr hq.1)
  have resumed (b : Bool) (state reply : Word)
      (hlen : ((OracleProgram.resumeInput state reply).length : ℝ) ≤ L) :
      let input := OracleProgram.resumeInput (pack [[b], state]) reply
      (input.length : ℝ) ≤ 8 * L ∧ before input = OracleProgram.resumeInput state reply ∧
        phase input = [b] := by
    let input := OracleProgram.resumeInput (pack [[b], state]) reply
    refine ⟨?_, ?_, ?_⟩
    · change ((OracleProgram.resumeInput (OracleProgram.resumeInput [b] state) reply).length : ℝ) ≤ _
      rw [resume_length, resume_length]
      rw [resume_length] at hlen
      push_cast at hlen ⊢
      simp only [List.length_singleton, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) reply.length]
    · simp [before, OracleProgram.resumeInput, frameBody_pack, fieldAt_pack]
    · simp [phase, OracleProgram.resumeInput, frameBody_pack]
  have earlyRun (state reply : Word) {action : OracleStep}
      (hlen : ((OracleProgram.resumeInput state reply).length : ℝ) ≤ L)
      (h : Runs (compose P.resume Post) (OracleProgram.resumeInput state reply) action.encode
        ((A : ℝ) * L ^ a + 3 * L)) :
      Runs R.resume (OracleProgram.resumeInput (pack [[false], state]) reply) action.encode W := by
    let framed := OracleProgram.resumeInput (pack [[false], state]) reply
    obtain ⟨hbox, hin, hphase⟩ := resumed false state reply hlen
    have hpre := hPrep framed
    change before framed = OracleProgram.resumeInput state reply at hin
    rw [hin] at hpre
    have hpreTime := word_budget B b 8 framed hL hbox
    have hearly : Runs early framed action.encode
        ((A : ℝ) * L ^ a + 3 * L + (B' : ℝ) * L ^ b + 2 * L) := by
      apply (hpre.comp h).mono
      change (B : ℝ) * (framed.length + 1 : ℝ) ^ b ≤ (B' : ℝ) * L ^ b at hpreTime
      linarith
    apply (hResume false framed action.encode _ L hL hbox hphase hearly).mono
    linarith
  have lateRun : WrappedResume Q R [true] L W := by
    intro state reply action s hlen hs h
    let framed := OracleProgram.resumeInput (pack [[true], state]) reply
    obtain ⟨hbox, hin, hphase⟩ := resumed true state reply hlen
    have hw := hLate framed action s L hL hbox (by rw [hin]; exact hlen) hs
      (by rw [hin]; exact h.1)
    rw [hphase] at hw
    apply (hResume true framed _ _ L hL hbox hphase hw).mono
    linarith
  obtain ⟨work, hw, hwork⟩ := sequenceTrace hLW hW lateRun
    (fun st rp packet next s hlen hs h => earlyRun st rp hlen (postAsk packet next s hs h))
    (fun st rp mid step s r hlen hs hr h hq => earlyRun st rp hlen (postDone step s r hs hr h hq))
    hP hQ (ht.trans htL) (hu.trans huL)
    (fun packet st s hs h => (postAsk packet st s hs h).mono (by linarith))
    (fun step s r hs hr h hq => (postDone step s r hs hr h hq).mono (by linarith))
  refine ⟨_, work, hw, by simp, ?_⟩
  have hc : (calls.length : ℝ) ≤ t :=
    (by exact_mod_cast trace_queries_le_steps hP : (calls.length : ℝ) ≤ steps).trans ht
  have hc' : (calls'.length : ℝ) ≤ u :=
    (by exact_mod_cast trace_queries_le_steps hQ : (calls'.length : ℝ) ≤ steps').trans hu
  have hcount : (calls.length : ℝ) + calls'.length + 1 ≤ L := by dsimp [L]; linarith
  calc
    _ ≤ ((calls.length : ℝ) + calls'.length + 1) * (10 * W) := hwork
    _ ≤ L * (10 * W) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ((10 * K : ℕ) : ℝ) * L ^ (D + 1) := by
      dsimp only [W]
      push_cast
      rw [pow_succ]
      ring

/-- Keep a framed context across a dialogue while passing only its input to the wrapped
program. All copying and serializing of the retained context is charged. -/
-- uses: Runs.retain Runs.comp fieldAt_pack
theorem retain (P : OracleProgram) :
    ∃ R : OracleProgram, ∃ C d : ℕ, ∀ oracle carry input output q t,
      OracleRuns P oracle input output q t →
      OracleRuns R oracle (pack [carry, input]) (pack [carry, output]) q
        ((C : ℝ) * (t + carry.length + input.length + 1) ^ d) := by
  let preInitial (w : Word) := fieldAt w 1
  let preResume (w : Word) := OracleProgram.resumeInput (fieldAt (frameBody w) 1) (fieldAt w 1)
  let keepResume (w : Word) := frameBody (frameBody w)
  have hPreInitial : preInitial ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have hPreResume : preResume ∈ FP := pack_pair_fp
    (fieldAt_fp frameBody_fp (UnaryFn.const 1)) (fieldAt_fp id_mem_FP (UnaryFn.const 1))
  have hKeepResume : keepResume ∈ FP := mem_FP_comp frameBody_fp frameBody_fp
  obtain ⟨I, A, a, hI⟩ := retainStepProgram P.initial true hPreInitial frameBody_fp
  obtain ⟨F, B, b, hF⟩ := retainStepProgram P.resume true hPreResume hKeepResume
  let R : OracleProgram := ⟨I, F⟩
  let D := a + b + 1
  let K := A + B + 1
  refine ⟨R, 10 * K, D + 1, ?_⟩
  intro oracle carry input output q t horiginal
  obtain ⟨calls, steps, htrace, rfl, ht⟩ := horiginal
  let L : ℝ := t + carry.length + input.length + 1
  let W : ℝ := (K : ℝ) * L ^ D
  have ht0 : 0 ≤ t := (Nat.cast_nonneg steps).trans ht
  have hL : 1 ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) carry.length, Nat.cast_nonneg (α := ℝ) input.length]
  have hcarry : (carry.length : ℝ) ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) input.length]
  have hin : (input.length : ℝ) ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) carry.length]
  have htL : t ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) carry.length, Nat.cast_nonneg (α := ℝ) input.length]
  have hk : (1 : ℝ) ≤ K := by
    dsimp [K]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]
  have hLD : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega)
  have hLW : L ≤ W := hLD.trans (le_mul_of_one_le_left (by positivity) hk)
  have hAW : (A : ℝ) * L ^ a ≤ W := by
    apply mul_le_mul
    · dsimp [K]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) B]
    · exact pow_le_pow_right₀ hL (show a ≤ D by dsimp [D]; omega)
    · positivity
    · positivity
  have hBW : (B : ℝ) * L ^ b ≤ W := by
    apply mul_le_mul
    · dsimp [K]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) A]
    · exact pow_le_pow_right₀ hL (show b ≤ D by dsimp [D]; omega)
    · positivity
    · positivity
  have initialStep (action : OracleStep) (s : ℕ) (hs : (s : ℝ) ≤ L)
      (h : ExactRuns P.initial input action.encode s) :
      Runs R.initial (OracleProgram.resumeInput carry input) (retainedStep true carry action).encode W := by
    have hPre : preInitial (OracleProgram.resumeInput carry input) = input := by
      simp [preInitial, OracleProgram.resumeInput, fieldAt_pack]
    have hKeep : frameBody (OracleProgram.resumeInput carry input) = carry := frameBody_pack _ _
    have hbox : ((OracleProgram.resumeInput carry input).length : ℝ) ≤ 8 * L := by
      rw [resume_length]
      push_cast
      linarith
    have hw := hI (OracleProgram.resumeInput carry input) action (s : ℝ) L hL hbox
      (by rw [hPre]; exact hin) hs (by rw [hPre]; exact h.1)
    rw [hKeep] at hw
    exact hw.mono hAW
  have resumedStep (state reply : Word) (action : OracleStep) (s : ℕ)
      (hlen : ((OracleProgram.resumeInput state reply).length : ℝ) ≤ L)
      (hs : (s : ℝ) ≤ L)
      (h : ExactRuns P.resume (OracleProgram.resumeInput state reply) action.encode s) :
      Runs R.resume (OracleProgram.resumeInput (pack [carry, state]) reply)
        (retainedStep true carry action).encode W := by
    let inputWord := OracleProgram.resumeInput (pack [carry, state]) reply
    have hPre : preResume inputWord = OracleProgram.resumeInput state reply := by
      simp [preResume, inputWord, OracleProgram.resumeInput, frameBody_pack, fieldAt_pack]
    have hKeep : keepResume inputWord = carry := by
      simp [keepResume, inputWord, OracleProgram.resumeInput, frameBody_pack]
    have hbox : (inputWord.length : ℝ) ≤ 8 * L := by
      change ((OracleProgram.resumeInput (OracleProgram.resumeInput carry state) reply).length : ℝ) ≤ _
      rw [resume_length, resume_length]
      rw [resume_length] at hlen
      push_cast at hlen ⊢
      linarith [Nat.cast_nonneg (α := ℝ) reply.length]
    have hw := hF inputWord action (s : ℝ) L hL hbox (by rw [hPre]; exact hlen) hs
      (by rw [hPre]; exact h.1)
    rw [hKeep] at hw
    exact hw.mono hBW
  obtain ⟨work, hw, hwtime⟩ := retainTrace true carry hLW (hL.trans hLW) resumedStep htrace
    (ht.trans htL) initialStep
  refine ⟨calls.map (retainCall carry), work, hw, by simp, ?_⟩
  have hcount : (calls.length : ℝ) ≤ t :=
    (by exact_mod_cast trace_queries_le_steps htrace : (calls.length : ℝ) ≤ steps).trans ht
  have hcount' : (calls.length : ℝ) + 1 ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) carry.length, Nat.cast_nonneg (α := ℝ) input.length]
  calc
    _ ≤ ((calls.length : ℝ) + 1) * (10 * W) := hwtime
    _ ≤ L * (10 * W) := mul_le_mul_of_nonneg_right hcount' (by positivity)
    _ = ((10 * K : ℕ) : ℝ) * L ^ (D + 1) := by
      dsimp only [W]
      push_cast
      rw [pow_succ]
      ring

/-- The selector supplies exactly the input used by the chosen branch. It may inspect a prefix
and discard the rest of the original input. -/
theorem branch (selector : Machine) (yes no : OracleProgram) :
    ∃ R : OracleProgram, ∃ C d : ℕ, ∀ oracle input i output takeTrue q t u,
      Runs selector input (branchInput takeTrue i) t →
      OracleRuns (if takeTrue then yes else no) oracle i output q u →
      OracleRuns R oracle input output q ((C : ℝ) * (t + u + 1) ^ d) := by
  let preInitial (w : Word) := fieldAt w 1
  let preResume (w : Word) := OracleProgram.resumeInput (fieldAt (frameBody w) 1) (fieldAt w 1)
  let keepResume (w : Word) := frameBody (frameBody w)
  have hPreInitial : preInitial ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have hPreResume : preResume ∈ FP := pack_pair_fp
    (fieldAt_fp frameBody_fp (UnaryFn.const 1)) (fieldAt_fp id_mem_FP (UnaryFn.const 1))
  have hKeepResume : keepResume ∈ FP := mem_FP_comp frameBody_fp frameBody_fp
  obtain ⟨I, A, a, hI⟩ := retainChoice yes.initial no.initial hPreInitial frameBody_fp
  obtain ⟨F, B, b, hF⟩ := retainChoice yes.resume no.resume hPreResume hKeepResume
  let R : OracleProgram := ⟨compose selector I, F⟩
  let D := a + b + 1
  let K := A + B + 4
  refine ⟨R, 10 * K, D + 1, ?_⟩
  intro oracle input i output takeTrue q t u hSelect hBranch
  let P : OracleProgram := if takeTrue then yes else no
  let carry : Word := [takeTrue]
  let startWord := branchInput takeTrue i
  have hchooseI : chooseMachine yes.initial no.initial takeTrue = P.initial := by
    cases takeTrue <;> rfl
  have hchooseF : chooseMachine yes.resume no.resume takeTrue = P.resume := by
    cases takeTrue <;> rfl
  change OracleRuns P oracle i output q u at hBranch
  obtain ⟨calls, steps, htrace, rfl, hu⟩ := hBranch
  let L : ℝ := t + u + 1
  let W : ℝ := (K : ℝ) * L ^ D
  have ht0 := (hSelect.pos).le
  have hu0 : 0 ≤ u := (Nat.cast_nonneg steps).trans hu
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have htl : t ≤ L := by dsimp [L]; linarith
  have hul : u ≤ L := by dsimp [L]; linarith
  have hword : (startWord.length : ℝ) ≤ t := hSelect.length_le
  have hi : (i.length : ℝ) ≤ L := by
    change ((OracleProgram.resumeInput carry i).length : ℝ) ≤ t at hword
    rw [resume_length] at hword
    push_cast at hword
    linarith [Nat.cast_nonneg (α := ℝ) carry.length, Nat.cast_nonneg (α := ℝ) i.length]
  have hk : (1 : ℝ) ≤ K := by
    dsimp [K]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]
  have hLD : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega)
  have hLW : L ≤ W := hLD.trans (le_mul_of_one_le_left (by positivity) hk)
  have hAW : (A : ℝ) * L ^ a ≤ (A : ℝ) * L ^ D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show a ≤ D by dsimp [D]; omega))
      (by positivity)
  have hBW : (B : ℝ) * L ^ b ≤ W := by
    apply mul_le_mul
    · dsimp [K]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) A]
    · exact pow_le_pow_right₀ hL (show b ≤ D by dsimp [D]; omega)
    · positivity
    · positivity
  have initialStep (action : OracleStep) (s : ℕ) (hs : (s : ℝ) ≤ L)
      (h : ExactRuns P.initial i action.encode s) :
      Runs R.initial input (retainedStep false carry action).encode W := by
    have hPre : preInitial startWord = i := by simp [preInitial, startWord, branchInput, fieldAt_pack]
    have hKeep : frameBody startWord = [takeTrue] := frameBody_pack _ _
    have hbox : (startWord.length : ℝ) ≤ 8 * L := by linarith [hword.trans htl]
    have hNative := hI takeTrue startWord action (s : ℝ) L hL hbox
      (by rw [hPre]; exact hi) hKeep hs (by rw [hPre, hchooseI]; exact h.1)
    apply (hSelect.comp hNative).mono
    change t + (startWord.length : ℝ) + 1 + (A : ℝ) * L ^ a ≤ W
    dsimp only [W, K]
    push_cast
    have hnonneg : 0 ≤ (B : ℝ) * L ^ D := by positivity
    linarith
  have resumedStep (state reply : Word) (action : OracleStep) (s : ℕ)
      (hlen : ((OracleProgram.resumeInput state reply).length : ℝ) ≤ L)
      (hs : (s : ℝ) ≤ L)
      (h : ExactRuns P.resume (OracleProgram.resumeInput state reply) action.encode s) :
      Runs R.resume (OracleProgram.resumeInput (pack [carry, state]) reply)
        (retainedStep false carry action).encode W := by
    let inputWord := OracleProgram.resumeInput (pack [carry, state]) reply
    have hPre : preResume inputWord = OracleProgram.resumeInput state reply := by
      simp [preResume, inputWord, OracleProgram.resumeInput, frameBody_pack, fieldAt_pack]
    have hKeep : keepResume inputWord = [takeTrue] := by
      simp [keepResume, inputWord, carry, OracleProgram.resumeInput, frameBody_pack]
    have hbox : (inputWord.length : ℝ) ≤ 8 * L := by
      change ((OracleProgram.resumeInput (OracleProgram.resumeInput carry state) reply).length : ℝ) ≤ _
      rw [resume_length, resume_length]
      rw [resume_length] at hlen
      push_cast at hlen ⊢
      simp only [carry, List.length_singleton, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) reply.length]
    have hw := hF takeTrue inputWord action (s : ℝ) L hL hbox
      (by rw [hPre]; exact hlen) hKeep hs (by rw [hPre, hchooseF]; exact h.1)
    exact hw.mono hBW
  obtain ⟨work, hw, hwtime⟩ := retainTrace false carry hLW (hL.trans hLW) resumedStep htrace
    (hu.trans hul) initialStep
  refine ⟨calls.map (retainCall carry), work, hw, by simp, ?_⟩
  have hcount : (calls.length : ℝ) ≤ u :=
    (by exact_mod_cast trace_queries_le_steps htrace : (calls.length : ℝ) ≤ steps).trans hu
  have hcount' : (calls.length : ℝ) + 1 ≤ L := by dsimp [L]; linarith
  calc
    _ ≤ ((calls.length : ℝ) + 1) * (10 * W) := hwtime
    _ ≤ L * (10 * W) := mul_le_mul_of_nonneg_right hcount' (by positivity)
    _ = ((10 * K : ℕ) : ℝ) * L ^ (D + 1) := by
      dsimp only [W]
      push_cast
      rw [pow_succ]
      ring

private abbrev WorkStacks (M : Machine) := Fin (M.extra + 1)
private abbrev FeedbackStacks (M : Machine) := Option (WorkStacks M)
private abbrev FeedbackPhase (M : Machine) := Fin M.states ⊕ Fin 4

private def feedbackWork {M : Machine} : Option (Fin M.states) → FeedbackPhase M
  | some q => .inl q
  | none => .inr 0

private def feedbackStore {M : Machine} (work : WorkStacks M → Word) (buf : Word) :
    FeedbackStacks M → Word
  | none => buf
  | some i => work i

private def feedbackInput {M : Machine} (w : Word) (i : WorkStacks M) : Word :=
  if i = 0 then w else []

private def feedbackProgram (M : Machine) : FiniteProgram (FeedbackPhase M) (FeedbackStacks M) where
  start := .inl M.start
  input := some 0
  step
    | .inl q, top =>
      let a := M.step q (fun i => top (some i)) ()
      (some (feedbackWork a.1), fun
        | none => match a.2.2 with
          | some b => .push b
          | none => .keep
        | some i => a.2.1 i, none)
    | .inr phase, top =>
      if phase = 0 then
        if ∀ i : WorkStacks M, top (some i) = none then
          (some (.inr 1), fun _ => .keep, none)
        else
          (some (.inr 0), fun i => if i = none then .keep else .pop, none)
      else if phase = 1 then
        match top none with
        | none => (some (.inr 2), fun _ => .keep, none)
        | some b => (some (.inr 1), fun i =>
            if i = none then .pop else if i = some 0 then .push b else .keep, none)
      else if phase = 2 then
        (some (if (top (some 0)).getD false then .inl M.start else .inr 3),
          fun i => if i = some 0 then .pop else .keep, none)
      else
        match top (some 0) with
        | none => (none, fun _ => .keep, none)
        | some b => (some (.inr 3), fun i => if i = some 0 then .pop else .keep, some b)

private theorem done_mono {Q K : Type} {P : FiniteProgram Q K} {q s r out n m}
    (h : P.Done q s r out n) (hm : n ≤ m) : P.Done q s r out m := by
  induction h generalizing m with
  | halt h => exact .halt h
  | @step q s r out n h ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .step (ih (by omega))

private theorem feedback_work_advance {M : Machine} (q : Fin M.states)
    (s : WorkStacks M → Word) (r : Word) :
    (feedbackProgram M).transition (.inl q) (feedbackStore s r) [] =
      let c := advance (M := M) ⟨some q, s, r⟩ ()
      (some (feedbackWork c.state), feedbackStore c.workStacks c.revOut, []) := by
  simp only [FiniteProgram.transition, feedbackProgram, advance, feedbackStore]
  congr 1
  apply congrArg (fun x => (x, _))
  funext i
  cases i with
  | none => cases (M.step q (fun i => (s i).head?) ()).2.2 <;> rfl
  | some _ => rfl

private theorem feedback_fold_halted {M : Machine} (s : WorkStacks M → Word) (r : Word)
    (xs : List Unit) : xs.foldl advance (⟨none, s, r⟩ : Config M) = ⟨none, s, r⟩ := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simpa [advance] using ih

private theorem feedback_work_prefix {M : Machine} (c : Config M) (n : ℕ)
    {output : Word} {t : ℕ}
    (h : let d := (List.replicate n ()).foldl advance c
         (feedbackProgram M).Done (some (feedbackWork d.state))
           (feedbackStore d.workStacks d.revOut) [] output t) :
    (feedbackProgram M).Done (some (feedbackWork c.state))
      (feedbackStore c.workStacks c.revOut) [] output (t + n) := by
  induction n generalizing c with
  | zero => simpa using h
  | succ n ih =>
    rcases c with ⟨_|q, s, r⟩
    · dsimp only at h
      rw [feedback_fold_halted] at h
      exact done_mono h (Nat.le_add_right _ _)
    · rw [List.replicate_succ, List.foldl_cons] at h
      apply FiniteProgram.Done.step
      simp only [feedbackWork]
      rw [feedback_work_advance]
      exact ih _ h

private theorem feedback_clear_prefix {M : Machine} (work : WorkStacks M → Word)
    (buf : Word) (k : ℕ) (hwork : ∀ i, (work i).length ≤ k)
    {output : Word} {t : ℕ}
    (h : (feedbackProgram M).Done (some (.inr 1)) (feedbackStore (fun _ => []) buf) []
      output t) :
    (feedbackProgram M).Done (some (.inr 0)) (feedbackStore work buf) [] output (t + k + 1) := by
  induction k generalizing work with
  | zero =>
    have hh : work = fun _ => [] := by
      funext i
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hwork i))
    subst work
    apply FiniteProgram.Done.step
    simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, StackAction.apply,
      ite_true, List.head?_nil, forall_const]
    convert h using 1 <;> rfl
  | succ k ih =>
    by_cases he : ∀ i, (work i).head? = none
    · have hh : work = fun _ => [] := by
        funext i
        have hi := he i
        cases hwi : work i <;> simp_all
      subst work
      apply FiniteProgram.Done.step
      simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, StackAction.apply,
        ite_true, List.head?_nil, forall_const]
      convert (done_mono (m := t + (k + 1)) h (Nat.le_add_right _ _)) using 1 <;> rfl
    · have htail (i) : ((work i).tail).length ≤ k := by
        have hlen := hwork i
        rw [List.length_tail]
        omega
      apply FiniteProgram.Done.step
      have h' := ih (fun i => (work i).tail) htail
      simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, ite_true]
      simp only [ite_eq_right he]
      convert h' using 1 <;> try rfl
      funext i
      cases i <;> rfl

private theorem feedback_load_prefix {M : Machine} (buf x : Word) {output : Word} {t : ℕ}
    (h : (feedbackProgram M).Done (some (.inr 2))
      (feedbackStore (feedbackInput (buf.reverse ++ x)) []) [] output t) :
    (feedbackProgram M).Done (some (.inr 1)) (feedbackStore (feedbackInput x) buf)
      [] output (t + 1 + buf.length) := by
  induction buf generalizing x with
  | nil =>
    apply FiniteProgram.Done.step
    simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, StackAction.apply,
      ite_true, List.head?_nil]
    convert h using 1 <;> try rfl
  | cons b buf ih =>
    apply FiniteProgram.Done.step
    have hs := ih (b :: x) (by simpa using h)
    simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, List.head?_cons]
    convert hs using 1 <;> try rfl
    funext i
    rcases i with _ | j
    · rfl
    · by_cases hj : j = 0 <;> simp [feedbackStore, feedbackInput, hj, StackAction.apply]

private theorem feedback_emit_done {M : Machine} (x r : Word) :
    (feedbackProgram M).Done (some (.inr 3)) (feedbackStore (feedbackInput x) []) r (r.reverse ++ x)
      (x.length + 1) := by
  induction x generalizing r with
  | nil =>
    apply FiniteProgram.Done.step
    simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, feedbackInput,
      StackAction.apply, List.append_nil]
    exact .halt rfl
  | cons b x ih =>
    apply FiniteProgram.Done.step
    have h := ih (b :: r)
    simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, feedbackInput,
      ite_eq_left, List.head?_cons]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    convert h using 1 <;> try rfl
    funext i
    rcases i with _ | j
    · rfl
    · by_cases hj : j = 0 <;> simp [StackAction.apply, feedbackStore, feedbackInput, hj]

private theorem feedback_work_length {M : Machine} (input : Word) (n : ℕ) (i : WorkStacks M) :
    ((execute M input (List.replicate n ())).workStacks i).length ≤ input.length + n := by
  induction n with
  | zero =>
    by_cases hi : i = 0 <;> simp [execute, hi]
  | succ n ih =>
    rw [List.replicate_succ', execute_append, List.foldl_cons, List.foldl_nil]
    generalize he : execute M input (List.replicate n ()) = c at ih ⊢
    rcases c with ⟨_|q, s, r⟩
    · simp only [advance]
      change (s i).length ≤ input.length + n at ih
      omega
    · simp only [advance]
      cases h : (M.step q (fun i => (s i).head?) ()).2.1 i <;>
        simp [StackAction.apply] at ih ⊢ <;> omega

private inductive FeedbackTrace (M : Machine) : Word → Word → ℕ → ℕ → Prop where
  | done {input output s} :
      ExactRuns M input (false :: output) s → FeedbackTrace M input output 1 s
  | next {input state output count t s} :
      ExactRuns M input (true :: state) s → FeedbackTrace M state output count t →
      FeedbackTrace M input output (count + 1) (s + t)

private noncomputable def nativeFeedback (M : Machine) : Machine := (feedbackProgram M).compile

private theorem feedback_stage {M : Machine} {input raw : Word} {s : ℕ}
    (h : ExactRuns M input raw s) {output : Word} {t : ℕ}
    (dispatch : (feedbackProgram M).Done (some (.inr 2))
      (feedbackStore (feedbackInput raw) []) [] output t) :
    (feedbackProgram M).Done (some (.inl M.start)) (feedbackStore (feedbackInput input) [])
      [] output (t + input.length + 3 * s + 2) := by
  have hlen : raw.length ≤ s := by exact_mod_cast h.1.length_le
  obtain ⟨k, hk, hhalt, hraw⟩ := h.1
  have hks : k ≤ s := by exact_mod_cast hk
  have hsk : s ≤ k := le_of_not_gt fun hlt => h.2 k hlt hhalt
  have he : k = s := le_antisymm hks hsk
  subst k
  let c := execute M input (List.replicate s ())
  have hout : c.revOut.reverse = raw := hraw
  have hbuf : c.revOut.length ≤ s := by simpa only [← hout, List.length_reverse] using hlen
  have hLoad := feedback_load_prefix c.revOut [] (by simpa [hout] using dispatch)
  have hempty : (feedbackInput [] : WorkStacks M → Word) = fun _ => [] := by
    funext i
    simp [feedbackInput]
  rw [hempty] at hLoad
  have hClear := feedback_clear_prefix c.workStacks c.revOut (input.length + s)
    (feedback_work_length input s) hLoad
  have hEnd : (feedbackProgram M).Done (some (feedbackWork c.state))
      (feedbackStore c.workStacks c.revOut) [] output
      (t + 1 + c.revOut.length + (input.length + s) + 1) := by
    change c.state = none at hhalt
    rw [hhalt]
    exact hClear
  let c0 : Config M := ⟨some M.start, fun j => if j.val = 0 then input else [], []⟩
  have hc0 : c0.workStacks = feedbackInput input := by
    funext j
    change (if j.val = 0 then input else []) = if j = 0 then input else []
    by_cases hj : j = 0
    · subst j
      rfl
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj, hv]
  have hWork := feedback_work_prefix c0 s hEnd
  rw [hc0] at hWork
  exact done_mono hWork (by omega)

private theorem feedback_dispatch_finish {M : Machine} (output : Word) :
    (feedbackProgram M).Done (some (.inr 2))
      (feedbackStore (feedbackInput (false :: output)) []) [] output (output.length + 1 + 1) := by
  apply FiniteProgram.Done.step
  have h := feedback_emit_done (M := M) output []
  simp only [List.reverse_nil, List.nil_append] at h
  simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, feedbackInput]
  convert h using 1 <;> try rfl
  funext i
  rcases i with _ | j
  · rfl
  · by_cases hj : j = 0 <;> simp [StackAction.apply, feedbackStore, feedbackInput, hj]

private theorem feedback_dispatch_continue {M : Machine} {input output : Word} {t : ℕ}
    (h : (feedbackProgram M).Done (some (.inl M.start))
      (feedbackStore (feedbackInput input) []) [] output t) :
    (feedbackProgram M).Done (some (.inr 2)) (feedbackStore (feedbackInput (true :: input)) [])
      [] output (t + 1) := by
  apply FiniteProgram.Done.step
  simp only [FiniteProgram.transition, feedbackProgram, feedbackStore, feedbackInput]
  convert h using 1 <;> try rfl
  funext i
  rcases i with _ | j
  · rfl
  · by_cases hj : j = 0 <;> simp [StackAction.apply, feedbackStore, feedbackInput, hj]

private theorem nativeFeedback_runs {M : Machine} {input output : Word} {k t : ℕ}
    (h : FeedbackTrace M input output k t) :
    Runs (nativeFeedback M) input output (input.length + 8 * t + 8 * k : ℕ) := by
  have hd : (feedbackProgram M).Done (some (.inl M.start))
      (feedbackStore (feedbackInput input) []) [] output (input.length + 8 * t + 8 * k) := by
    induction h with
    | @done input output s h =>
      have hr : (false :: output).length ≤ s := by exact_mod_cast h.1.length_le
      exact done_mono (feedback_stage h (feedback_dispatch_finish output)) (by simp at hr; omega)
    | @next input state output count t s h hrest ih =>
      have hr : (true :: state).length ≤ s := by exact_mod_cast h.1.length_le
      exact done_mono (feedback_stage h (feedback_dispatch_continue ih)) (by simp at hr; omega)
  apply (feedbackProgram M).runs
  convert hd using 1 <;> try rfl
  funext i
  rcases i with _ | j
  · rfl
  · by_cases hj : j = 0 <;> simp [feedbackProgram, feedbackStore, feedbackInput, hj]

private inductive LoopScript (body : OracleProgram) (oracle : WordOracle) :
    Machine → Word → Word → List OracleCall → ℕ → Prop where
  | finish {M input output s} :
      ExactRuns M input (OracleStep.done (oracleLoopDone output)).encode s →
      LoopScript body oracle M input output []
        (s + (OracleStep.done (oracleLoopDone output)).encode.length + (oracleLoopDone output).length)
  | advanceBody {M input state output s t calls} :
      ExactRuns M input (OracleStep.done (oracleLoopNext state)).encode s →
      LoopScript body oracle body.initial state output calls t →
      LoopScript body oracle M input output calls
        (s + (OracleStep.done (oracleLoopNext state)).encode.length + (oracleLoopNext state).length + t)
  | ask {M input output s t a calls} :
      ExactRuns M input (OracleStep.ask a.packet a.state).encode s →
      oracle a.packet = some a.reply →
      LoopScript body oracle body.resume (OracleProgram.resumeInput a.state a.reply) output calls t →
      LoopScript body oracle M input output (a :: calls) (s + a.transferCost + t)

private theorem loopScript_finish {P : OracleProgram} {oracle : WordOracle}
    {M : Machine} {input output : Word} {calls : List OracleCall} {time : ℕ}
    (h : OracleTrace P oracle M input (oracleLoopDone output) calls time) :
    LoopScript P oracle M input output calls time := by
  generalize he : oracleLoopDone output = middle at h
  induction h with
  | done hrun =>
    cases he
    exact .finish hrun
  | ask hrun ha ht ih => exact .ask hrun ha (ih he)

private theorem loopScript_append {P : OracleProgram} {oracle : WordOracle}
    {M : Machine} {input state output : Word} {calls calls' : List OracleCall} {t u : ℕ}
    (h : OracleTrace P oracle M input (oracleLoopNext state) calls t)
    (h' : LoopScript P oracle P.initial state output calls' u) :
    LoopScript P oracle M input output (calls ++ calls') (t + u) := by
  generalize he : oracleLoopNext state = middle at h
  induction h with
  | done hrun =>
    cases he
    exact .advanceBody hrun h'
  | ask hrun ha ht ih =>
    simpa only [List.cons_append, Nat.add_assoc] using (LoopScript.ask hrun ha (ih he))

private theorem loopScript_exists {P : OracleProgram} {oracle : WordOracle} {fuel : ℕ}
    {input output : Word} {q : ℕ} {t : ℝ} (h : OracleLoopTrace P oracle fuel input output q t) :
    ∃ calls time, LoopScript P oracle P.initial input output calls time ∧
      calls.length = q ∧ (time : ℝ) ≤ t := by
  induction h with
  | done hr =>
    obtain ⟨calls, time, hTrace, hc, ht⟩ := hr
    exact ⟨calls, time, loopScript_finish hTrace, hc, ht⟩
  | next hr ht ih =>
    obtain ⟨calls, time, hTrace, hc, htime⟩ := hr
    obtain ⟨calls', time', hScript, hc', htime'⟩ := ih
    exact ⟨_, _, loopScript_append hTrace hScript, by simp [hc, hc'],
      by exact_mod_cast (add_le_add htime htime')⟩

private inductive DialogueSegments (F : Word → Word → ℕ → ℕ → Prop) (oracle : WordOracle) :
    Word → Word → List OracleCall → ℕ → ℕ → Prop where
  | done {input output n t} :
      F input (OracleStep.done output).encode n t → DialogueSegments F oracle input output [] n t
  | ask {input output n n' t t' a calls} :
      F input (OracleStep.ask a.packet a.state).encode n t →
      oracle a.packet = some a.reply →
      DialogueSegments F oracle (true :: OracleProgram.resumeInput a.state a.reply) output calls n' t' →
      DialogueSegments F oracle input output (a :: calls) (n + n') (t + t')

private theorem prepend_segment {F : Word → Word → ℕ → ℕ → Prop} {oracle : WordOracle}
    {input next output : Word} {calls : List OracleCall} {n t s : ℕ}
    (extend : ∀ raw k u, F next raw k u → F input raw (k + 1) (s + u))
    (h : DialogueSegments F oracle next output calls n t) :
    DialogueSegments F oracle input output calls (n + 1) (s + t) := by
  cases h with
  | done hdone => exact .done (extend _ _ _ hdone)
  | ask hstep hreply htail =>
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (DialogueSegments.ask (extend _ _ _ hstep) hreply htail)

private theorem dialogueSegments_count_le {F : Word → Word → ℕ → ℕ → Prop}
    {oracle : WordOracle} {input output : Word} {calls : List OracleCall} {n t : ℕ}
    (h : DialogueSegments F oracle input output calls n t)
    (nonempty : ∀ i o k q, F i o k q → 1 ≤ k) : calls.length ≤ n := by
  induction h with
  | done => simp
  | ask hstep _ _ ih =>
    have hq := nonempty _ _ _ _ hstep
    simp only [List.length_cons]
    omega

private theorem feedbackTrace_nonempty {M : Machine} {input output : Word} {n t : ℕ}
    (h : FeedbackTrace M input output n t) : 1 ≤ n := by
  cases h <;> omega

private theorem dialogueSegments_runs {F : Word → Word → ℕ → ℕ → Prop}
    {R : OracleProgram} {oracle : WordOracle} {L K W : ℝ} (hLW : L ≤ W) (hW : 1 ≤ W)
    (asResume : ∀ (a : OracleCall) (raw : Word) (n t : ℕ),
      ((OracleProgram.resumeInput a.state a.reply).length : ℝ) ≤ L →
      F (true :: OracleProgram.resumeInput a.state a.reply) raw n t →
      (n : ℝ) ≤ L → (t : ℝ) ≤ K →
      Runs R.resume (OracleProgram.resumeInput a.state a.reply) raw W)
    {supply : Word} {M : Machine} {input output : Word} {calls : List OracleCall} {n t : ℕ}
    (path : DialogueSegments F oracle supply output calls n t) (hn : (n : ℝ) ≤ L) (ht : (t : ℝ) ≤ K)
    (hCalls : ∀ a ∈ calls, (a.reply.length : ℝ) ≤ L ∧
      ((OracleProgram.resumeInput a.state a.reply).length : ℝ) ≤ L)
    (asCurrent : ∀ raw k u, F supply raw k u → (k : ℝ) ≤ L → (u : ℝ) ≤ K → Runs M input raw W) :
    ∃ work, OracleTrace R oracle M input output calls work ∧
      (work : ℝ) ≤ ((calls.length : ℝ) + 1) * (10 * W) := by
  induction path generalizing M input with
  | @done supply output n t h =>
    have hRun := asCurrent _ n t h hn ht
    obtain ⟨work, hwork, hexact⟩ := hRun.exact
    refine ⟨_, .done hexact, ?_⟩
    have hword := hRun.length_le
    have hout : (output.length : ℝ) ≤ (OracleStep.done output).encode.length :=
      by exact_mod_cast output_le_doneLength output
    simp only [List.length_nil, Nat.cast_zero, zero_add, one_mul, Nat.cast_add]
    linarith
  | @ask supply output n n' t t' a calls h hreply path ih =>
    have hA := hCalls a (List.mem_cons_self)
    have hn0 : (n : ℝ) ≤ L := (by exact_mod_cast Nat.le_add_right n n' : (n : ℝ) ≤ ((n + n' : ℕ) : ℝ)).trans hn
    have hn1 : (n' : ℝ) ≤ L := (by exact_mod_cast Nat.le_add_left n' n : (n' : ℝ) ≤ ((n + n' : ℕ) : ℝ)).trans hn
    have ht0 : (t : ℝ) ≤ K := (by exact_mod_cast Nat.le_add_right t t' : (t : ℝ) ≤ ((t + t' : ℕ) : ℝ)).trans ht
    have ht1 : (t' : ℝ) ≤ K := (by exact_mod_cast Nat.le_add_left t' t : (t' : ℝ) ≤ ((t + t' : ℕ) : ℝ)).trans ht
    obtain ⟨work', htail, htime'⟩ := ih hn1 ht1
      (fun a' ha' => hCalls a' (List.mem_cons_of_mem a ha'))
      (fun raw k u hf hk hu => asResume a raw k u hA.2 hf hk hu)
    have hRun := asCurrent _ n t h hn0 ht0
    obtain ⟨work, hwork, hexact⟩ := hRun.exact
    have hcharge := call_length_bound a hW hRun.length_le (hA.1.trans hLW)
    refine ⟨_, .ask hexact hreply htail, ?_⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private def formatLoopStep (wire : Word) : Word :=
  let bodyResult := fieldAt wire 1
  if (fieldAt wire 0)[0]?.getD false then false :: wire
  else if (fieldAt bodyResult 0)[0]?.getD false then true :: false :: fieldAt bodyResult 1
  else false :: (OracleStep.done (fieldAt bodyResult 1)).encode

private theorem formatLoopStep_fp : formatLoopStep ∈ FP := by
  have field (i : ℕ) := fieldAt_fp id_mem_FP (UnaryFn.const i)
  have nested (i : ℕ) := fieldAt_fp (field 1) (UnaryFn.const i)
  have yes : (fun wire : Word => true :: false :: fieldAt (fieldAt wire 1) 1) ∈ FP :=
    Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (nested 1)
  have no : (fun wire : Word => false :: (OracleStep.done (fieldAt (fieldAt wire 1) 1)).encode) ∈ FP :=
    Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (encodeDone_fp (nested 1))
  exact (FPPred.getBit (field 0) (UnaryFn.const 0)).ite_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) id_mem_FP)
    ((FPPred.getBit (nested 0) (UnaryFn.const 0)).ite_mem_FP yes no)

private theorem formattedLoopAsk (packet state : Word) :
    formatLoopStep (OracleStep.ask packet state).encode =
      false :: (OracleStep.ask packet state).encode := by
  simp [formatLoopStep, OracleStep.encode, fieldAt_pack]

private theorem formattedLoopFinish (output : Word) :
    formatLoopStep (OracleStep.done (oracleLoopDone output)).encode =
      false :: (OracleStep.done output).encode := by
  simp [formatLoopStep, OracleStep.encode, oracleLoopDone, fieldAt_pack]

private theorem formattedLoopContinue (state : Word) :
    formatLoopStep (OracleStep.done (oracleLoopNext state)).encode = true :: false :: state := by
  simp [formatLoopStep, OracleStep.encode, oracleLoopNext, fieldAt_pack]

private theorem loopScript_call_cost {body : OracleProgram} {oracle : WordOracle}
    {M : Machine} {input output : Word} {calls : List OracleCall} {t : ℕ}
    (h : LoopScript body oracle M input output calls t) (a : OracleCall) (ha : a ∈ calls) :
    a.transferCost ≤ t := by
  induction h with
  | finish => simp at ha
  | advanceBody _ _ ih => exact ih ha |>.trans (Nat.le_add_left _ _)
  | ask _ _ _ ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · omega
    · have hle := ih hm
      omega

private theorem exactSteps_pos {M : Machine} {input output : Word} {s : ℕ}
    (h : ExactRuns M input output s) : 1 ≤ s := by
  have hs : (0 : ℝ) < s := h.1.pos
  exact Nat.succ_le_of_lt (by exact_mod_cast hs)

private theorem loopScript_segments {body : OracleProgram} {oracle : WordOracle} {J : Machine}
    {L W : ℝ} (runRound : ∀ (b : Bool) (input : Word) (action : OracleStep) (s : ℕ),
      (s : ℝ) ≤ L → ExactRuns (chooseMachine body.resume body.initial b) input action.encode s →
      Runs J (b :: input) (formatLoopStep action.encode) W)
    {M : Machine} {input output : Word} {calls : List OracleCall} {t : ℕ} {b : Bool}
    (h : LoopScript body oracle M input output calls t)
    (hm : M = chooseMachine body.resume body.initial b) (ht : (t : ℝ) ≤ L) :
    ∃ rounds steps, DialogueSegments (FeedbackTrace J) oracle (b :: input) output calls rounds steps ∧
      rounds ≤ t ∧ (steps : ℝ) ≤ (rounds : ℝ) * W := by
  induction h generalizing b with
  | @finish M input output s hrun =>
    have hs : (s : ℝ) ≤ L :=
      (by exact_mod_cast (show s ≤ s + (OracleStep.done (oracleLoopDone output)).encode.length +
        (oracleLoopDone output).length by omega) : (s : ℝ) ≤ _).trans ht
    obtain ⟨n, hn, he⟩ := (runRound b input (.done (oracleLoopDone output)) s hs
      (hm ▸ hrun)).exact
    rw [formattedLoopFinish] at he
    refine ⟨1, n, .done (.done he), ?_, by simpa using hn⟩
    have hp := exactSteps_pos hrun
    omega
  | @advanceBody M input state output s t calls hrun hTail ih =>
    have hs : (s : ℝ) ≤ L :=
      (by exact_mod_cast (show s ≤ s + (OracleStep.done (oracleLoopNext state)).encode.length +
        (oracleLoopNext state).length + t by omega) : (s : ℝ) ≤ _).trans ht
    have ht' : (t : ℝ) ≤ L :=
      (by exact_mod_cast (show t ≤ s + (OracleStep.done (oracleLoopNext state)).encode.length +
        (oracleLoopNext state).length + t by omega) : (t : ℝ) ≤ _).trans ht
    obtain ⟨r, k, hcont, hr, hk⟩ := ih (b := false) rfl ht'
    obtain ⟨n, hn, he⟩ := (runRound b input (.done (oracleLoopNext state)) s hs (hm ▸ hrun)).exact
    rw [formattedLoopContinue] at he
    refine ⟨r + 1, n + k, prepend_segment (fun _ _ _ hf => .next he hf) hcont,
      ?_, ?_⟩
    · have hp := exactSteps_pos hrun
      omega
    · push_cast
      linarith
  | @ask M input output s t a calls hrun hreply hTail ih =>
    have hs : (s : ℝ) ≤ L :=
      (by exact_mod_cast (show s ≤ s + a.transferCost + t by omega) : (s : ℝ) ≤ _).trans ht
    have ht' : (t : ℝ) ≤ L :=
      (by exact_mod_cast (show t ≤ s + a.transferCost + t by omega) : (t : ℝ) ≤ _).trans ht
    obtain ⟨r, k, hcont, hr, hk⟩ := ih (b := true) rfl ht'
    obtain ⟨n, hn, he⟩ := (runRound b input (.ask a.packet a.state) s hs (hm ▸ hrun)).exact
    rw [formattedLoopAsk] at he
    refine ⟨1 + r, n + k, .ask (.done he) hreply hcont, ?_, ?_⟩
    · have hp := exactSteps_pos hrun
      omega
    · push_cast
      linarith

private theorem loopStepProgram (body : OracleProgram) :
    ∃ (M : Machine) (C d : ℕ), ∀ (b : Bool) (input : Word) (action : OracleStep) (s L : ℝ),
      1 ≤ L → s ≤ L → Runs (chooseMachine body.resume body.initial b) input action.encode s →
      Runs M (b :: input) (formatLoopStep action.encode) ((C : ℝ) * L ^ d) := by
  obtain ⟨Post, C, d, hPost⟩ := runs_of_fp formatLoopStep_fp
  let A := C * 2 ^ d
  refine ⟨compose (nativeSelect body.resume body.initial) Post, A + 4, d + 1, ?_⟩
  intro b input action s L hL hs hRun
  have hword := hRun.length_le.trans hs
  have hPostTime := word_budget C d 1 action.encode hL (by simpa using hword)
  have ha : (C : ℝ) * (action.encode.length + 1 : ℝ) ^ d ≤ (A : ℝ) * L ^ d := hPostTime
  have hp : (A : ℝ) * L ^ d ≤ (A : ℝ) * L ^ (d + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (Nat.le_succ _)) (by positivity)
  have hL' : L ≤ L ^ (d + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ d + 1 by omega)
  apply ((nativeSelect_runs body.resume body.initial b hRun).comp (hPost action.encode)).mono
  push_cast
  linarith

private theorem prepareFeedback (J : Machine) (A d : ℕ) {prepare : Word → Word}
    (hPrepare : prepare ∈ FP) :
    ∃ (M : Machine) (C e : ℕ), ∀ (input output : Word) (n t : ℕ) (L : ℝ),
      1 ≤ L → (input.length : ℝ) ≤ L → ((prepare input).length : ℝ) ≤ 2 * L →
      (n : ℝ) ≤ L → (t : ℝ) ≤ (A : ℝ) * L ^ (d + 1) →
      FeedbackTrace J (prepare input) output n t → Runs M input output (C * L ^ e) := by
  obtain ⟨Prep, B, b, hPrep⟩ := runs_of_fp hPrepare
  let K := B * 2 ^ b
  let e := b + d + 2
  refine ⟨compose Prep (nativeFeedback J), K + 8 * A + 13, e, ?_⟩
  intro input output n t L hL hi hp hn ht h
  have hc := word_budget B b 1 input hL (by simpa using hi)
  change (B : ℝ) * (input.length + 1 : ℝ) ^ b ≤ (K : ℝ) * L ^ b at hc
  have heK : (K : ℝ) * L ^ b ≤ (K : ℝ) * L ^ e :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show b ≤ e by dsimp [e]; omega)) (by positivity)
  have heA : (A : ℝ) * L ^ (d + 1) ≤ (A : ℝ) * L ^ e :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show d + 1 ≤ e by dsimp [e]; omega))
      (by positivity)
  have hLe : L ≤ L ^ e := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ e by dsimp [e]; omega))
  apply ((hPrep input).comp (nativeFeedback_runs h)).mono
  push_cast
  linarith [hc.trans heK, ht.trans heA]

theorem boundedLoop (body : OracleProgram) :
    ∃ R : OracleProgram, ∃ C d : ℕ, ∀ oracle fuel state output q t,
      OracleLoopTrace body oracle fuel state output q t →
      OracleRuns R oracle (oracleLoopInput fuel state) output q
        ((C : ℝ) * (t + (oracleLoopInput fuel state).length + 1) ^ d) := by
  obtain ⟨J, A, d, hJ⟩ := loopStepProgram body
  let prepareInitial (input : Word) := false :: fieldAt input 1
  let prepareResume (input : Word) := true :: input
  have hPrepI : prepareInitial ∈ FP := Cobham.appendFn_mem_FP (constFn_mem_FP [false])
    (fieldAt_fp id_mem_FP (UnaryFn.const 1))
  have hPrepR : prepareResume ∈ FP := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) id_mem_FP
  obtain ⟨I, B, b, hI⟩ := prepareFeedback J A d hPrepI
  obtain ⟨R, C, c, hR⟩ := prepareFeedback J A d hPrepR
  let P : OracleProgram := ⟨I, R⟩
  let K := B + C + 1
  let e := b + c + 1
  refine ⟨P, 10 * K, e + 1, ?_⟩
  intro oracle fuel state output q t htrace
  obtain ⟨calls, total, hs, rfl, ht⟩ := loopScript_exists htrace
  let input := oracleLoopInput fuel state
  let L : ℝ := t + input.length + 1
  let W : ℝ := (K : ℝ) * L ^ e
  have ht0 : 0 ≤ t := (Nat.cast_nonneg total).trans ht
  have hsL : t ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) input.length]
  have hiL : (input.length : ℝ) ≤ L := by dsimp [L]; linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) input.length]
  have heL : L ≤ L ^ e := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ e by dsimp [e]; omega))
  have hK : (1 : ℝ) ≤ K := by
    dsimp [K]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) C]
  have hLW : L ≤ W := heL.trans (le_mul_of_one_le_left (by positivity) hK)
  have hBI : (B : ℝ) * L ^ b ≤ W := by
    apply mul_le_mul
    · dsimp [K]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) C]
    · exact pow_le_pow_right₀ hL (show b ≤ e by dsimp [e]; omega)
    · positivity
    · positivity
  have hCR : (C : ℝ) * L ^ c ≤ W := by
    apply mul_le_mul
    · dsimp [K]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) B]
    · exact pow_le_pow_right₀ hL (show c ≤ e by dsimp [e]; omega)
    · positivity
    · positivity
  have stepRound (flag : Bool) (supply : Word) (action : OracleStep) (s : ℕ) (hle : (s : ℝ) ≤ L)
      (hr : ExactRuns (chooseMachine body.resume body.initial flag) supply action.encode s) :
      Runs J (flag :: supply) (formatLoopStep action.encode) ((A : ℝ) * L ^ d) :=
    hJ flag supply action s L hL hle hr.1
  obtain ⟨rounds, elapsed, segments, hrounds, helapsed⟩ :=
    loopScript_segments stepRound (b := false) hs rfl (ht.trans hsL)
  have hrL : (rounds : ℝ) ≤ L := (by exact_mod_cast hrounds : (rounds : ℝ) ≤ total).trans (ht.trans hsL)
  have helapsed' : (elapsed : ℝ) ≤ (A : ℝ) * L ^ (d + 1) := by
    refine helapsed.trans ?_
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hrL (show 0 ≤ (A : ℝ) * L ^ d by positivity)]
  have hcall (a : OracleCall) (ha : a ∈ calls) :
      (a.reply.length : ℝ) ≤ L ∧ ((OracleProgram.resumeInput a.state a.reply).length : ℝ) ≤ L := by
    have hcap := (by exact_mod_cast loopScript_call_cost hs a ha : (a.transferCost : ℝ) ≤ total).trans
      (ht.trans hsL)
    refine ⟨le_trans ?_ hcap, le_trans ?_ hcap⟩
    · exact_mod_cast (show a.reply.length ≤ a.transferCost by unfold OracleCall.transferCost; omega)
    · exact_mod_cast (show (OracleProgram.resumeInput a.state a.reply).length ≤ a.transferCost by
        unfold OracleCall.transferCost
        omega)
  have hprepare : prepareInitial input = false :: state := by
    simp [prepareInitial, input, oracleLoopInput, fieldAt_pack]
  have hstate : (state.length : ℝ) ≤ L := le_trans (b := (input.length : ℝ)) (by
    change (state.length : ℝ) ≤ (OracleProgram.resumeInput (natBits fuel) state).length
    rw [resume_length]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) state.length, Nat.cast_nonneg (α := ℝ) (natBits fuel).length]) hiL
  have initialStep (raw : Word) (n u : ℕ) (h : FeedbackTrace J (false :: state) raw n u)
      (hn : (n : ℝ) ≤ L) (hu : (u : ℝ) ≤ (A : ℝ) * L ^ (d + 1)) :
      Runs P.initial input raw W := by
    have hsize : ((prepareInitial input).length : ℝ) ≤ 2 * L := by
      rw [hprepare, List.length_cons]
      push_cast
      linarith
    have hRun := hI input raw n u L hL hiL hsize hn hu (by rwa [hprepare])
    exact hRun.mono hBI
  have resumeStep (a : OracleCall) (raw : Word) (n u : ℕ)
      (ha : ((OracleProgram.resumeInput a.state a.reply).length : ℝ) ≤ L)
      (h : FeedbackTrace J (true :: OracleProgram.resumeInput a.state a.reply) raw n u)
      (hn : (n : ℝ) ≤ L) (hu : (u : ℝ) ≤ (A : ℝ) * L ^ (d + 1)) :
      Runs P.resume (OracleProgram.resumeInput a.state a.reply) raw W := by
    let w := OracleProgram.resumeInput a.state a.reply
    have hsize : ((prepareResume w).length : ℝ) ≤ 2 * L := by
      simp only [prepareResume, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact add_le_add ha hL |>.trans_eq (by ring)
    exact (hR w raw n u L hL ha hsize hn hu h).mono hCR
  obtain ⟨work, hw, hwork⟩ := dialogueSegments_runs hLW (hL.trans hLW) resumeStep segments
    hrL helapsed' hcall initialStep
  refine ⟨calls, work, hw, rfl, ?_⟩
  have hcount : calls.length ≤ rounds :=
    dialogueSegments_count_le segments (fun _ _ _ _ h => feedbackTrace_nonempty h)
  have hcL : (calls.length : ℝ) + 1 ≤ L := by
    have hc : (calls.length : ℝ) ≤ rounds := by exact_mod_cast hcount
    have hr : (rounds : ℝ) ≤ total := by exact_mod_cast hrounds
    dsimp [L]
    linarith [hc.trans (hr.trans ht), Nat.cast_nonneg (α := ℝ) input.length]
  calc
    _ ≤ ((calls.length : ℝ) + 1) * (10 * W) := hwork
    _ ≤ L * (10 * W) := mul_le_mul_of_nonneg_right hcL (by positivity)
    _ = ((10 * K : ℕ) : ℝ) * L ^ (e + 1) := by
      dsimp only [W]
      push_cast
      rw [pow_succ]
      ring

private def tableFeedbackInput (resume : Bool) (table input : Word) : Word :=
  resume :: pack [table, input]

private def tableRequest (raw : Word) : Word :=
  pack [frameBody (fieldAt raw 2), fieldAt raw 1]

private theorem tableRequest_fp : tableRequest ∈ FP :=
  pack_pair_fp (mem_FP_comp (fieldAt_fp id_mem_FP (UnaryFn.const 2)) frameBody_fp)
    (fieldAt_fp id_mem_FP (UnaryFn.const 1))

private def tableAnswerNext (stream : Word) : Word :=
  [true, true] ++ pack [frameBody (fieldAt (frameBody stream) 2),
    pack [fieldAt (fieldAt (frameBody stream) 2) 1, frameRest stream]]

set_option maxHeartbeats 700000 in
private theorem tableAnswerNext_fp : tableAnswerNext ∈ FP := by
  have hstored : (fun w => fieldAt (frameBody w) 2) ∈ FP := fieldAt_fp frameBody_fp (UnaryFn.const 2)
  have htable : (fun w => frameBody (fieldAt (frameBody w) 2)) ∈ FP :=
    mem_FP_comp (f := fun w => fieldAt (frameBody w) 2) (g := frameBody) hstored frameBody_fp
  have hstate : (fun w => fieldAt (fieldAt (frameBody w) 2) 1) ∈ FP := fieldAt_fp hstored (UnaryFn.const 1)
  have hresume : (fun w => pack [fieldAt (fieldAt (frameBody w) 2) 1, frameRest w]) ∈ FP :=
    pack_pair_fp hstate frameRest_fp
  unfold tableAnswerNext
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [true, true]) (pack_pair_fp htable hresume)

private theorem tableRequest_exact (table packet state : Word) :
    tableRequest (OracleStep.ask packet (pack [table, state])).encode = pack [table, packet] := by
  let raw := pack [[true], packet, pack [table, state]]
  have hp : fieldAt raw 1 = packet := by simp [raw, fieldAt_pack]
  have hs : fieldAt raw 2 = pack [table, state] := by simp [raw, fieldAt_pack]
  change pack [frameBody (fieldAt raw 2), fieldAt raw 1] = _
  rw [hs, hp, frameBody_pack]

private theorem tableAnswerNext_exact (table packet state reply : Word) :
    tableAnswerNext (frame (OracleStep.ask packet (pack [table, state])).encode ++ reply) =
      true :: tableFeedbackInput true table (OracleProgram.resumeInput state reply) := by
  let raw := pack [[true], packet, pack [table, state]]
  have hs : fieldAt raw 2 = pack [table, state] := by simp [raw, fieldAt_pack]
  have hf : fieldAt (pack [table, state]) 1 = state := by simp [fieldAt_pack]
  change tableAnswerNext (frame raw ++ reply) = _
  rw [tableAnswerNext, (read_frame_prefix raw reply).1, (read_frame_prefix raw reply).2, hs,
    frameBody_pack, hf]
  rfl

private theorem tableAnswerProgram (A : Machine) (answerC answerD : ℕ) :
    ∃ M : Machine, ∃ C d : ℕ,
      (∀ (table packet state reply : Word) (L : ℝ), 1 ≤ L → (table.length : ℝ) ≤ L →
        (packet.length : ℝ) ≤ L → (state.length : ℝ) ≤ L → (reply.length : ℝ) ≤ L →
        ((OracleStep.ask packet (pack [table, state])).encode.length : ℝ) ≤ 8 * L →
        Runs A (pack [table, packet]) reply ((answerC : ℝ) * (table.length + packet.length + 1) ^ answerD) →
        Runs M (OracleStep.ask packet (pack [table, state])).encode
          (true :: tableFeedbackInput true table (OracleProgram.resumeInput state reply))
          ((C : ℝ) * L ^ d)) ∧
      (∀ (output : Word) (L : ℝ), 1 ≤ L → ((OracleStep.done output).encode.length : ℝ) ≤ 8 * L →
        Runs M (OracleStep.done output).encode (false :: output) ((C : ℝ) * L ^ d)) := by
  obtain ⟨Prep, B, b, hPrep⟩ := runs_of_fp tableRequest_fp
  obtain ⟨Next, N, n, hNext⟩ := runs_of_fp tableAnswerNext_fp
  let stop (raw : Word) := false :: fieldAt raw 1
  have hStopFP : stop ∈ FP := Cobham.appendFn_mem_FP (constFn_mem_FP [false])
    (fieldAt_fp id_mem_FP (UnaryFn.const 1))
  obtain ⟨Stop, S, s, hStop⟩ := runs_of_fp hStopFP
  let Go := compose (SantaClaus.retain (compose Prep A)) Next
  obtain ⟨M, E, e, hM⟩ := selectPrefix Go Stop (fieldAt_fp id_mem_FP (UnaryFn.const 0))
  let Kb := B * 9 ^ b
  let Kn := N * 19 ^ n
  let Ka := answerC * 3 ^ answerD
  let Ks := S * 9 ^ s
  let D := b + n + s + answerD + e + 1
  refine ⟨M, Kb + Kn + Ka + Ks + E + 54, D, ?_, ?_⟩
  · intro table packet state reply L hL ht hp _ hr hw hA
    let raw := (OracleStep.ask packet (pack [table, state])).encode
    let query := pack [table, packet]
    let stream := frame raw ++ reply
    have hprep := hPrep raw
    change Runs Prep raw (tableRequest (OracleStep.ask packet (pack [table, state])).encode) _ at hprep
    rw [tableRequest_exact] at hprep
    have hstream : (stream.length : ℝ) ≤ 18 * L := by
      simp only [stream, frame, List.length_append, List.length_replicate, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      change ((raw.length : ℕ) : ℝ) ≤ _ at hw
      linarith
    have hquery : (query.length : ℝ) ≤ 6 * L := by
      change ((OracleProgram.resumeInput table packet).length : ℝ) ≤ _
      rw [resume_length]
      push_cast
      linarith
    have hnext := hNext stream
    change Runs Next stream (tableAnswerNext (frame raw ++ reply)) _ at hnext
    rw [tableAnswerNext_exact] at hnext
    have hpick : fieldAt raw 0 = [true] := by simp [raw, OracleStep.encode, fieldAt_pack]
    have hb : (B : ℝ) * (raw.length + 1 : ℝ) ^ b ≤ (Kb : ℝ) * L ^ b := word_budget B b 8 raw hL hw
    have hn : (N : ℝ) * (stream.length + 1 : ℝ) ^ n ≤ (Kn : ℝ) * L ^ n :=
      word_budget N n 18 stream hL hstream
    have ha : (answerC : ℝ) * (table.length + packet.length + 1 : ℝ) ^ answerD ≤
        (Ka : ℝ) * L ^ answerD := by
      dsimp only [Ka]
      push_cast
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    have hgo := ((hprep.comp hA).retain).comp hnext
    have hgo' : Runs Go raw (true :: tableFeedbackInput true table (OracleProgram.resumeInput state reply))
        ((Kb : ℝ) * L ^ b + (Kn : ℝ) * L ^ n + (Ka : ℝ) * L ^ answerD + 54 * L) := by
      apply hgo.mono
      change 3 * (raw.length : ℝ) + 3 +
        ((B : ℝ) * (raw.length + 1 : ℝ) ^ b + (query.length : ℝ) + 1 +
          (answerC : ℝ) * (table.length + packet.length + 1 : ℝ) ^ answerD) +
        (stream.length : ℝ) + 1 + (N : ℝ) * (stream.length + 1 : ℝ) ^ n ≤ _
      change (raw.length : ℝ) ≤ 8 * L at hw
      linarith
    have hpow (r : ℕ) (h : r ≤ D) (F : ℕ) : (F : ℝ) * L ^ r ≤ (F : ℝ) * L ^ D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h) (by positivity)
    have hLD : L ≤ L ^ D := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega)
    have hbD := hpow b (show b ≤ D by dsimp [D]; omega) Kb
    have hnD := hpow n (show n ≤ D by dsimp [D]; omega) Kn
    have haD := hpow answerD (show answerD ≤ D by dsimp [D]; omega) Ka
    have heD := hpow e (show e ≤ D by dsimp [D]; omega) E
    have hnon : 0 ≤ (Ks : ℝ) * L ^ D := by positivity
    apply (hM true raw _ _ L hL hw hpick hgo').mono
    push_cast
    linarith
  · intro output L hL hw
    let raw := (OracleStep.done output).encode
    have hstop := hStop raw
    have hout : stop raw = false :: output := by simp [stop, raw, OracleStep.encode, fieldAt_pack]
    rw [hout] at hstop
    have hpick : fieldAt raw 0 = [false] := by simp [raw, OracleStep.encode, fieldAt_pack]
    have hs : (S : ℝ) * (raw.length + 1 : ℝ) ^ s ≤ (Ks : ℝ) * L ^ s := word_budget S s 8 raw hL hw
    have hsD : (Ks : ℝ) * L ^ s ≤ (Ks : ℝ) * L ^ D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show s ≤ D by dsimp [D]; omega)) (by positivity)
    have heD : (E : ℝ) * L ^ e ≤ (E : ℝ) * L ^ D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show e ≤ D by dsimp [D]; omega)) (by positivity)
    have hnon : 0 ≤ (Kb : ℝ) * L ^ D + (Kn : ℝ) * L ^ D + (Ka : ℝ) * L ^ D + 54 * L ^ D := by
      positivity
    apply (hM false raw _ _ L hL hw hpick hstop).mono
    push_cast
    linarith [hs.trans hsD]

private theorem tableFeedbackTrace {P : OracleProgram} {oracle : WordOracle} {J : Machine}
    {table : Word} {L W : ℝ}
    (done : ∀ (resume : Bool) (input output : Word) (s : ℕ),
       (input.length : ℝ) ≤ L → (s : ℝ) ≤ L →
       ExactRuns (chooseMachine P.resume P.initial resume) input (OracleStep.done output).encode s →
       Runs J (tableFeedbackInput resume table input) (false :: output) W)
    (ask : ∀ (resume : Bool) (input : Word) (a : OracleCall) (s : ℕ),
       (input.length : ℝ) ≤ L → (s : ℝ) ≤ L → (a.reply.length : ℝ) ≤ L →
       ExactRuns (chooseMachine P.resume P.initial resume) input (OracleStep.ask a.packet a.state).encode s →
       oracle a.packet = some a.reply →
       Runs J (tableFeedbackInput resume table input)
         (true :: tableFeedbackInput true table (OracleProgram.resumeInput a.state a.reply)) W)
    {M : Machine} {input output : Word} {calls : List OracleCall} {time : ℕ}
    (trace : OracleTrace P oracle M input output calls time) (resume : Bool)
    (hM : M = chooseMachine P.resume P.initial resume)
    (hin : (input.length : ℝ) ≤ L) (ht : (time : ℝ) ≤ L) :
    ∃ total, FeedbackTrace J (tableFeedbackInput resume table input) output (calls.length + 1) total ∧
      (total : ℝ) ≤ (calls.length + 1 : ℝ) * W := by
  induction trace generalizing resume with
  | @done M input output s hr =>
    have hs : (s : ℝ) ≤ L := by
      refine le_trans ?_ ht
      exact_mod_cast (show s ≤ s + (OracleStep.done output).encode.length + output.length by omega)
    obtain ⟨n, hn, he⟩ := (done resume input output s hin hs (hM ▸ hr)).exact
    exact ⟨n, .done he, by simpa using hn⟩
  | @ask M input output s t a calls hr hreply hnext ih =>
    have hs : (s : ℝ) ≤ L :=
      (by exact_mod_cast (show s ≤ s + a.transferCost + t by omega) : (s : ℝ) ≤ _).trans ht
    have ht' : (t : ℝ) ≤ L :=
      (by exact_mod_cast (show t ≤ s + a.transferCost + t by omega) : (t : ℝ) ≤ _).trans ht
    have hrep : (a.reply.length : ℝ) ≤ L := by
      refine le_trans ?_ ht
      exact_mod_cast (show a.reply.length ≤ s + a.transferCost + t by unfold OracleCall.transferCost; omega)
    have hframe : ((OracleProgram.resumeInput a.state a.reply).length : ℝ) ≤ L := by
      refine le_trans ?_ ht
      exact_mod_cast (show (OracleProgram.resumeInput a.state a.reply).length ≤
        s + a.transferCost + t by unfold OracleCall.transferCost; omega)
    obtain ⟨other, ho, hot⟩ := ih true rfl hframe ht'
    obtain ⟨n, hn, he⟩ := (ask resume input a s hin hs hrep (hM ▸ hr) hreply).exact
    refine ⟨n + other, .next he ho, ?_⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Table replies are computed at run time by the fixed finite answer machine. Only requests
actually made in a dialogue need to be answered, and the simulation preserves the output. -/
theorem compileTable (P : OracleProgram) (A : Machine) (answerC answerD : ℕ) :
    ∃ M : Machine, ∃ C d : ℕ, ∀ (table input output : Word) (oracle : WordOracle) q t,
      (∀ packet reply, oracle packet = some reply →
        Runs A (pack [table, packet]) reply
          ((answerC : ℝ) * (table.length + packet.length + 1) ^ answerD)) →
      OracleRuns P oracle input output q t →
      Runs M (pack [table, input]) output
        ((C : ℝ) * (t + table.length + input.length + 1) ^ d) := by
  let before (w : Word) := fieldAt w 1
  have hBefore : before ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  obtain ⟨I, B, b, hI⟩ := retainStepProgram P.initial false hBefore frameBody_fp
  obtain ⟨R, C, c, hR⟩ := retainStepProgram P.resume false hBefore frameBody_fp
  obtain ⟨Answer, F, f, hAnswer, hHalt⟩ := tableAnswerProgram A answerC answerD
  let J := compose (nativeSelect R I) Answer
  let D := b + c + f + 1
  let K := B + C + F + 10
  let prepare (w : Word) := false :: w
  have hprepare : prepare ∈ FP := Cobham.appendFn_mem_FP (constFn_mem_FP [false]) id_mem_FP
  obtain ⟨M, G, e, hM⟩ := prepareFeedback J K D hprepare
  refine ⟨M, G * 2 ^ e, e, ?_⟩
  intro table input output oracle q t hlegal hRun
  obtain ⟨calls, time, htrace, _, ht⟩ := hRun
  let L : ℝ := 2 * (t + table.length + input.length + 1)
  let W : ℝ := K * L ^ D
  have ht0 := (Nat.cast_nonneg time : (0 : ℝ) ≤ time).trans ht
  have hL : 1 ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) table.length, Nat.cast_nonneg (α := ℝ) input.length]
  have htL : t ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) table.length, Nat.cast_nonneg (α := ℝ) input.length]
  have htable : (table.length : ℝ) ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) table.length, Nat.cast_nonneg (α := ℝ) input.length]
  have hinput : ((pack [table, input]).length : ℝ) ≤ L := by
    change ((OracleProgram.resumeInput table input).length : ℝ) ≤ _
    rw [resume_length]
    dsimp only [L]
    push_cast
    linarith
  have hpow (r : ℕ) (hr : r ≤ D) (A : ℕ) : (A : ℝ) * L ^ r ≤ (A : ℝ) * L ^ D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hr) (by positivity)
  have hBD := hpow b (show b ≤ D by dsimp [D]; omega) B
  have hCD := hpow c (show c ≤ D by dsimp [D]; omega) C
  have hFD := hpow f (show f ≤ D by dsimp [D]; omega) F
  have hLD : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ D by dsimp [D]; omega)
  have simulate (resume : Bool) (original : Word) (step : OracleStep) (s : ℕ)
      (hi : (original.length : ℝ) ≤ L) (hs : (s : ℝ) ≤ L)
      (hexact : ExactRuns (chooseMachine P.resume P.initial resume) original step.encode s)
      {next : Word} (hnext : Runs Answer (retainedStep false table step).encode next ((F : ℝ) * L ^ f))
      (hsize : ((retainedStep false table step).encode.length : ℝ) ≤ 8 * L) :
      Runs J (tableFeedbackInput resume table original) next W := by
    let boxed := pack [table, original]
    have hb : (boxed.length : ℝ) ≤ 8 * L := by
      change ((OracleProgram.resumeInput table original).length : ℝ) ≤ _
      rw [resume_length]
      push_cast
      linarith
    have he : before boxed = original := by simp [before, boxed, fieldAt_pack]
    have hk : frameBody boxed = table := frameBody_pack _ _
    have hbottom : 0 ≤ (B : ℝ) * L ^ D := by positivity
    have htop : 0 ≤ (C : ℝ) * L ^ D := by positivity
    cases resume with
    | false =>
      have hw := hI boxed step s L hL hb (by rw [he]; exact hi) hs (by rw [he]; exact hexact.1)
      rw [hk] at hw
      apply ((nativeSelect_runs R I false hw).comp hnext).mono
      dsimp only [W, K]
      push_cast
      linarith [hL.trans hLD]
    | true =>
      have hw := hR boxed step s L hL hb (by rw [he]; exact hi) hs (by rw [he]; exact hexact.1)
      rw [hk] at hw
      apply ((nativeSelect_runs R I true hw).comp hnext).mono
      dsimp only [W, K]
      push_cast
      linarith [hL.trans hLD]
  have doneStep (resume : Bool) (original result : Word) (s : ℕ)
      (hi : (original.length : ℝ) ≤ L) (hs : (s : ℝ) ≤ L)
      (hexact : ExactRuns (chooseMachine P.resume P.initial resume) original (OracleStep.done result).encode s) :
      Runs J (tableFeedbackInput resume table original) (false :: result) W := by
    have hsize := hexact.1.length_le.trans hs
    have hsize' : ((OracleStep.done result).encode.length : ℝ) ≤ 8 * L := by linarith
    exact simulate resume original (.done result) s hi hs hexact (hHalt result L hL hsize') hsize'
  have askStep (resume : Bool) (original : Word) (a : OracleCall) (s : ℕ)
      (hi : (original.length : ℝ) ≤ L) (hs : (s : ℝ) ≤ L) (hr : (a.reply.length : ℝ) ≤ L)
      (hexact : ExactRuns (chooseMachine P.resume P.initial resume) original (OracleStep.ask a.packet a.state).encode s)
      (hreply : oracle a.packet = some a.reply) :
      Runs J (tableFeedbackInput resume table original)
        (true :: tableFeedbackInput true table (OracleProgram.resumeInput a.state a.reply)) W := by
    have hsize := hexact.1.length_le.trans hs
    rw [ask_length] at hsize
    push_cast at hsize
    have hp : (a.packet.length : ℝ) ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) a.state.length]
    have ha : (a.state.length : ℝ) ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) a.packet.length]
    have hwide : ((OracleStep.ask a.packet (pack [table, a.state])).encode.length : ℝ) ≤ 8 * L := by
      change ((OracleStep.ask a.packet (OracleProgram.resumeInput table a.state)).encode.length : ℝ) ≤ _
      rw [ask_length, resume_length]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) a.packet.length]
    exact simulate resume original (.ask a.packet a.state) s hi hs hexact
      (hAnswer table a.packet a.state a.reply L hL htable hp ha hr hwide (hlegal _ _ hreply)) hwide
  have hin : (input.length : ℝ) ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) table.length, Nat.cast_nonneg (α := ℝ) input.length]
  obtain ⟨work, hw, hwork⟩ := tableFeedbackTrace doneStep askStep htrace false rfl hin (ht.trans htL)
  have hcount : (calls.length : ℝ) ≤ t :=
    (by exact_mod_cast trace_queries_le_steps htrace : (calls.length : ℝ) ≤ time).trans ht
  have hcount' : (calls.length : ℝ) + 1 ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) table.length, Nat.cast_nonneg (α := ℝ) input.length]
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hbudget : (work : ℝ) ≤ (K : ℝ) * L ^ (D + 1) := by
    refine hwork.trans ((mul_le_mul_of_nonneg_right hcount' hW).trans ?_)
    exact le_of_eq (by dsimp only [W]; rw [pow_succ]; ring)
  have hprepared : ((prepare (pack [table, input])).length : ℝ) ≤ 2 * L := by
    simp only [prepare, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith
  apply (hM (pack [table, input]) output _ _ L hL hinput hprepared
    (by push_cast; exact hcount') hbudget hw).mono
  dsimp only [L]
  push_cast
  rw [mul_pow, mul_assoc]

end OracleProgram
end SantaClaus
