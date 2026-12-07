import ArithmeticPrograms.Machines.ClockedTM2PhaseTransfer
import ArithmeticPrograms.Machines.ClockedTM2Configurations

/-!
# Guarded source transitions and complete output exits

Each source transition consumes exactly one clock token. The original source
statement is embedded using the existing proved statement embedding. A source
halt copies its exact output; an exhausted clock skips that copy. Both exits
then use the complete private-stack cleanup proved separately.

-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.ClockedTM2

open Turing Lax218471Proofs

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]
  (computer : TM2ComputableAux A B)

local instance traceSourceStackFinite : Fintype computer.tm.K := computer.tm.kFin
local instance traceSourceLabelFinite : Fintype computer.tm.Λ := computer.tm.ΛFin
local instance traceSourceControlFinite : Fintype computer.tm.σ := computer.tm.σFin

private theorem pop_clock_lift (scratch : Scratch A B)
    (clock : List Unit) (c : computer.tm.Cfg) :
    Function.update
      (sourceCfg computer scratch (() :: clock) c).stk
      (.inr .clock) clock =
      (sourceCfg computer scratch clock c).stk := by
  classical
  have hin (clock' : List Unit) (k : computer.tm.K) :
      (sourceCfg computer scratch clock' c).stk (.inl k) =
        (c.stk k).map ((embedding computer).symbol k) :=
    (embedding computer).liftStacks_apply (auxData computer [] clock' []) c.stk k
  have hout (clock' : List Unit) (k : Aux) :
      (sourceCfg computer scratch clock' c).stk (.inr k) =
        auxData computer [] clock' [] (.inr k) :=
    (embedding computer).liftStacks_outside (auxData computer [] clock' []) c.stk
      (.inr k) (by intro j; simp [embedding])
  funext k
  cases k with
  | inl k =>
      calc
        Function.update (sourceCfg computer scratch (() :: clock) c).stk
            (.inr .clock) clock (.inl k) =
            (sourceCfg computer scratch (() :: clock) c).stk (.inl k) :=
          Function.update_of_ne
            (β := fun j : Stack computer => List (Alphabet computer j))
            (a := .inl k) (a' := .inr .clock) (by simp) clock
            (sourceCfg computer scratch (() :: clock) c).stk
        _ = (c.stk k).map ((embedding computer).symbol k) := hin _ k
        _ = (sourceCfg computer scratch clock c).stk (.inl k) := (hin _ k).symm
  | inr k =>
      by_cases hk : k = .clock
      · subst k
        calc
          Function.update (sourceCfg computer scratch (() :: clock) c).stk
              (.inr .clock) clock (.inr .clock) = clock :=
            Function.update_self _ _ _
          _ = (sourceCfg computer scratch clock c).stk (.inr .clock) :=
            (hout clock .clock).symm
      · have hne : (Sum.inr k : Stack computer) ≠ .inr .clock :=
          fun h => hk (Sum.inr.inj h)
        calc
          Function.update (sourceCfg computer scratch (() :: clock) c).stk
              (.inr .clock) clock (.inr k) =
              (sourceCfg computer scratch (() :: clock) c).stk (.inr k) :=
            Function.update_of_ne
              (β := fun j : Stack computer => List (Alphabet computer j))
              hne clock (sourceCfg computer scratch (() :: clock) c).stk
          _ = auxData computer [] (() :: clock) [] (.inr k) := hout _ k
          _ = auxData computer [] clock [] (.inr k) := by
            cases k <;> simp_all [auxData]
          _ = (sourceCfg computer scratch clock c).stk (.inr k) := (hout _ k).symm

/-- The same embedded source statement, with one consumed unary token. -/
theorem source_step (scratch : Scratch A B) (clock : List Unit)
    {c z : computer.tm.Cfg} (h : computer.tm.step c = some z) :
    (machine computer).step (sourceCfg computer scratch (() :: clock) c) =
      some (sourceCfg computer {scratch with found := true} clock z) := by
  classical
  cases c with
  | mk label state «stacks» =>
      cases label with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
          have hz : TM2.stepAux (computer.tm.m l) state «stacks» = z := by
            exact Option.some.inj h
          change some (TM2.stepAux (code computer (.source l))
            (state, scratch)
            ((embedding computer).liftStacks
              (auxData computer [] (() :: clock) []) «stacks»)) = _
          simp only [code, TM2.stepAux]
          have hclock : ((embedding computer).liftStacks
              (auxData computer [] (() :: clock) []) «stacks») (.inr .clock) =
              () :: clock := by
            simp [Embedding.liftStacks_outside, embedding, auxData]
          rw [hclock]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some,
            Bool.cond_true]
          have hu := pop_clock_lift computer scratch clock
            (⟨some l, state, «stacks»⟩ : computer.tm.Cfg)
          change Function.update
              ((embedding computer).liftStacks
                (auxData computer [] (() :: clock) []) «stacks»)
              (.inr .clock) clock =
            (embedding computer).liftStacks
              (auxData computer [] clock []) «stacks» at hu
          rw [hu]
          have hembedded := (embedding computer).stepAux (N := Labels computer)
            (Label.source : computer.tm.Λ → Labels computer)
            (some (.reverseOutput : Labels computer)) {scratch with found := true}
            (auxData computer [] clock []) (computer.tm.m l) state «stacks»
          rw [hz] at hembedded
          exact congrArg (fun d : Cfg computer => some d) hembedded

/-- A bounded source trace is simulated transition for transition. -/
theorem source_run (scratch : Scratch A B) (clock : List Unit)
    {c z : computer.tm.Cfg} {steps : ℕ}
    (h : Runs computer.tm.step c z steps) (henough : steps ≤ clock.length) :
    ∃ scratch' : Scratch A B,
      Runs (machine computer).step
        (sourceCfg computer scratch clock c)
        (sourceCfg computer scratch' (clock.drop steps) z) steps := by
  induction h generalizing scratch clock with
  | refl =>
      refine ⟨scratch, ?_⟩
      simpa only [List.drop_zero] using
        (Runs.refl (step := (machine computer).step)
          (sourceCfg computer scratch clock _))
  | @cons c u z steps hstep hrest ih =>
      cases clock with
      | nil => simp at henough
      | cons tick clock =>
          cases tick
          have hs := source_step computer scratch clock hstep
          obtain ⟨scratch', ht⟩ := ih {scratch with found := true} clock
            (by simpa using henough)
          refine ⟨scratch', ?_⟩
          simpa [List.drop_succ_cons] using Runs.cons hs ht

private theorem sourceCfg_privateMass (scratch : Scratch A B)
    (clock : List Unit) (c : computer.tm.Cfg) :
    privateMass computer (sourceCfg computer scratch clock c).stk =
      sourceMass computer c + clock.length := by
  classical
  have hin (k : computer.tm.K) :
      ((sourceCfg computer scratch clock c).stk (.inl k)).length =
        (c.stk k).length := by
    change ((embedding computer).liftStacks (auxData computer [] clock [])
      c.stk ((embedding computer).stack k)).length = _
    rw [Embedding.liftStacks_apply, List.length_map]
  have hout (k : Aux) :
      ((sourceCfg computer scratch clock c).stk (.inr k)).length =
        (auxData computer [] clock [] (.inr k)).length := by
    change ((embedding computer).liftStacks (auxData computer [] clock [])
      c.stk (.inr k)).length = _
    rw [Embedding.liftStacks_outside _ _ _ _ (by intro j; simp [embedding])]
  have haux : (∑ k : Aux,
      if Sum.inr k = (Sum.inr Aux.output : Stack computer) then 0 else
        (auxData computer [] clock [] (.inr k)).length) = clock.length := by
    have hu : (Finset.univ : Finset Aux) =
        {.input, .clock, .reverseInput, .reverseOutput, .output} := by
      ext k
      cases k <;> simp
    rw [hu]
    simp [auxData]
  unfold privateMass
  rw [Fintype.sum_sum_type]
  simp only [reduceCtorEq, ite_false, hin, hout]
  rw [haux]
  rfl

private theorem sourceCfg_output_empty (scratch : Scratch A B)
    (clock : List Unit) (c : computer.tm.Cfg) :
    (sourceCfg computer scratch clock c).stk (.inr .output) = [] := by
  simp [sourceCfg, Embedding.cfg, Embedding.liftStacks_outside, embedding, auxData]

private theorem privateMass_public_update (s : StackData computer) (word : List B) :
    privateMass computer (Function.update s (.inr .output) word) =
      privateMass computer s := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hout : k = .inr .output
  · simp [hout]
  · simp [hout]

/-- Exhausted clocks return an empty word and clear every source stack. -/
theorem timeout_run (scratch : Scratch A B) (c : computer.tm.Cfg)
    (hactive : c.l ≠ none) :
    ∃ steps ≤ sourceMass computer c + Fintype.card (Stack computer) + 2,
      Runs (machine computer).step (sourceCfg computer scratch [] c)
        (haltList (machine computer) []) steps := by
  classical
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hactive
  let v : Control computer := (c.var, {scratch with found := false})
  let s := (sourceCfg computer scratch [] c).stk
  have hstep : (machine computer).step (sourceCfg computer scratch [] c) =
      some (⟨some (cleanupStart computer), v, s⟩ : Cfg computer) := by
    simp [FinTM2.step, machine, TM2.step, TM2.stepAux,
      sourceCfg, Embedding.cfg, code, embedding, hl,
      Embedding.liftStacks_outside, auxData, v, s]
  obtain ⟨steps, hsteps, hrun⟩ := cleanup_run computer v s
  have hmass := sourceCfg_privateMass computer scratch [] c
  have hout := sourceCfg_output_empty computer scratch [] c
  refine ⟨steps + 1, by dsimp [s] at hsteps; simp at hmass; omega, ?_⟩
  simpa [s, hout] using Runs.cons hstep hrun

/-- Successful output transfer followed by cleanup. The source need only
have halted; its other stacks and finite control may still be arbitrary. -/
theorem success_run (scratch : Scratch A B) (clock : List Unit)
    (c : computer.tm.Cfg) (hhalt : c.l = none) :
    ∃ steps ≤ 3 * sourceMass computer c + clock.length +
        Fintype.card (Stack computer) + 3,
      Runs (machine computer).step (sourceCfg computer scratch clock c)
        (haltList (machine computer)
          ((c.stk computer.tm.k₁).map computer.outputAlphabet)) steps := by
  classical
  let original := sourceCfg computer scratch clock c
  let data := original.stk
  let saved := ((registerB computer) original.var).1
  let head := ((registerB computer) original.var).2
  let output := (c.stk computer.tm.k₁).map computer.outputAlphabet
  let sourceCleared := Function.update data (.inl computer.tm.k₁) []
  have hsource : data (.inl computer.tm.k₁) = c.stk computer.tm.k₁ := by
    change (embedding computer).liftStacks (auxData computer [] clock []) c.stk
      ((embedding computer).stack computer.tm.k₁) = c.stk computer.tm.k₁
    rw [Embedding.liftStacks_apply]
    simp [embedding, List.map_id']
  have haux (k : Aux) : data (.inr k) = auxData computer [] clock [] (.inr k) := by
    exact (embedding computer).liftStacks_outside
      (auxData computer [] clock []) c.stk (.inr k)
      (by intro j; simp [embedding])
  have hfirst := reverse_output_run computer data saved head
    (c.stk computer.tm.k₁) []
  have hstart : Transfer.cfg (J := Stack computer) (Δ := Alphabet computer)
      (L := Labels computer) (registerB computer) (.inl computer.tm.k₁)
      (.inr .reverseOutput) data (some .reverseOutput) saved head
      (c.stk computer.tm.k₁) [] = original := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · simp [Transfer.cfg, original, sourceCfg, Embedding.cfg, hhalt]
    · change (registerB computer).symm
        (((registerB computer) original.var).1,
          ((registerB computer) original.var).2) = original.var
      exact (registerB computer).symm_apply_apply original.var
    · funext k
      by_cases hs : k = .inl computer.tm.k₁
      · subst k
        simpa [Transfer.cfg, Transfer.data] using hsource.symm
      · by_cases hr : k = .inr .reverseOutput
        · subst k
          change [] = data (.inr .reverseOutput)
          exact (haux .reverseOutput).symm
        · simp [Transfer.cfg, Transfer.data, hs, hr, data]
  have hsecond := restore_output_run computer sourceCleared saved none
    output.reverse []
  have hmiddle :
      Transfer.cfg (J := Stack computer) (Δ := Alphabet computer)
        (L := Labels computer) (registerB computer) (.inl computer.tm.k₁)
        (.inr .reverseOutput) data (some .restoreOutput) saved none []
        ((c.stk computer.tm.k₁).map computer.outputAlphabet).reverse =
      Transfer.cfg (J := Stack computer) (Δ := Alphabet computer)
        (L := Labels computer) (registerB computer) (.inr .reverseOutput)
        (.inr .output) sourceCleared (some .restoreOutput)
        saved none output.reverse [] := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k with
      | inl k => by_cases hk : k = computer.tm.k₁ <;>
          simp [Transfer.cfg, Transfer.data, sourceCleared, hk]
      | inr k => cases k <;>
          simp [Transfer.cfg, Transfer.data, sourceCleared, output,
            haux, auxData]
  let v := (registerB computer).symm (saved, none)
  let finalData := Function.update sourceCleared (.inr .output) output
  have hfinish :
      Transfer.cfg (J := Stack computer) (Δ := Alphabet computer)
        (L := Labels computer) (registerB computer) (.inr .reverseOutput)
        (.inr .output) sourceCleared (some (cleanupStart computer))
        saved none [] (output.reverse.reverse ++ []) =
      (⟨some (cleanupStart computer), v, finalData⟩ : Cfg computer) := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      by_cases hr : k = .inr .reverseOutput
      · subst k
        simp [Transfer.cfg, Transfer.data, finalData, sourceCleared,
          haux, auxData]
      · by_cases hout : k = .inr .output
        · subst k
          simp [Transfer.cfg, Transfer.data, finalData]
        · simp [Transfer.cfg, Transfer.data, finalData, hr, hout]
  -- The reused transfer theorem retains its literal append to the empty
  -- destination; normalize that identity before matching the middle frame.
  simp only [List.append_nil] at hfirst
  rw [hstart, hmiddle] at hfirst
  rw [hfinish] at hsecond
  obtain ⟨steps, hsteps, hclean⟩ := cleanup_run computer v finalData
  have hmass0 := sourceCfg_privateMass computer scratch clock c
  have hmass1 := privateMass_clear_add computer data
    (.inl computer.tm.k₁) (by simp)
  have hmass2 := privateMass_public_update computer sourceCleared output
  have hfinalMass : privateMass computer finalData ≤
      sourceMass computer c + clock.length := by
    change privateMass computer sourceCleared +
      (data (.inl computer.tm.k₁)).length = privateMass computer data at hmass1
    rw [hsource] at hmass1
    change privateMass computer finalData = privateMass computer sourceCleared at hmass2
    change privateMass computer data = sourceMass computer c + clock.length at hmass0
    omega
  have hlen : (c.stk computer.tm.k₁).length ≤ sourceMass computer c := by
    change (c.stk computer.tm.k₁).length ≤ ∑ k : computer.tm.K, (c.stk k).length
    exact Finset.single_le_sum (fun k _ => Nat.zero_le ((c.stk k).length))
      (Finset.mem_univ computer.tm.k₁)
  have hout : finalData (.inr .output) = output := by simp [finalData]
  refine ⟨(c.stk computer.tm.k₁).length + 1 +
      (output.reverse.length + 1) + steps, ?_, ?_⟩
  · have hOutputLength : output.reverse.length = (c.stk computer.tm.k₁).length := by
      simp only [output, List.length_reverse, List.length_map]
    rw [hOutputLength]
    omega
  · simpa [original, hout, Nat.add_assoc] using
      hfirst.trans (hsecond.trans hclean)

end

end FairDivision.Optimization.ClockedTM2
