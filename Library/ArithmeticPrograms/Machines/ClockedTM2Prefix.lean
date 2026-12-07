import ArithmeticPrograms.Machines.ClockedTM2WordCases
import ArithmeticPrograms.Machines.ClockedTM2PhaseTransfer
import ArithmeticPrograms.Machines.ClockedTM2Configurations

/-!
# Full valid and malformed prefix traces for the clock wrapper

Every input either is a unary-clock frame, ends before its delimiter, has
an input symbol inside the header, or has a header marker inside the payload.
All four cases have explicit counted traces. Malformed cases enter the same
proved cleanup routine and return the empty public output.

-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.ClockedTM2

open Turing Lax218471Proofs

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]
  (computer : TM2ComputableAux A B)

local instance prefixSourceStackFinite : Fintype computer.tm.K := computer.tm.kFin
local instance prefixSourceLabelFinite : Fintype computer.tm.Λ := computer.tm.ΛFin
local instance prefixSourceControlFinite : Fintype computer.tm.σ := computer.tm.σFin

private theorem aux_sum (f : Aux → ℕ) :
    ∑ k : Aux, f k = f .input + f .clock + f .reverseInput +
      f .reverseOutput + f .output := by
  classical
  have hu : (Finset.univ : Finset Aux) =
      {.input, .clock, .reverseInput, .reverseOutput, .output} := by
    ext k
    cases k <;> simp
  rw [hu]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem auxData_privateMass (input : List (Bool ⊕ A))
    (clock : List Unit) (reversed : List A) :
    privateMass computer (auxData computer input clock reversed) =
      input.length + clock.length + reversed.length := by
  classical
  unfold privateMass
  rw [Fintype.sum_sum_type]
  simp only [auxData, Sum.inl.injEq, reduceCtorEq, if_false, List.length_nil,
    Finset.sum_const_zero, zero_add]
  rw [aux_sum]
  simp [auxData, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem auxData_update_input (input rest : List (Bool ⊕ A))
    (clock : List Unit) (reversed : List A) :
    Function.update (auxData computer input clock reversed) (.inr .input) rest =
      auxData computer rest clock reversed := by
  classical
  funext k
  cases k with
  | inl k => simp [auxData]
  | inr k => cases k <;> simp [auxData]

private theorem auxData_update_clock (input : List (Bool ⊕ A))
    (clock rest : List Unit) (reversed : List A) :
    Function.update (auxData computer input clock reversed) (.inr .clock) rest =
      auxData computer input rest reversed := by
  classical
  funext k
  cases k with
  | inl k => simp [auxData]
  | inr k => cases k <;> simp [auxData]

private theorem auxData_update_reverseInput (input : List (Bool ⊕ A))
    (clock : List Unit) (reversed rest : List A) :
    Function.update (auxData computer input clock reversed) (.inr .reverseInput) rest =
      auxData computer input clock rest := by
  classical
  funext k
  cases k with
  | inl k => simp [auxData]
  | inr k => cases k <;> simp [auxData]

/-- Consume only the initial clock tokens; no source instruction executes. -/
theorem header_prefix_run (ticks : ℕ) (tail : List (Bool ⊕ A))
    (clock : List Unit) (v : Control computer) :
    ∃ v' : Control computer, v'.1 = v.1 ∧
      Runs (machine computer).step
        (phaseCfg computer .header v
          (List.replicate ticks (.inl false) ++ tail) clock [])
        (phaseCfg computer .header v' tail
          (List.replicate ticks () ++ clock) []) ticks := by
  induction ticks generalizing clock v with
  | zero =>
      refine ⟨v, rfl, ?_⟩
      simpa using (Runs.refl (phaseCfg computer .header v tail clock []))
  | succ ticks ih =>
      let v₁ : Control computer := (v.1, {v.2 with inputHead := some (.inl false)})
      have hstep : (machine computer).step
          (phaseCfg computer .header v
            (List.replicate (ticks + 1) (.inl false) ++ tail) clock []) =
          some (phaseCfg computer .header v₁
            (List.replicate ticks (.inl false) ++ tail) (() :: clock) []) := by
        simp [FinTM2.step, machine, TM2.step, TM2.stepAux, code,
          phaseCfg, v₁, List.replicate_succ, auxData_update_input,
          auxData_update_clock, auxData]
      obtain ⟨v₂, hv₂, hrest⟩ := ih (() :: clock) v₁
      refine ⟨v₂, hv₂.trans rfl, ?_⟩
      have hclock : List.replicate ticks () ++ (() :: clock) =
          List.replicate (ticks + 1) () ++ clock := by
        simp only [List.replicate_succ', List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hclock] at hrest
      exact Runs.cons hstep hrest

/-- Consume a valid payload prefix into the reverse-input stack. -/
theorem payload_prefix_run («prefix» : List A) (tail : List (Bool ⊕ A))
    (clock : List Unit) (reversed : List A) (v : Control computer) :
    ∃ v' : Control computer, v'.1 = v.1 ∧
      Runs (machine computer).step
        (phaseCfg computer .payload v
          («prefix».map Sum.inr ++ tail) clock reversed)
        (phaseCfg computer .payload v' tail clock
          («prefix».reverse ++ reversed)) «prefix».length := by
  induction «prefix» generalizing reversed v with
  | nil =>
      refine ⟨v, rfl, ?_⟩
      simpa using (Runs.refl (phaseCfg computer .payload v tail clock reversed))
  | cons a rest ih =>
      let v₁ : Control computer := (v.1, {v.2 with inputHead := some (.inr a)})
      have hstep : (machine computer).step
          (phaseCfg computer .payload v
            ((a :: rest).map Sum.inr ++ tail) clock reversed) =
          some (phaseCfg computer .payload v₁
            (rest.map Sum.inr ++ tail) clock (a :: reversed)) := by
        simp [FinTM2.step, machine, TM2.step, TM2.stepAux, code,
          phaseCfg, v₁, auxData_update_input,
          auxData_update_reverseInput, auxData]
      obtain ⟨v₂, hv₂, hrest⟩ := ih (a :: reversed) v₁
      refine ⟨v₂, hv₂.trans rfl, ?_⟩
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using
        Runs.cons hstep hrest

private theorem delimiter_step (v : Control computer)
    (tail : List (Bool ⊕ A)) (clock : List Unit) :
    (machine computer).step
      (phaseCfg computer .header v (.inl true :: tail) clock []) =
      some (phaseCfg computer .payload
        (v.1, {v.2 with inputHead := some (.inl true)}) tail clock []) := by
  simp [FinTM2.step, machine, TM2.step, TM2.stepAux,
    code, phaseCfg, auxData_update_input, auxData]

/-- Exact initialization of the source machine after one canonical frame.
The source state and every source stack are genuine `initList` data. -/
theorem valid_prefix_run (ticks : ℕ) (payload : List A) :
    ∃ scratch : Scratch A B,
      Runs (machine computer).step
        (initList (machine computer) (frame ticks payload))
        (sourceCfg computer scratch (List.replicate ticks ())
          (initList computer.tm (payload.map computer.inputAlphabet.symm)))
        (ticks + 2 * payload.length + 3) := by
  classical
  have hinit : initList (machine computer) (frame ticks payload) =
      phaseCfg computer .header (initialControl computer)
        (List.replicate ticks (.inl false) ++ .inl true :: payload.map Sum.inr)
        [] [] := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k with
      | inl k => simp [initList, machine, phaseCfg, auxData]
      | inr k => cases k <;> simp [initList, machine, phaseCfg, auxData, frame]
  obtain ⟨v₁, hv₁, hhead⟩ := header_prefix_run computer ticks
    (.inl true :: payload.map Sum.inr) [] (initialControl computer)
  let v₂ : Control computer := (v₁.1, {v₁.2 with inputHead := some (.inl true)})
  have hdel := Runs.one (delimiter_step computer v₁
    (payload.map Sum.inr) (List.replicate ticks ()))
  obtain ⟨v₃, hv₃, hcopy⟩ := payload_prefix_run computer payload []
    (List.replicate ticks ()) [] v₂
  let v₄ : Control computer := (v₃.1, {v₃.2 with inputHead := none})
  have hempty : (machine computer).step
      (phaseCfg computer .payload v₃ [] (List.replicate ticks ()) payload.reverse) =
      some (phaseCfg computer .restoreInput v₄ []
        (List.replicate ticks ()) payload.reverse) := by
    simp [FinTM2.step, machine, TM2.step, TM2.stepAux,
      code, phaseCfg, auxData_update_input, auxData, v₄]
  let saved := ((registerA computer) v₄).1
  have hrestore := restore_input_run computer
    (auxData computer [] (List.replicate ticks ()) []) saved
    ((registerA computer) v₄).2 payload.reverse []
  let v₅ := (registerA computer).symm (saved, none)
  have hv₅ : v₅.1 = computer.tm.initialState := by
    change v₃.1 = computer.tm.initialState
    exact hv₃.trans hv₁
  have hrestore_start :
      Transfer.cfg (registerA computer) (.inr .reverseInput)
        (.inl computer.tm.k₀)
        (auxData computer [] (List.replicate ticks ()) [])
        (some .restoreInput) saved ((registerA computer) v₄).2
        payload.reverse [] =
      phaseCfg computer .restoreInput v₄ []
        (List.replicate ticks ()) payload.reverse := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · change (registerA computer).symm
        (((registerA computer) v₄).1, ((registerA computer) v₄).2) = v₄
      exact (registerA computer).symm_apply_apply v₄
    · funext k
      cases k with
      | inl k => by_cases hk : k = computer.tm.k₀ <;>
          simp [Transfer.cfg, Transfer.data, phaseCfg, auxData, hk]
      | inr k => cases k <;>
          simp [Transfer.cfg, Transfer.data, phaseCfg, auxData]
  have hrestore_end :
      Transfer.cfg (registerA computer) (.inr .reverseInput)
        (.inl computer.tm.k₀)
        (auxData computer [] (List.replicate ticks ()) [])
        (some (.source computer.tm.main)) saved none []
        ((payload.reverse.map computer.inputAlphabet.symm).reverse ++ []) =
      sourceCfg computer v₅.2 (List.replicate ticks ())
        (initList computer.tm (payload.map computer.inputAlphabet.symm)) := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · change v₅ = (computer.tm.initialState, v₅.2)
      exact Prod.ext hv₅ rfl
    · change Transfer.data
        (auxData computer [] (List.replicate ticks ()) [])
        (.inr .reverseInput) (.inl computer.tm.k₀) []
        ((payload.reverse.map computer.inputAlphabet.symm).reverse ++ []) =
          (embedding computer).liftStacks
            (auxData computer [] (List.replicate ticks ()) [])
            (initList computer.tm (payload.map computer.inputAlphabet.symm)).stk
      symm
      apply (embedding computer).liftStacks_eq
      · intro k
        by_cases hk : k = computer.tm.k₀
        · subst k
          simp [embedding, initList, Transfer.data, auxData,
            List.map_reverse, Function.comp_def]
        · simp [embedding, initList, Transfer.data, hk, auxData]
      · intro k hk
        cases k with
        | inl k => exact False.elim (hk k rfl)
        | inr k => cases k <;>
            simp [Transfer.cfg, Transfer.data, auxData]
  rw [hrestore_start, hrestore_end] at hrestore
  simp only [List.append_nil] at hhead hcopy
  refine ⟨v₅.2, ?_⟩
  rw [hinit]
  simpa [v₂, List.append_nil, List.reverse_reverse,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, two_mul] using
    hhead.trans (hdel.trans (hcopy.trans ((Runs.one hempty).trans hrestore)))

/-- Every malformed clock word has a complete clean empty-output run in a
linear number of transitions, including the partially copied payload case. -/
theorem malformed_run (word : List (Bool ⊕ A)) (hbad : parse word = none) :
    ∃ steps ≤ 3 * word.length + Fintype.card (Stack computer) + 4,
      Runs (machine computer).step (initList (machine computer) word)
        (haltList (machine computer) []) steps := by
  classical
  have hinit (xs : List (Bool ⊕ A)) :
      initList (machine computer) xs =
        phaseCfg computer .header (initialControl computer) xs [] [] := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k with
      | inl k => simp [initList, machine, phaseCfg, auxData]
      | inr k => cases k <;> simp [initList, machine, phaseCfg, auxData]
  rcases word_cases word with ⟨ticks, payload, rfl⟩ |
    ⟨ticks, rfl⟩ | ⟨ticks, a, tail, rfl⟩ |
    ⟨ticks, «prefix», b, tail, rfl⟩
  · simp at hbad
  · obtain ⟨v, hv, hhead⟩ := header_prefix_run computer ticks [] []
      (initialControl computer)
    simp only [List.append_nil] at hhead
    let v' : Control computer := (v.1, {v.2 with inputHead := none})
    have hreject : (machine computer).step
        (phaseCfg computer .header v [] (List.replicate ticks ()) []) =
        some (phaseCfg computer (cleanupStart computer) v' []
          (List.replicate ticks ()) []) := by
      simp [FinTM2.step, machine, TM2.step, TM2.stepAux,
        code, phaseCfg, auxData_update_input, auxData, v']
    obtain ⟨t, ht, hclean⟩ := cleanup_run computer v'
      (auxData computer [] (List.replicate ticks ()) [])
    have hmass := auxData_privateMass computer [] (List.replicate ticks ()) []
    simp only [List.length_nil, List.length_replicate,
      Nat.zero_add, Nat.add_zero] at hmass
    rw [hmass] at ht
    refine ⟨ticks + 1 + t, ?_, ?_⟩
    · simp only [List.length_replicate]
      omega
    · rw [hinit]
      simpa only [auxData, Nat.add_assoc] using
        hhead.trans ((Runs.one hreject).trans hclean)
  · obtain ⟨v, hv, hhead⟩ := header_prefix_run computer ticks (.inr a :: tail)
      [] (initialControl computer)
    simp only [List.append_nil] at hhead
    let v' : Control computer := (v.1, {v.2 with inputHead := some (.inr a)})
    have hreject : (machine computer).step
        (phaseCfg computer .header v (.inr a :: tail) (List.replicate ticks ()) []) =
        some (phaseCfg computer (cleanupStart computer) v' tail
          (List.replicate ticks ()) []) := by
      simp [FinTM2.step, machine, TM2.step, TM2.stepAux,
        code, phaseCfg, auxData_update_input, auxData, v']
    obtain ⟨t, ht, hclean⟩ := cleanup_run computer v'
      (auxData computer tail (List.replicate ticks ()) [])
    have hmass := auxData_privateMass computer tail (List.replicate ticks ()) []
    simp only [List.length_nil, List.length_replicate,
      Nat.zero_add, Nat.add_zero] at hmass
    rw [hmass] at ht
    refine ⟨ticks + 1 + t, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    · rw [hinit]
      simpa only [auxData, Nat.add_assoc] using
        hhead.trans ((Runs.one hreject).trans hclean)
  · obtain ⟨v₁, hv₁, hhead⟩ := header_prefix_run computer ticks
      (.inl true :: («prefix».map Sum.inr ++ .inl b :: tail)) []
      (initialControl computer)
    simp only [List.append_nil] at hhead
    let v₂ : Control computer := (v₁.1, {v₁.2 with inputHead := some (.inl true)})
    have hdel := Runs.one (delimiter_step computer v₁
      («prefix».map Sum.inr ++ .inl b :: tail) (List.replicate ticks ()))
    obtain ⟨v₃, hv₃, hcopy⟩ := payload_prefix_run computer «prefix» (.inl b :: tail)
      (List.replicate ticks ()) [] v₂
    simp only [List.append_nil] at hcopy
    let v₄ : Control computer := (v₃.1, {v₃.2 with inputHead := some (.inl b)})
    have hreject : (machine computer).step
        (phaseCfg computer .payload v₃ (.inl b :: tail)
          (List.replicate ticks ()) «prefix».reverse) =
        some (phaseCfg computer (cleanupStart computer) v₄ tail
          (List.replicate ticks ()) «prefix».reverse) := by
      simp [FinTM2.step, machine, TM2.step, TM2.stepAux,
        code, phaseCfg, auxData_update_input, auxData, v₄]
    obtain ⟨t, ht, hclean⟩ := cleanup_run computer v₄
      (auxData computer tail (List.replicate ticks ()) «prefix».reverse)
    have hmass := auxData_privateMass computer tail
      (List.replicate ticks ()) «prefix».reverse
    simp only [List.length_replicate, List.length_reverse] at hmass
    rw [hmass] at ht
    refine ⟨ticks + 1 + «prefix».length + 1 + t, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate,
        List.length_cons, List.length_map]
      omega
    · rw [hinit]
      simpa only [auxData, Nat.add_assoc] using
        hhead.trans (hdel.trans (hcopy.trans ((Runs.one hreject).trans hclean)))

end

end FairDivision.Optimization.ClockedTM2
