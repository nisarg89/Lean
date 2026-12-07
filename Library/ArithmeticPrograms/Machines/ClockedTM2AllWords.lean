import ArithmeticPrograms.Machines.ClockedTM2Prefix
import ArithmeticPrograms.Machines.ClockedTM2SourceTrace
import Lax759944Proofs.RamToTM.PolynomialBounds

/-!
# Total finite polynomial time for clock-framed TM2 execution

The wrapper terminates on every word, including bad headers, bad payloads,
and nonterminating source behavior. On a valid frame it returns precisely the
source output when its supplied unary clock covers that source computation.
The polynomial clock producer can therefore totalize a typed computation
without deciding membership in its typed validity domain.

-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.ClockedTM2

open Turing Lax218471Proofs Polynomial
open FairDivision.Optimization.FiniteTM2

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]
  (computer : TM2ComputableAux A B)

local instance allWordsSourceStackFinite : Fintype computer.tm.K := computer.tm.kFin
local instance allWordsSourceLabelFinite : Fintype computer.tm.Λ := computer.tm.ΛFin
local instance allWordsSourceControlFinite : Fintype computer.tm.σ := computer.tm.σFin

def wrapperConstant : ℕ :=
  10 * (pushMass computer + Fintype.card (Stack computer) + 10)

def wrapperTime : Polynomial ℕ := C (wrapperConstant computer) * (X + 1)

private theorem sourceMass_init (payload : List A) :
    sourceMass computer
      (initList computer.tm (payload.map computer.inputAlphabet.symm)) =
      payload.length := by
  classical
  have hlength (k : computer.tm.K) :
      ((initList computer.tm (payload.map computer.inputAlphabet.symm)).stk k).length =
        if k = computer.tm.k₀ then payload.length else 0 := by
    by_cases hk : k = computer.tm.k₀
    · subst k
      simp [initList]
    · simp [initList, hk]
  unfold sourceMass
  simp_rw [hlength]
  simp

/-- Complete machine run on a valid unary-clock frame, whether or not the
source halts within the supplied clock. -/
theorem valid_frame_run (ticks : ℕ) (payload : List A) :
    ∃ steps ≤ wrapperConstant computer * ((frame ticks payload).length + 1),
      Runs (machine computer).step
        (initList (machine computer) (frame ticks payload))
        (haltList (machine computer)
          (result computer (frame ticks payload))) steps := by
  obtain ⟨scratch, hprefix⟩ := valid_prefix_run computer ticks payload
  let c := initList computer.tm (payload.map computer.inputAlphabet.symm)
  let z := bounded computer ticks c
  let used := usedTicks computer ticks c
  obtain ⟨hused, hsource, hstop⟩ := bounded_run computer ticks c
  obtain ⟨scratch', hguard⟩ := source_run computer scratch
    (List.replicate ticks ()) hsource (by simpa using hused)
  let rest := (List.replicate ticks ()).drop used
  have hrest : rest.length ≤ ticks := by
    simp [rest]
  have hmass : sourceMass computer z ≤
      payload.length + ticks * pushMass computer := by
    have hm := sourceMass_run computer hsource
    have hi := sourceMass_init computer payload
    have hmul := Nat.mul_le_mul_right (pushMass computer) hused
    dsimp [c, z, used] at *
    omega
  cases hhalt : z.l with
  | none =>
      obtain ⟨last, hlast, hfinish⟩ := success_run computer scratch' rest z hhalt
      refine ⟨ticks + 2 * payload.length + 3 + used + last, ?_, ?_⟩
      · simp only [frame, List.length_append, List.length_replicate,
          List.length_cons, List.length_map]
        dsimp [wrapperConstant, used] at *
        nlinarith
      · have hword : result computer (frame ticks payload) =
            (z.stk computer.tm.k₁).map computer.outputAlphabet := by
          simp [result, z, c, hhalt]
        rw [hword]
        simpa [c, z, used, rest, Nat.add_assoc] using
          hprefix.trans (hguard.trans hfinish)
  | some l =>
      obtain ⟨last, hlast, hfinish⟩ := timeout_run computer scratch' z
        (by simp [hhalt])
      have hclock : rest = [] := by
        have heq : used = ticks := by
          rcases hstop with hnone | heq
          · simp [z, hhalt] at hnone
          · exact heq
        simp [rest, heq]
      have hdrop : (List.replicate ticks ()).drop used = [] := hclock
      have hguard' : Runs (machine computer).step
          (sourceCfg computer scratch (List.replicate ticks ()) c)
          (sourceCfg computer scratch' [] z) used := by
        change Runs (machine computer).step
          (sourceCfg computer scratch (List.replicate ticks ()) c)
          (sourceCfg computer scratch' ((List.replicate ticks ()).drop used) z) used at hguard
        rw [hdrop] at hguard
        exact hguard
      refine ⟨ticks + 2 * payload.length + 3 + used + last, ?_, ?_⟩
      · simp only [frame, List.length_append, List.length_replicate,
          List.length_cons, List.length_map]
        dsimp [wrapperConstant, used] at *
        nlinarith
      · have hword : result computer (frame ticks payload) = [] := by
          simp [result, z, c, hhalt]
        rw [hword]
        simpa [c, z, used, Nat.add_assoc] using
          hprefix.trans (hguard'.trans hfinish)

private theorem parseAux_prefix (before ticks : ℕ) (tail : List (Bool ⊕ A)) :
    parseAux before (List.replicate ticks (.inl false) ++ tail) =
      parseAux (before + ticks) tail := by
  induction ticks generalizing before with
  | zero => simp
  | succ ticks ih =>
      simpa [List.replicate_succ, parseAux, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih (before + 1)

private theorem decodePayload_bad («prefix» : List A) (b : Bool)
    (tail : List (Bool ⊕ A)) :
    decodePayload («prefix».map Sum.inr ++ .inl b :: tail) = none := by
  induction «prefix» with
  | nil => rfl
  | cons a rest ih => simp [decodePayload, ih]

private theorem frame_of_parse_ne_none (word : List (Bool ⊕ A))
    (h : parse word ≠ none) : ∃ ticks payload, word = frame ticks payload := by
  rcases word_cases word with hframe | ⟨ticks, rfl⟩ |
    ⟨ticks, a, tail, rfl⟩ | ⟨ticks, «prefix», b, tail, rfl⟩
  · exact hframe
  · exfalso
    apply h
    simpa [parse, parseAux] using
      parseAux_prefix (A := A) 0 ticks []
  · exfalso
    apply h
    simp [parse, parseAux_prefix, parseAux]
  · exfalso
    apply h
    simp [parse, parseAux_prefix, parseAux, decodePayload_bad]

/-- No input validity hypothesis: this is a total finite-word computation. -/
theorem all_words_run (word : List (Bool ⊕ A)) :
    ∃ steps ≤ (wrapperTime computer).eval word.length,
      Runs (machine computer).step (initList (machine computer) word)
        (haltList (machine computer) (result computer word)) steps := by
  by_cases hbad : parse word = none
  · obtain ⟨steps, hsteps, hrun⟩ := malformed_run computer word hbad
    refine ⟨steps, ?_, ?_⟩
    · simp only [wrapperTime, eval_mul, eval_C, eval_add, eval_X, eval_one]
      unfold wrapperConstant
      nlinarith
    · simpa [result, hbad] using hrun
  · obtain ⟨ticks, payload, rfl⟩ := frame_of_parse_ne_none word hbad
    simpa [wrapperTime] using valid_frame_run computer ticks payload

/-- An actual total polynomial-time finite-alphabet machine, including the
private alphabet witnesses required by the upstream FP transfer theorem. -/
theorem framed_finitePolytime
    (hfinite : ∀ k, Fintype (computer.tm.Γ k)) :
    FinitePolytime (id : List (Bool ⊕ A) → List (Bool ⊕ A))
      (id : List B → List B) (result computer) := by
  refine ⟨{
    tm := machine computer
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := wrapperTime computer
    outputsFun := ?_
    workingAlphabetFinite := alphabetFinite computer hfinite }⟩
  intro word
  apply Classical.choice
  obtain ⟨steps, hsteps, hrun⟩ := all_words_run computer word
  refine ⟨⟨⟨steps, ?_⟩, hsteps⟩⟩
  change (fun c => c.bind (machine computer).step)^[steps]
      (some (initList (machine computer) (word.map id))) =
    some (haltList (machine computer) ((result computer word).map id))
  rw [List.map_id,List.map_id]
  exact hrun.iterate

end

/-- The majorant clock covers the actual typed computer's time polynomial.
Only its intended typed inputs appear in this agreement theorem. -/
theorem finiteComputer_frame_agreement
    {α β A B : Type} [Fintype A] [Fintype B]
    [Inhabited A] [Inhabited B]
    {ea : α → List A} {eb : β → List B} {f : α → β}
    (computer : FiniteComputer ea eb f) (a : α) :
    result computer.toTM2ComputableAux
      (frame ((Lax759944Proofs.RamToTM.polynomialSimpleMajorant
        computer.time).eval (ea a).length) (ea a)) = eb (f a) := by
  let ticks := (Lax759944Proofs.RamToTM.polynomialSimpleMajorant
    computer.time).eval (ea a).length
  have htime : computer.time.eval (ea a).length ≤ ticks :=
    Lax759944Proofs.RamToTM.polynomial_eval_le_simpleMajorant
      computer.time (ea a).length
  exact result_of_outputs computer.toTM2ComputableAux ticks (ea a) (eb (f a))
    { computer.outputsFun a with
      steps_le_m := (computer.outputsFun a).steps_le_m.trans htime }

end FairDivision.Optimization.ClockedTM2
