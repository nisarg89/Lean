import BalancedFairDivision.Addendum.CakeLowerFixedCopiesLimit
import BalancedFairDivision.Addendum.CakeLowerInitialState
import BalancedFairDivision.Addendum.CakeLowerResponseAssembly
import BalancedFairDivision.Addendum.CakeQueryLowerHeadlineStatement

/-! The actual sixteen-agent response policy has a single realizing profile on
any infinite branch. The remaining lower-bound input is rejection at a halt. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerCombinedLimit

open CakeQueryModel CakeAdversaryAssembly CakeRigidMeasureLedger
open CakeLowerReplyBridge (Stage rigidHistory profile16)
open CakeLowerResponseAssembly CakeLowerFixedCopiesLimit
open FairDivision.Cake.CumulativeLimits (SlopeBounds)

private theorem Stage.slopeBounds {stage : Stage} {lower upper : ℝ}
    (strict : stage.strict lower upper) (row : Row) : SlopeBounds lower upper (stage.cdf row) := by
  intro left right ordered
  rcases lt_or_eq_of_le ordered with lt | rfl
  · exact ⟨(strict row left right lt).2.1.le, (strict row left right lt).2.2.le⟩
  · simp

/-- Every active ledger of the actual combined response script is realized by
the same profile. No profile or persistence assumption is required from the caller. -/
theorem scriptRealized {Output : Type*} {fixed : FixedCopies} {lower upper : ℝ}
    (hlo : 0 < lower) (hhi : lower < upper) (protocol : Protocol (Fin 16) Output)
    (acceptable : Profile (Fin 16) → Output → Prop) (start : State fixed lower upper [])
    (rejects : ∀ {h} (state : State fixed lower upper h) (output : Output),
      protocol h = .inr output → ∃ profile, state.realizes profile ∧ ¬ acceptable profile output)
    (live : ∀ step, ∃ history,
      protocol.run (ledgerAdversary hlo hhi protocol acceptable start rejects).script step =
        .inl history) :
    ∃ profile, (ledgerAdversary hlo hhi protocol acceptable start rejects).RealizesRun profile := by
  classical
  let adv := ledgerAdversary hlo hhi protocol acceptable start rejects
  change ∃ profile, adv.RealizesRun profile
  change ∀ step, ∃ history, protocol.run adv.script step = .inl history at live
  choose history active using live
  have foundState (step : ℕ) : ∃ state : State fixed lower upper (history step),
      adv.ledgerAt (history step) = some state := adv.ledgerAt_of_run (active step)
  choose state found using foundState
  have successor (step : ℕ) : ∃ query : Query (Fin 16),
      history (step + 1) = ⟨query, adv.script (history step) query⟩ :: history step := by
    have next := active (step + 1)
    cases issued : protocol (history step) with
    | inr output => simp [Protocol.run, active step, Protocol.advance, issued] at next
    | inl query =>
      exact ⟨query, by simpa [Protocol.run, active step, Protocol.advance, issued] using next.symm⟩
  have persists (step : ℕ) (row : Row) (point : Point) (value : ℝ)
      (member : (state step).ledger.recorded row point value) :
      (state (step + 1)).ledger.recorded row point value := by
    obtain ⟨query, next⟩ := successor step
    have transfer : ∀ s : State fixed lower upper (history (step + 1)),
        adv.ledgerAt (history (step + 1)) = some s → s.ledger.recorded row point value := by
      rw [next]
      intro s hs
      exact (ledgerAt_cons_mono hlo hhi start rejects (found step) hs).2 row point value member
    exact transfer _ (found (step + 1))
  let stage (step : ℕ) := (state step).ledger.stage
  obtain ⟨cumulative, hc, hm, hn, _, kept, _⟩ := exists_fixed_profile_of_tracked_histories fixed
    hlo (hlo.trans hhi).le (fun step => (stage step).cdf) (fun step => (stage step).continuous)
    (fun step => (stage step).monotone) (fun step => (stage step).normalized)
    (fun step => Stage.slopeBounds (state step).ledger.strict)
    (fun step => rigidHistory (history step)) (fun step => (state step).ledger.recorded)
    (fun step => (state step).ledger.agrees) persists (fun step => (state step).ledger.tracked)
    (fun step => (state step).ledger.legal)
  let limit : Stage := ⟨cumulative, hc, hm, hn⟩
  refine ⟨profile16 (limit.profile fixed), ?_⟩
  intro step h hh
  have same := Sum.inl.inj ((active step).symm.trans hh)
  subst h
  exact ⟨state step, found step, (State.realizes_iff _ _).2 ⟨limit, kept step, rfl⟩⟩

open CakeLowerInitialState CakeQueryLowerHeadline

noncomputable def initialState {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16) :
    State (fixedCopies hε hsmall) (1 - 1 / 100) (1 + 1 / 100) [] :=
  ⟨initialLedger hε hsmall, initialHiddenState hε hsmall⟩

/-- For the manuscript's initial state and the actual Eval/Cut policy, the
only remaining input is transcript-compatible rejection at a halted state. -/
theorem not_terminating_correct_of_rejects {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16)
    (protocol : Protocol (Fin 16) (Division 16))
    (rejects : ∀ {h} (state : State (fixedCopies hε hsmall) (1 - 1 / 100) (1 + 1 / 100) h)
      (output : Division 16), protocol h = .inr output →
      ∃ profile, state.realizes profile ∧ ¬ Acceptable ε profile output) :
    ¬ (protocol.Terminates ∧ ∀ profile oracle, oracle.Valid profile →
      ∀ step output, protocol.HaltsAt oracle step output → Acceptable ε profile output) := by
  have hlo : (0 : ℝ) < 1 - 1 / 100 := by norm_num
  have hhi : (1 - 1 / 100 : ℝ) < 1 + 1 / 100 := by norm_num
  let start := initialState hε hsmall
  exact not_terminating_correct_of_ledgerAdversary
    (ledgerAdversary hlo hhi protocol (Acceptable ε) start rejects)
    (scriptRealized hlo hhi protocol (Acceptable ε) start rejects)


end FairDivision.BF.Addendum.CakeLowerCombinedLimit
