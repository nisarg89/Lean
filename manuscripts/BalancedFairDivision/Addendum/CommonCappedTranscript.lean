import BalancedFairDivision.Addendum.CommonQueryLower
import BalancedFairDivision.Addendum.HeterogeneousCoverageLower

namespace FairDivision.BF.Addendum.CommonCappedTranscript

open HeterogeneousCoverage

abbrev BooleanOracle (n m : ℕ) := Fin n → Finset (Fin m) → Bool

def asReal {n m : ℕ} (oracle : BooleanOracle n m) : Valuation n m :=
  fun agent items => if oracle agent items then 1 else 0

def transcript {n m : ℕ} {Output : Type} (oracle : BooleanOracle n m) :
    (budget : ℕ) → HeterogeneousCoverage.ValueProgram n m Output → Fin budget → Bool
  | 0, _ => fun index => index.elim0
  | _ + 1, .done _ => fun _ => false
  | budget + 1, .ask agent items next =>
    Fin.cons (oracle agent items) (transcript oracle budget (next (asReal oracle agent items)))

def replay {n m : ℕ} {Output : Type} (fallback : Output) :
    (budget : ℕ) → HeterogeneousCoverage.ValueProgram n m Output → (Fin budget → Bool) → Output
  | _, .done output, _ => output
  | 0, .ask _ _ _, _ => fallback
  | budget + 1, .ask _ _ next, bits =>
    replay fallback budget (next (if bits 0 then 1 else 0)) fun index => bits index.succ

theorem replay_transcript {n m budget : ℕ} {Output : Type} (fallback : Output)
    (oracle : BooleanOracle n m) (program : HeterogeneousCoverage.ValueProgram n m Output)
    (capped : (program.run (asReal oracle)).2.length ≤ budget) :
    replay fallback budget program (transcript oracle budget program) =
      (program.run (asReal oracle)).1 := by
  induction budget generalizing program with
  | zero =>
    cases program with
    | done output => rfl
    | ask agent items next => simp [HeterogeneousCoverage.ValueProgram.run] at capped
  | succ budget ih =>
    cases program with
    | done output => rfl
    | ask agent items next =>
      simp only [HeterogeneousCoverage.ValueProgram.run, List.length_cons, Nat.succ_le_succ_iff]
        at capped
      simpa only [replay, transcript, Fin.cons_zero, Fin.cons_succ, asReal,
        HeterogeneousCoverage.ValueProgram.run] using ih (next (asReal oracle agent items)) capped

open scoped Classical in
theorem card_capped_successes_le {n m budget bound : ℕ} {Input : Type*} {Output : Type}
    (inputs : Finset Input) (fallback : Output) (oracle : Input → BooleanOracle n m)
    (program : HeterogeneousCoverage.ValueProgram n m Output)
    (correct : Input → Output → Prop)
    (capped : ∀ input ∈ inputs, (program.run (asReal (oracle input))).2.length ≤ budget)
    (perOutput : ∀ result, (inputs.filter fun input => correct input result).card ≤ bound) :
    (inputs.filter fun input => correct input (program.run (asReal (oracle input))).1).card ≤
      2 ^ budget * bound := by
  classical
  let bits := fun input => transcript (oracle input) budget program
  let result := replay fallback budget program
  have same : (inputs.filter fun input => correct input (program.run (asReal (oracle input))).1) =
      (inputs.filter fun input => correct input (result (bits input))) := by
    ext input
    simp only [Finset.mem_filter]
    exact and_congr_right fun hin => by
      dsimp only [result, bits]
      rw [replay_transcript fallback _ _ (capped input hin)]
  rw [same]
  exact card_successes_le_two_pow_mul inputs bits result correct perOutput


end FairDivision.BF.Addendum.CommonCappedTranscript
