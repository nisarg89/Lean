import BalancedFairDivision.Addendum.CakeRWUniformFull

/-!
# Labeled output for the identical-valuation RW protocol

`fullProtocol` already specifies every query but erases ownership at termination.
The refinement preserves its queries and recovers labels from the same grid replies
used to select the cut plan. `eval_phase` and `fullProtocol_run_cut` identify the grid
vector and show that the cut phase preserves its transcript suffix. The existing
uniform cut theorem supplies the labeled-slot correctness bounds; conversion to the
headline's geometric model is separate.
-/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.CakeRWUpperOutput

open FairDivision.BF.Addendum.CakeQueryModel
open FairDivision.BF.Addendum.CakeGridQueryAssembly
open FairDivision.BF.Addendum.CakeQueryUpper
open BalancedFairDivision.Addendum.CakeRWUniformPlan
open BalancedFairDivision.Addendum.CakeRWUniformProtocol
open BalancedFairDivision.Addendum.CakeRWUniformFull

structure LabeledOutput (n : ℕ) where
  slots : ℕ
  label : Fin slots → Fin n
  cuts : Fin (slots + 1) → Point

def LabeledOutput.forget {n : ℕ} (out : LabeledOutput n) : CakeOutput :=
  ⟨out.slots, out.cuts⟩

/-- Forward the queries of `fullProtocol`; when it stops, emit labels and cuts from the
same history-selected datum. -/
noncomputable def labeledProtocol {n cells : ℕ}
    (Φ : (Fin (cells + 1) → ℝ) → GridData n cells) {Agent : Type*} (agent : Agent) :
    Protocol Agent (LabeledOutput n) := fun history =>
  match fullProtocol Φ agent history with
  | .inl query => .inl query
  | .inr _ =>
    let D := Φ (readVec cells history)
    .inr ⟨D.slots, D.label, D.plan.replace (fun target => recordedCut target history)⟩

theorem labeledProtocol_step_projects {n cells : ℕ}
    (Φ : (Fin (cells + 1) → ℝ) → GridData n cells) {Agent : Type*} (agent : Agent)
    (history : History Agent) :
    Sum.map id LabeledOutput.forget (labeledProtocol Φ agent history) =
      fullProtocol Φ agent history := by
  by_cases h : history.length ≤ cells
  · simp [labeledProtocol, fullProtocol, h]
  · cases hs : (Φ (readVec cells history)).plan.schedule[history.length - (cells + 1)]? <;>
      simp [labeledProtocol, fullProtocol, h, hs, LabeledOutput.forget]

/-- Erasing labels gives precisely the old run, even for oracles that depend on the
entire transcript. -/
theorem labeledProtocol_run_projects {n cells : ℕ}
    (Φ : (Fin (cells + 1) → ℝ) → GridData n cells) {Agent : Type*} (agent : Agent)
    (oracle : Oracle Agent) (steps : ℕ) :
    Sum.map id LabeledOutput.forget ((labeledProtocol Φ agent).run oracle steps) =
      (fullProtocol Φ agent).run oracle steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    change Sum.map id LabeledOutput.forget
        (Protocol.advance (labeledProtocol Φ agent) oracle
          ((labeledProtocol Φ agent).run oracle steps)) =
      Protocol.advance (fullProtocol Φ agent) oracle ((fullProtocol Φ agent).run oracle steps)
    rw [← ih]
    cases (labeledProtocol Φ agent).run oracle steps with
    | inr out => rfl
    | inl history =>
      change Sum.map id LabeledOutput.forget
          (Protocol.advance (labeledProtocol Φ agent) oracle (.inl history)) =
        Protocol.advance (fullProtocol Φ agent) oracle (.inl history)
      simp only [Protocol.advance]
      rw [← labeledProtocol_step_projects Φ agent history]
      cases labeledProtocol Φ agent history <;> rfl

private theorem run_labels_from_eval {n cells : ℕ}
    (Φ : (Fin (cells + 1) → ℝ) → GridData n cells) {Agent : Type*} (agent : Agent)
    {oracle : Oracle Agent} {E : History Agent}
    (hE : (fullProtocol Φ agent).run oracle (cells + 1) = .inl E)
    (hlen : E.length = cells + 1) (hrec : ∀ target, recordedCut target E = cakeStart)
    {D : GridData n cells} (hD : Φ (readVec cells E) = D) (t : ℕ) :
    ∀ out, (labeledProtocol Φ agent).run oracle (cells + 1 + t) = .inr out →
      ∃ cuts, out = ⟨D.slots, D.label, cuts⟩ := by
  induction t with
  | zero =>
    intro out hout
    have hp := labeledProtocol_run_projects Φ agent oracle (cells + 1)
    simp only [Nat.add_zero] at hout
    simp [hout, hE] at hp
  | succ t ih =>
    intro out hout
    change Protocol.advance (labeledProtocol Φ agent) oracle
        ((labeledProtocol Φ agent).run oracle (cells + 1 + t)) = .inr out at hout
    cases hr : (labeledProtocol Φ agent).run oracle (cells + 1 + t) with
    | inr prior =>
      have heq : prior = out := by simpa [hr, Protocol.advance] using hout
      subst out
      exact ih prior hr
    | inl history =>
      have hp := labeledProtocol_run_projects Φ agent oracle (cells + 1 + t)
      rw [hr, fullProtocol_run_cut Φ agent hE hlen hrec hD t] at hp
      cases hc : (D.plan.protocol agent).run (fun c q => oracle (c ++ E) q) t with
      | inr cuts => simp [hc, liftOutcome] at hp
      | inl c =>
        have hhistory : history = c ++ E := by simpa [hc, liftOutcome] using hp
        have hdata : Φ (readVec cells history) = D := by
          rw [hhistory, readVec_append cells E c hlen, hD]
        cases hstep : fullProtocol Φ agent history with
        | inl query => simp [hr, Protocol.advance, labeledProtocol, hstep] at hout
        | inr old =>
          have hout' : (⟨(Φ (readVec cells history)).slots, (Φ (readVec cells history)).label,
              (Φ (readVec cells history)).plan.replace (fun target => recordedCut target history)⟩ :
              LabeledOutput n) = out := by
            simpa [hr, Protocol.advance, labeledProtocol, hstep] using hout
          rw [hdata] at hout'
          exact ⟨_, hout'.symm⟩

/-- Any halt of the shifted cut protocol lifts to a halt of the labeled protocol,
with exactly the ownership determined by the preceding eval transcript. -/
theorem labeledProtocol_haltsAt_of_cut {n cells : ℕ}
    (Φ : (Fin (cells + 1) → ℝ) → GridData n cells) {Agent : Type*} (agent : Agent)
    {oracle : Oracle Agent} {E : History Agent}
    (hE : (fullProtocol Φ agent).run oracle (cells + 1) = .inl E)
    (hlen : E.length = cells + 1) (hrec : ∀ target, recordedCut target E = cakeStart)
    {D : GridData n cells} (hD : Φ (readVec cells E) = D) {t : ℕ}
    {cuts : Fin (D.slots + 1) → Point}
    (hcut : (D.plan.protocol agent).HaltsAt (fun c q => oracle (c ++ E) q) t cuts) :
    (labeledProtocol Φ agent).HaltsAt oracle (cells + 1 + t) ⟨D.slots, D.label, cuts⟩ := by
  have hfull := fullProtocol_run_cut Φ agent hE hlen hrec hD t
  rw [Protocol.HaltsAt] at hcut
  rw [hcut] at hfull
  change (fullProtocol Φ agent).run oracle (cells + 1 + t) =
    .inr (⟨D.slots, cuts⟩ : CakeOutput) at hfull
  unfold Protocol.HaltsAt
  cases hr : (labeledProtocol Φ agent).run oracle (cells + 1 + t) with
  | inl history =>
    have hp := labeledProtocol_run_projects Φ agent oracle (cells + 1 + t)
    simp [hr, hfull] at hp
  | inr out =>
    obtain ⟨oldCuts, rfl⟩ := run_labels_from_eval Φ agent hE hlen hrec hD t out hr
    have hsigma : (⟨D.slots, oldCuts⟩ : CakeOutput) = ⟨D.slots, cuts⟩ := by
      simpa [hr, hfull, LabeledOutput.forget] using
        labeledProtocol_run_projects Φ agent oracle (cells + 1 + t)
    have heq : oldCuts = cuts := eq_of_heq (Sigma.mk.inj_iff.mp hsigma).2
    rw [heq]

/-- One protocol, fixed before the common valuation, returns labeled slots with the
complete-coverage, ownership, exact-value and length guarantees of the grid plan. -/
theorem full_uniform_labeled_protocol {n : ℕ} (positive : 0 < n) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ protocol : Protocol (Fin n) (LabeledOutput n),
      ∀ (w : Valuation) {oracle : Oracle (Fin n)}, Oracle.Valid oracle (fun _ : Fin n => w) →
        ∃ steps : ℕ, ∃ out : LabeledOutput n,
          steps ≤ ⌈8 / epsilon⌉₊ + 2 * n + 1 ∧ protocol.HaltsAt oracle steps out ∧
          Monotone out.cuts ∧ (out.cuts 0 : ℝ) = 0 ∧ (out.cuts (Fin.last _) : ℝ) = 1 ∧
          (∃ commonValue : ℝ, ∀ agent, (owned out.label agent).card ≤ 2 ∧
            shareValue out.label out.cuts w agent = commonValue) ∧
          (∀ agent, |shareLength out.label out.cuts agent - 1 / (n : ℝ)| ≤ epsilon / 2) ∧
          ∀ first second,
            |shareLength out.label out.cuts first - shareLength out.label out.cuts second| ≤
              epsilon := by
  obtain ⟨Φ, hΦ⟩ := exists_uniform_cake_query_upper positive hepsilon
  let reader : Fin n := ⟨0, positive⟩
  refine ⟨labeledProtocol Φ reader, fun w oracle hvalid => ?_⟩
  obtain ⟨E, hE, hlen, hvals, hrec⟩ := eval_phase Φ reader w hvalid (⌈8 / epsilon⌉₊ + 1) le_rfl
  have hread : readVec ⌈8 / epsilon⌉₊ E = gridVec ⌈8 / epsilon⌉₊ w :=
    funext fun k => hvals k.val k.isLt
  have hvalid' : Oracle.Valid (fun (c : History (Fin n)) (q : Query (Fin n)) => oracle (c ++ E) q)
      (fun _ : Fin n => w) := fun c q => hvalid (c ++ E) q
  obtain ⟨queries, cuts, hq, hhalts, hmono, hstart, hfinish, hvalues, hshare, hpair⟩ :=
    hΦ w w rfl reader hvalid'
  let D := Φ (gridVec ⌈8 / epsilon⌉₊ w)
  have hhalt := labeledProtocol_haltsAt_of_cut Φ reader hE hlen hrec
    (D := D) (congrArg Φ hread) hhalts
  exact ⟨⌈8 / epsilon⌉₊ + 1 + (queries + 1), ⟨D.slots, D.label, cuts⟩, by omega, hhalt,
    hmono, hstart, hfinish, ⟨D.commonValue, hvalues⟩, hshare, hpair⟩


end BalancedFairDivision.Addendum.CakeRWUpperOutput
