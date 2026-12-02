import BalancedFairDivision.Addendum.CakeRigidLedgerStep
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# One ordinary Fin 16 reply on the rigid fixed copies

Contract (addendum, “Answering the queries”): for the Eval or Cut issued at a
Fin 16 history, commit a valid reply and record its moving local endpoints. Any
fixed-copy profile realizing the extended ledger realizes the old ledger and
validates the committed reply. This is the `LedgerAdversary.preserves` field.

Reuse: Mathlib's fin sum/product equivalences for agent labels, followed by
`CakeRigidLedgerStep.fixed_copy_reply_transition` for ledger extension and
validity transfer. This contract does not assert that the chosen reply keeps
hidden cuts unrecorded, or that a halt can be rejected.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerReplyBridge

open CakeQueryModel CakeAdversaryAssembly CakeRigidMeasureLedger CakeRigidLedgerStep
open FairDivision.Cake.CumulativeLimits (Normalized)

/-- Within each copy the four moving rows precede the four auxiliary agents. -/
def agentEquiv : RigidAgent ≃ Fin 16 :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) (finSumFinEquiv (m := 4) (n := 4))).trans
    (finProdFinEquiv (m := 2) (n := 8))

def profile16 (profile : Profile RigidAgent) : Profile (Fin 16) :=
  fun agent => profile (agentEquiv.symm agent)

theorem profile16_at (profile : Profile RigidAgent) (agent : RigidAgent) :
    profile16 profile (agentEquiv agent) = profile agent :=
  congrArg profile (agentEquiv.symm_apply_apply agent)

def rigidQuery : Query (Fin 16) → Query RigidAgent
  | .eval agent left right ordered => .eval (agentEquiv.symm agent) left right ordered
  | .cut agent left amount => .cut (agentEquiv.symm agent) left amount

def rigidReply {query : Query (Fin 16)} (reply : query.Reply) : (rigidQuery query).Reply := by
  cases query <;> exact reply

def rigidEntry (entry : Sigma (Query.Reply (Agent := Fin 16))) :
    Sigma (Query.Reply (Agent := RigidAgent)) :=
  ⟨rigidQuery entry.1, rigidReply entry.2⟩

def rigidHistory (history : History (Fin 16)) : History RigidAgent := history.map rigidEntry

theorem valid_rigid_iff (profile : Profile RigidAgent) (query : Query (Fin 16))
    (reply : query.Reply) :
    (rigidQuery query).Valid profile (rigidReply reply) ↔
      query.Valid (profile16 profile) reply := by
  cases query with
  | eval => rfl
  | cut => cases reply <;> rfl

structure Stage where
  cdf : LocalCdfs
  continuous : ∀ row, Continuous (cdf row)
  monotone : ∀ row, Monotone (cdf row)
  normalized : ∀ row, Normalized (cdf row)

noncomputable def Stage.profile (fixed : FixedCopies) (stage : Stage) : Profile RigidAgent :=
  fixed.profile stage.cdf stage.continuous stage.monotone stage.normalized

abbrev Knots := Row → Point → ℝ → Prop

def Stage.agrees (stage : Stage) (recorded : Knots) : Prop :=
  ∀ row point value, recorded row point value → stage.cdf row point = value

def Stage.strict (stage : Stage) (lower upper : ℝ) : Prop :=
  ∀ row (left right : Point), left < right →
    CakePerturbation.StrictSegment lower upper (left : ℝ) (right : ℝ)
      (stage.cdf row left) (stage.cdf row right)

structure Ledger (fixed : FixedCopies) (lower upper : ℝ) (history : History (Fin 16)) where
  stage : Stage
  recorded : Knots
  agrees : stage.agrees recorded
  strict : stage.strict lower upper
  tracked : FiniteLedger (fun agent point _ => fixed.tracks recorded agent point)
    (rigidHistory history)
  legal : Legal (stage.profile fixed) (rigidHistory history)

def Ledger.realizes {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}
    (ledger : Ledger fixed lower upper history) (profile : Profile (Fin 16)) : Prop :=
  ∃ stage : Stage, stage.agrees ledger.recorded ∧ profile = profile16 (stage.profile fixed)

def initial (fixed : FixedCopies) {lower upper : ℝ} (stage : Stage)
    (strict : stage.strict lower upper) : Ledger fixed lower upper [] where
  stage := stage
  recorded := fun _ _ _ => False
  agrees := fun _ _ _ h => h.elim
  strict := strict
  tracked := initial_ledger _
  legal := by simp [Legal, rigidHistory]

variable {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}

private theorem transition (ledger : Ledger fixed lower upper history)
    (query : Query (Fin 16)) (reply : query.Reply)
    (valid : query.Valid (profile16 (ledger.stage.profile fixed)) reply) (stage : Stage)
    (agrees : stage.agrees (fixed.recordedAfterReply ledger.recorded ledger.stage.cdf
      (rigidQuery query) (rigidReply reply))) :
    FiniteLedger (fun agent point _ => fixed.tracks
        (fixed.recordedAfterReply ledger.recorded ledger.stage.cdf (rigidQuery query)
          (rigidReply reply)) agent point) (rigidHistory (⟨query, reply⟩ :: history)) ∧
      Legal (stage.profile fixed) (rigidHistory (⟨query, reply⟩ :: history)) := by
  have step := fixed_copy_reply_transition fixed ledger.stage.continuous ledger.stage.monotone
    ledger.stage.normalized stage.continuous stage.monotone stage.normalized ledger.recorded
    ledger.tracked ledger.legal
    (fun row point value h => ⟨ledger.agrees row point value h, agrees row point value (Or.inl h)⟩)
    (rigidQuery query) (rigidReply reply) ((valid_rigid_iff _ _ _).2 valid)
    (fun row physical h => (agrees row ((fixed.block row.1).coordinate row.1 physical)
      (ledger.stage.cdf row ((fixed.block row.1).coordinate row.1 physical))
      (Or.inr ⟨physical, h, rfl, rfl⟩)).symm) ledger.strict
  exact ⟨step.1, step.2.1⟩

noncomputable def extend (ledger : Ledger fixed lower upper history)
    (query : Query (Fin 16)) (reply : query.Reply)
    (valid : query.Valid (profile16 (ledger.stage.profile fixed)) reply) :
    Ledger fixed lower upper (⟨query, reply⟩ :: history) :=
  let recorded := fixed.recordedAfterReply ledger.recorded ledger.stage.cdf
    (rigidQuery query) (rigidReply reply)
  let agrees : ledger.stage.agrees recorded := fixed.recordedAfterReply_value
    ledger.recorded ledger.stage.cdf (rigidQuery query) (rigidReply reply) ledger.agrees
  let step := transition ledger query reply valid ledger.stage agrees
  ⟨ledger.stage, recorded, agrees, ledger.strict, step.1, step.2⟩

theorem preserves_extend (ledger : Ledger fixed lower upper history)
    (query : Query (Fin 16)) (reply : query.Reply)
    (valid : query.Valid (profile16 (ledger.stage.profile fixed)) reply)
    (profile : Profile (Fin 16)) (realized : (extend ledger query reply valid).realizes profile) :
    ledger.realizes profile ∧ query.Valid profile reply := by
  obtain ⟨stage, agrees, rfl⟩ := realized
  have legal := (transition ledger query reply valid stage agrees).2
  exact ⟨⟨stage, fun row point value h => agrees row point value (Or.inl h), rfl⟩,
    (valid_rigid_iff _ _ _).1
      (legal (rigidEntry ⟨query, reply⟩) List.mem_cons_self)⟩

variable {Output : Type*} {protocol : Protocol (Fin 16) Output}

noncomputable def respond (ledger : Ledger fixed lower upper history)
    (query : Query (Fin 16)) (_issued : protocol history = .inl query) :
    Σ reply : query.Reply, Ledger fixed lower upper (⟨query, reply⟩ :: history) :=
  let validReply := query.exists_valid (profile16 (ledger.stage.profile fixed))
  ⟨Classical.choose validReply, extend ledger query _ (Classical.choose_spec validReply)⟩

theorem preserves_respond (ledger : Ledger fixed lower upper history)
    (query : Query (Fin 16)) (issued : protocol history = .inl query) (profile : Profile (Fin 16))
    (realized : (respond ledger query issued).2.realizes profile) :
    ledger.realizes profile ∧ query.Valid profile (respond ledger query issued).1 := by
  unfold respond at realized ⊢
  let witness := query.exists_valid (profile16 (ledger.stage.profile fixed))
  exact preserves_extend ledger query (Classical.choose witness)
    (Classical.choose_spec witness) profile realized

/-- Gives the ordinary adversary entry point once the transcript-compatible halt
rejection obligation is supplied for these ledgers. -/
noncomputable def ledgerAdversary (protocol : Protocol (Fin 16) Output)
    (acceptable : Profile (Fin 16) → Output → Prop) (start : Ledger fixed lower upper [])
    (rejects : ∀ {h} (ledger : Ledger fixed lower upper h) (output : Output),
      protocol h = .inr output → ∃ profile, ledger.realizes profile ∧ ¬ acceptable profile output) :
    LedgerAdversary protocol acceptable where
  Ledger := Ledger fixed lower upper
  initial := start
  realizes := Ledger.realizes
  realizable := fun ledger => ⟨_, ledger.stage, ledger.agrees, rfl⟩
  respond := respond
  preserves := preserves_respond
  rejects := rejects


end FairDivision.BF.Addendum.CakeLowerReplyBridge
