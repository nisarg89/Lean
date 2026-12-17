import Algorithms.SC.Run
import Algorithms.SC.Frame

/-! Deterministic finite-machine dialogues with legal, history-independent word replies. -/

namespace SantaClaus

abbrev WordOracle := Word → Option Word

structure OracleProgram where
  initial : Machine
  resume : Machine

inductive OracleStep where
  | done (output : Word)
  | ask (packet state : Word)

def OracleStep.encode : OracleStep → Word
  | .done output => pack [[false], output]
  | .ask packet state => pack [[true], packet, state]

def OracleProgram.resumeInput (state reply : Word) : Word := pack [state, reply]

/-- The exact execution length counts transitions up to and including the first halt. -/
def ExactRuns (M : Machine) (input output : Word) (steps : ℕ) : Prop :=
  Runs M input output steps ∧
    ∀ k < steps, (execute M input (List.replicate k ())).state ≠ none

structure OracleCall where
  packet : Word
  state : Word
  reply : Word
  deriving DecidableEq

def OracleCall.transferCost (a : OracleCall) : ℕ :=
  (OracleStep.ask a.packet a.state).encode.length + a.packet.length + a.reply.length +
    (OracleProgram.resumeInput a.state a.reply).length

/-- Input not scanned by the initial machine incurs no copy. Each inter-machine transfer and
the final output is charged in full. There is no charge for computing the reply itself. -/
inductive OracleTrace (P : OracleProgram) (oracle : WordOracle) :
    Machine → Word → Word → List OracleCall → ℕ → Prop where
  | done {M input output steps} :
      ExactRuns M input (OracleStep.done output).encode steps →
      OracleTrace P oracle M input output []
        (steps + (OracleStep.done output).encode.length + output.length)
  | ask {M input output steps more a calls} :
      ExactRuns M input (OracleStep.ask a.packet a.state).encode steps →
      oracle a.packet = some a.reply →
      OracleTrace P oracle P.resume (OracleProgram.resumeInput a.state a.reply) output calls more →
      OracleTrace P oracle M input output (a :: calls) (steps + a.transferCost + more)

def OracleRuns (P : OracleProgram) (oracle : WordOracle) (input output : Word)
    (q : ℕ) (t : ℝ) : Prop :=
  ∃ calls steps, OracleTrace P oracle P.initial input output calls steps ∧
    calls.length = q ∧ (steps : ℝ) ≤ t

-- uses: fieldAt_pack
theorem OracleStep.encode_injective : Function.Injective OracleStep.encode := by
  intro a b h
  cases a <;> cases b
  · simpa [OracleStep.encode, fieldAt_pack] using congrArg (fieldAt · 1) h
  · have ht := congrArg (fieldAt · 0) h
    simp [OracleStep.encode, fieldAt_pack] at ht
  · have ht := congrArg (fieldAt · 0) h
    simp [OracleStep.encode, fieldAt_pack] at ht
  · have hp := congrArg (fieldAt · 1) h
    have hs := congrArg (fieldAt · 2) h
    simp [OracleStep.encode, fieldAt_pack] at hp hs
    simp [hp, hs]

theorem Runs.exact {M : Machine} {input output : Word} {t : ℝ} (h : Runs M input output t) :
    ∃ steps : ℕ, (steps : ℝ) ≤ t ∧ ExactRuns M input output steps := by
  obtain ⟨n, hnt, hn, ho⟩ := h
  let halts (j : ℕ) := (execute M input (List.replicate j ())).state = none
  have exists_halt : ∃ j, halts j := ⟨n, hn⟩
  let j := Nat.find exists_halt
  have hj := Nat.find_spec exists_halt
  have hjn : j ≤ n := Nat.find_min' exists_halt hn
  have ht : (j : ℝ) ≤ t := (show (j : ℝ) ≤ n by exact_mod_cast hjn).trans hnt
  have earlier : Runs M input (execute M input (List.replicate j ())).revOut.reverse j :=
    ⟨j, le_rfl, hj, rfl⟩
  have hout := Runs.unique earlier (show Runs M input output t from ⟨n, hnt, hn, ho⟩)
  exact ⟨j, ht, ⟨j, le_rfl, hj, hout⟩, fun k hk => Nat.find_min exists_halt hk⟩

private theorem ExactRuns.firstHalt {M : Machine} {input output : Word} {t : ℕ}
    (h : ExactRuns M input output t) :
    (execute M input (List.replicate t ())).state = none := by
  obtain ⟨⟨s, hs, hhalt, _⟩, hfirst⟩ := h
  have hst : s ≤ t := by exact_mod_cast hs
  have hts : t ≤ s := le_of_not_gt fun hlt => hfirst s hlt hhalt
  rwa [le_antisymm hst hts] at hhalt

private theorem ExactRuns.duration_unique {M : Machine} {input output output' : Word}
    {t u : ℕ} (h : ExactRuns M input output t) (h' : ExactRuns M input output' u) :
    t = u :=
  le_antisymm (le_of_not_gt fun hlt => h.2 u hlt h'.firstHalt)
    (le_of_not_gt fun hlt => h'.2 t hlt h.firstHalt)

-- uses: Runs.unique OracleStep.encode_injective
theorem OracleTrace.deterministic {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {input output output' : Word} {calls calls' : List OracleCall} {steps steps' : ℕ}
    (h : OracleTrace P oracle M input output calls steps)
    (h' : OracleTrace P oracle M input output' calls' steps') :
    output = output' ∧ calls = calls' ∧ steps = steps' := by
  induction h generalizing output' calls' steps' with
  | @done M input output steps hM =>
    cases h' with
    | done hN =>
      have hOut := OracleStep.encode_injective (hM.1.unique hN.1)
      injection hOut with hEq
      simp [hEq, hM.duration_unique hN]
    | ask hN _ _ =>
      cases OracleStep.encode_injective (hM.1.unique hN.1)
  | @ask M input output steps more a calls hM hReply hTail ih =>
    cases h' with
    | done hN =>
      cases OracleStep.encode_injective (hM.1.unique hN.1)
    | @ask _ _ _ steps' more' a' calls' hN hReply' hTail' =>
      have hAsk := OracleStep.encode_injective (hM.1.unique hN.1)
      injection hAsk with hp hs
      have hr : a.reply = a'.reply :=
        Option.some.inj (hReply.symm.trans ((congrArg oracle hp).trans hReply'))
      have ha : a = a' := by
        cases a
        cases a'
        cases hp
        cases hs
        cases hr
        rfl
      subst a'
      obtain ⟨ho, hc, hm⟩ := ih hTail'
      simp [ho, hc, hm, hM.duration_unique hN]

theorem OracleTrace.legal {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {input output : Word} {calls : List OracleCall} {steps : ℕ}
    (h : OracleTrace P oracle M input output calls steps) :
    ∀ a ∈ calls, oracle a.packet = some a.reply := by
  induction h with
  | done => simp
  | ask _ ha _ ih =>
    intro a hmem
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact ha
    · exact ih a ht

theorem OracleTrace.ask_iff {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {input output : Word} {a : OracleCall} {calls : List OracleCall} {t : ℕ} :
    OracleTrace P oracle M input output (a :: calls) t ↔
      ∃ s u, ExactRuns M input (OracleStep.ask a.packet a.state).encode s ∧
        oracle a.packet = some a.reply ∧
        OracleTrace P oracle P.resume (OracleProgram.resumeInput a.state a.reply) output calls u ∧
        t = s + a.transferCost + u := by
  constructor
  · intro h
    cases h with
    | ask hstep hreply htail => exact ⟨_, _, hstep, hreply, htail, rfl⟩
  · rintro ⟨s, u, hstep, hreply, htail, rfl⟩
    exact .ask hstep hreply htail

theorem OracleRuns.mono {P : OracleProgram} {oracle : WordOracle} {input output : Word}
    {q : ℕ} {t u : ℝ} (h : OracleRuns P oracle input output q t) (hle : t ≤ u) :
    OracleRuns P oracle input output q u := by
  obtain ⟨calls, steps, htrace, hq, ht⟩ := h
  exact ⟨calls, steps, htrace, hq, ht.trans hle⟩

-- uses: OracleTrace.deterministic
theorem OracleRuns.unique {P : OracleProgram} {oracle : WordOracle} {input output output' : Word}
    {q q' : ℕ} {t u : ℝ} (h : OracleRuns P oracle input output q t)
    (h' : OracleRuns P oracle input output' q' u) : output = output' ∧ q = q' := by
  obtain ⟨calls, steps, htrace, rfl, _⟩ := h
  obtain ⟨calls', steps', htrace', rfl, _⟩ := h'
  obtain ⟨ho, hc, _⟩ := htrace.deterministic htrace'
  exact ⟨ho, congrArg List.length hc⟩

end SantaClaus
