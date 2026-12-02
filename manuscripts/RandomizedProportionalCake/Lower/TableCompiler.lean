import RandomizedProportionalCake.Lower.PhysicalReplay
import RandomizedProportionalCake.Lower.ReflectedOrder

/-! Compile a fixed-tape, fixed-horizon replay into a restricted table protocol. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.TableCompiler

open FairDivision.Cake

open FairDivision.Cake.ConnectedGeometry FairDivision.Cake.UniformInterval

open HardMeasures PhysicalReplay PrefixPrograms ReflectedOrder
open scoped ENNReal

variable {n : ℕ}

def resume {α : Type} :
    Information.History n → QueryProgram n α → Option (QueryProgram n α)
  | [], tree => some tree
  | (c, k) :: h, .ask c' next => if c = c' then resume h (next k) else none
  | _ :: _, .done _ => none

def compileProgram {α : Type} (tree : QueryProgram n α) (decode : α → Information.Perm n) :
    Information.Protocol n := fun h =>
  match resume h tree with
  | some (.ask c _) => .inl c
  | some (.done a) => .inr (decode a)
  | none => .inr (Equiv.refl _)

def replayOrder : RunState n → Information.Perm n
  | .returned _ D _ => orderOfDivision D
  | .running .. => Equiv.refl _

def compileAt (p : Protocol n) (kind : Kind) (seed : Seed) (horizon : ℕ) : Information.Protocol n :=
  compileProgram (replayProgram p kind seed horizon) replayOrder

private def prependLookup (x : Information.Cell n × Fin n) (s : Information.State n) :
    Information.State n := {s with history := x :: s.history}

private theorem compileAsk_staticRun {α : Type} (c : Information.Cell n)
    (next : Fin n → QueryProgram n α) (decode : α → Information.Perm n)
    (input : Information.HardInput n) (fuel : ℕ) :
    let k := input.2.val c.1 c.2
    Information.staticRun (compileProgram (.ask c next) decode) input (fuel + 1) =
      prependLookup (c, k) (Information.staticRun (compileProgram (next k) decode) input fuel) := by
  dsimp only
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simp only [Information.staticRun] at ih ⊢
    rw [Information.run, ih]
    conv_rhs => rw [Information.run]
    generalize Information.run (compileProgram (next (input.2.val c.1 c.2)) decode)
      (fun _ cell => (input.2.val cell.1 cell.2, none)) fuel = s
    simp only [prependLookup, compileProgram, resume, eq_self, ite_true]
    cases ho : s.output with
    | some order => simp [ho]
    | none =>
      cases resume s.history (next (input.2.val c.1 c.2)) with
      | none => rfl
      | some tree => cases tree <;> rfl

private theorem compileDone_staticRun {α : Type} (a : α) (decode : α → Information.Perm n)
    (input : Information.HardInput n) (fuel : ℕ) :
    Information.staticRun (compileProgram (.done a) decode) input (fuel + 1) =
      {output := some (decode a)} := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simp only [Information.staticRun] at ih ⊢
    rw [Information.run, ih]

/-- Enough fuel reproduces the exact lookup trace and the decoded return. -/
theorem compileProgram_trace {α : Type} (tree : QueryProgram n α)
    (decode : α → Information.Perm n) (input : Information.HardInput n) {fuel : ℕ}
    (hfuel : (tree.run input.2.val).2.length < fuel) :
    let result := tree.run input.2.val
    let run := Information.staticRun (compileProgram tree decode) input fuel
    run.history = result.2 ∧ run.output = some (decode result.1) := by
  dsimp only
  induction tree generalizing fuel with
  | done a =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    rw [compileDone_staticRun]
    exact ⟨rfl, rfl⟩
  | ask c next ih =>
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ hfuel).elim
    | succ fuel =>
      let k := input.2.val c.1 c.2
      have hf : ((next k).run input.2.val).2.length < fuel := by
        simp only [QueryProgram.run, List.length_cons, Nat.succ_lt_succ_iff] at hfuel
        exact hfuel
      obtain ⟨htrace, hout⟩ := ih k hf
      rw [compileAsk_staticRun]
      exact ⟨congrArg ((c, k) :: ·) htrace, hout⟩

theorem compileAt_return_trace (hn : 2 ≤ n) (kind : Kind) (p : Protocol n)
    (input : Information.HardInput n) (seed : Seed) (horizon fuel : ℕ)
    (hp : p.Legal (profile hn kind input.2.val) (simPolicy hn kind input.2.val))
    {h : History n} {D : Division n} {q : ℕ}
    (hr : p.run (profile hn kind input.2.val) (simPolicy hn kind input.2.val) seed horizon =
      .returned h D q)
    (hfuel : ((replayProgram p kind seed horizon).run input.2.val).2.length < fuel) :
    let run := Information.staticRun (compileAt p kind seed horizon) input fuel
    run.output = some (orderOfDivision D) ∧
      run.history = ((replayProgram p kind seed horizon).run input.2.val).2 ∧
      run.history.length ≤ 2 * q := by
  dsimp only [compileAt]
  obtain ⟨htrace, hout⟩ := compileProgram_trace (replayProgram p kind seed horizon)
    replayOrder input hfuel
  obtain ⟨hstate, hcost⟩ := replayProgram_correct hn p kind input.2.val hp seed horizon
  rw [hr] at hstate
  rw [hstate, replayOrder] at hout
  rw [hstate] at hcost
  exact ⟨hout, htrace, by rwa [htrace]⟩

/-- For a fixed tape all hard inputs have returned by some finite horizon. -/
theorem exists_replay_horizon (hn : 2 ≤ n) (kind : Kind) (p : Protocol n)
    (hp : p.Solves kind (fun _ D => D.Connected)) (seed : Seed) :
    ∃ horizon : ℕ, ∀ input : Information.HardInput n,
      ∃ (h : History n) (D : Division n) (q : ℕ),
        p.run (profile hn kind input.2.val) (simPolicy hn kind input.2.val) seed horizon =
          .returned h D q := by
  classical
  choose t h D q hret using fun input : Information.HardInput n =>
    (hp _ _ (simPolicy_legal hn kind input.2.val)).2 seed
  refine ⟨Finset.univ.sup t, fun input => ⟨h input, D input, q input, ?_⟩⟩
  exact Replay.runFrom_return_absorbing p _ _ seed _ (hret input).1
    (Finset.le_sup (Finset.mem_univ input))

theorem exists_compileAt_correctAt (hn : 2 ≤ n) (kind : Kind) (p : Protocol n)
    (hp : p.Solves kind (fun _ D => D.Connected)) (seed : Seed) :
    ∃ horizon fuel : ℕ,
      let tableProtocol := compileAt p kind seed horizon
      Information.CorrectAt tableProtocol fuel ∧
        ∀ input : Information.HardInput n,
          (Information.rawQueries tableProtocol fuel input : ℝ≥0∞) ≤
            2 * p.queryCost (profile hn kind input.2.val) (simPolicy hn kind input.2.val) seed := by
  classical
  obtain ⟨horizon, hret⟩ := exists_replay_horizon hn kind p hp seed
  let lookups (input : Information.HardInput n) :=
    ((replayProgram p kind seed horizon).run input.2.val).2.length
  let fuel := Finset.univ.sup lookups + 1
  have hboth (input : Information.HardInput n) :
      (Information.staticRun (compileAt p kind seed horizon) input fuel).output =
          some input.1.symm ∧
        (Information.rawQueries (compileAt p kind seed horizon) fuel input : ℝ≥0∞) ≤
          2 * p.queryCost (profile hn kind input.2.val) (simPolicy hn kind input.2.val) seed := by
    obtain ⟨h, D, q, hr⟩ := hret input
    have hfuel : lookups input < fuel := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ input))
    have hlegal := simPolicy_legal hn kind input.2.val
    obtain ⟨hout, _, hcost⟩ := compileAt_return_trace hn kind p input seed horizon fuel
      (hp _ _ hlegal).1 hr hfuel
    obtain ⟨hcomplete, hprop, hconn⟩ := Replay.solves_sound_of_return p kind _ hp hlegal hr
    refine ⟨hout.trans (congrArg some
      (hardDivision_order_eq_hidden hn kind input D hcomplete hconn hprop)), ?_⟩
    rw [Replay.queryCost_of_return p _ _ seed hr]
    exact_mod_cast hcost
  exact ⟨horizon, fuel, fun input => (hboth input).1, fun input => (hboth input).2⟩

end RandomizedProportionalCake.TableCompiler
