import OAI.Optimization.LinearProgramming.BitRAM.NativeLinked
import OAI.Optimization.LinearProgramming.RAM.CallablePublicDecision

/-! Deploy a bounded EF1/FPO fragment on the public rational RAM. The bit controller
can be linked using `BitRAM.NativeService.run_output`; only the callback and its
arithmetic size invariant are application-specific. -/

namespace EF1FPO.V5RamBridge

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape

abbrev Table (n m : ℕ) := Fin n → Fin m → ℕ

def input {n m : ℕ} (a b : Table n m) : List ℚ :=
  (List.ofFn fun i : Fin n =>
    (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten

def inputLength : AddressTerm 2 := .val 2 * .reg 0 * .reg 1

def initial (n m : ℕ) (xs : List ℚ) : Memory ℚ :=
  Odd.memory (RAM.start [] ([] : List ℚ)).memory (RAM.start [n, m] xs).memory

def program (f : Fragment) (C E : ℕ) : RAM.Program :=
  Boot.publicDecision inputLength f (.addrLT 0 0) 0 0 C E

noncomputable def time (f : Fragment) (C E : ℕ) : Polynomial ℕ :=
  Boot.publicDecisionTime inputLength f (.addrLT 0 0) C E

theorem input_length {n m : ℕ} (a b : Table n m) :
    (input a b).length = inputLength.value (Boot.dimensions n m) := by
  simp [input, inputLength, AddressTerm.value, AddressOp.value, Boot.dimensions,
    List.length_flatten, List.map_ofFn, Function.comp_def, Nat.mul_comm, Nat.mul_left_comm]

private theorem ratBits_le_totalBits {x : ℚ} {xs : List ℚ} (hx : x ∈ xs) :
    RAM.ratBits x ≤ RAM.totalBits xs :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem initial_scalarBound (n m : ℕ) (xs : List ℚ) {B : ℕ}
    (hzero : 3 ≤ B) (hin : RAM.totalBits xs ≤ B) :
    RAM.scalarBound B (RAM.start [n, m] xs) := by
  intro i
  change RAM.ratBits (xs[i]?.getD 0) ≤ B
  cases hi : xs[i]? with
  | none => exact (show RAM.ratBits (0 : ℚ) = 3 by decide).le.trans hzero
  | some x => exact (ratBits_le_totalBits (List.mem_of_getElem? hi)).trans hin

/-- The fragment contracts are independent of the input values at code generation.
Its safety predicate already covers zero and the ordinary input via the odd layout. -/
theorem deploy {n m : ℕ} (a b : Table n m) (f : Fragment) [Fragment.FixedAccess f]
    (C E B : ℕ) {out : Memory ℚ}
    (run : f.Run (fun q => RAM.ratBits q ≤ B) (initial n m (input a b))
      (RAM.polyBound C E (n + m)) out) :
    ∃ k ≤ (time f C E).eval (n + m), ∃ tr : Fin (k + 1) → RAM.State ℚ,
      RAM.Trace (program f C E) (RAM.start [n, m] (input a b)) k tr ∧
      (tr (Fin.last k)).output = some 0 ∧ (tr (Fin.last k)).data = out.data ∧
      ∀ t, RAM.scalarBound B (tr t) := by
  have hs : ((RAM.start [n, m] (input a b)).memory).AllData (fun q => RAM.ratBits q ≤ B) := by
    intro j
    simpa only [initial, Odd.data_slot] using run.safe_start (Odd.slot j)
  have hz : RAM.ratBits 0 ≤ B := by
    have h := run.safe_start (2 * 0)
    rw [show (initial n m (input a b)).data (2 * 0) = 0 from
      (Odd.data_even _ _ 0).trans rfl] at h
    exact h
  simpa [program, time, RAM.scalarBound] using
    Boot.publicDecision_correct inputLength f (.addrLT 0 0) 0 0 C E n m (input a b)
      (fun q => RAM.ratBits q ≤ B) out (input_length a b) hs hz run

/-- The owner tape stays at physical scalar registers `0, …, m - 1`. The same
polynomial scalar bound holds before bootstrap, inside the body, and after halt. -/
theorem deploy_owners {n m : ℕ} (a b : Table n m) (f : Fragment) [Fragment.FixedAccess f]
    (C E : ℕ) (Q : Polynomial ℕ) (owners : Fin m → Fin n) {out : Memory ℚ}
    (run : f.Run (fun q => RAM.ratBits q ≤ Q.eval (n + m + RAM.totalBits (input a b) + 1))
      (initial n m (input a b)) (RAM.polyBound C E (n + m)) out)
    (howners : ∀ g : Fin m, out.data g.val = ((owners g).val : ℚ)) :
    ∃ k ≤ (time f C E).eval (n + m), ∃ tr : Fin (k + 1) → RAM.State ℚ,
      RAM.Trace (program f C E) (RAM.start [n, m] (input a b)) k tr ∧
      (∀ t, RAM.scalarBound (Q.eval (n + m + RAM.totalBits (input a b) + 1)) (tr t)) ∧
      (tr (Fin.last k)).output.isSome = true ∧
      ∀ g : Fin m, (tr (Fin.last k)).data g.val = ((owners g).val : ℚ) := by
  obtain ⟨k, hk, tr, htr, hhalt, hdata, hsafe⟩ := deploy a b f C E _ run
  exact ⟨k, hk, tr, htr, hsafe, by simp [hhalt], fun g => (congrFun hdata g.val).trans (howners g)⟩

/-- Read the chronological scalar bit packet furnished by `NativeService.run_output`. -/
theorem native_packet_data {out : Memory ℚ} {bits : OracleSpec.Word}
    (length : out.index BitRAM.bufferLenReg = bits.length)
    (packet : BitRAM.ScalarPacket out (out.index BitRAM.sendBaseReg) bits) :
    (List.range (out.index BitRAM.bufferLenReg)).map
      (fun i => out.data (out.index BitRAM.sendBaseReg + i)) = bits.map BitRAM.bitScalar := by
  rw [length]
  exact packet.map_data

/-- Feed a controller's bit contract to the pinned native bridge, preserving the typed
postcondition on the chronological output. Neither clock is part of the generated ROM. -/
theorem native_deploy {p : OracleSpec.BitProgram} {bo : OracleSpec.WordOracle}
    {handler : Fragment} {P : ℚ → Prop} {ctx : OracleSpec.Transcript → Memory ℚ → Prop}
    {allowed : p.Config → Fin p.states → Prop} {f : ℕ} {bits : OracleSpec.Word}
    {budget outputBudget : ℕ} {post : OracleSpec.Transcript → OracleSpec.Word → Prop}
    (machine : BitRAM.NativeService.Implements p bo handler P ctx allowed f)
    (zero : P 0) (one : P 1) (source : p.ComputesWithin bo bits budget post)
    (outputLength : ∀ h w, post h w → w.length ≤ outputBudget)
    (valid : BitRAM.Dispatch.PermittedAsksFrom p bo allowed (p.initial bits))
    {m : Memory ℚ} (rep : BitRAM.Rep p (p.initial bits) m) (safe : Good P m)
    (entry : ctx [] m) :
    ∃ (d : p.Config) (out : Memory ℚ),
      (BitRAM.NativeService.linkedOutput p handler).Run P m
        (((2 * p.states + 64 + f) * budget + 2) + (13 * outputBudget + 7)) out ∧
      BitRAM.Rep p d out ∧ ctx d.transcript out ∧ post d.transcript d.bufferRev.reverse ∧
      out.index BitRAM.bufferLenReg = d.bufferRev.reverse.length ∧
      (List.range (out.index BitRAM.bufferLenReg)).map
        (fun i => out.data (out.index BitRAM.sendBaseReg + i)) =
        d.bufferRev.reverse.map BitRAM.bitScalar := by
  obtain ⟨elapsed, d, hrun, helapsed, hhalt, hpost⟩ := source
  obtain ⟨out, run, hout, hctx, hlen, hpacket⟩ :=
    BitRAM.NativeService.run_output machine zero one hrun hhalt valid rep safe entry
  have hwidth : d.bufferRev.length ≤ outputBudget := by
    simpa only [List.length_reverse] using outputLength _ _ hpost
  have hcost := Nat.mul_le_mul_left (2 * p.states + 64 + f) helapsed
  have hcopy := Nat.mul_le_mul_left 13 hwidth
  refine ⟨d, out, run.mono ?_, hout, hctx, hpost, hlen, native_packet_data hlen hpacket⟩
  exact Nat.add_le_add (Nat.add_le_add_right hcost 2) (Nat.add_le_add_right hcopy 7)

instance native_fixedAccess (p : OracleSpec.BitProgram) (handler : Fragment)
    [Fragment.FixedAccess handler] :
    Fragment.FixedAccess (BitRAM.NativeService.linkedOutput p handler) := by
  unfold BitRAM.NativeService.linkedOutput BitRAM.NativeService.linked
    BitRAM.Dispatch.fragController BitRAM.Dispatch.fragmentLoop BitRAM.Dispatch.fragWithCallback
    BitRAM.NativeService.answer
  infer_instance

end EF1FPO.V5RamBridge
