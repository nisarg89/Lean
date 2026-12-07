import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutInputPortStepRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# Physical input-port appends extend the exact occurrence prefix

The one/two-cell array updates of the physical append command are
identified with the next record in the gate-major input-wire list.
The two per-gate slot maps retain exact prefixes at the raw gate cursor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutInputPortPrefix

open MarketTagArrayPrefix
open PureCircuitFanoutInputWireRecords
open PureCircuitFanoutInputPortStepRAM

/-- Appending one gate's physical input words extends the completed
prefix by exactly that gate's input arity. -/
theorem appendPortCells_prefix
    {n : ℕ} (gate : PureGate n)
    (target current before after : List ℕ)
    (hSplit : target = before ++ inputWireRecord gate ++ after)
    (hPrefix : PrefixFilled target current before.length) :
    PrefixFilled target (appendPortCells current gate before.length)
      (before.length + gate.inputArity) := by
  cases gate with
  | neg u v =>
      have hi : before.length < target.length := by
        simp [hSplit, inputWireRecord]
      have hcell : target[before.length] = u.val := by
        simp [hSplit, inputWireRecord]
      simpa [appendPortCells, PureGate.inputArity, hcell] using
        PrefixFilled.step target current before.length hPrefix hi
  | nor u v w =>
      have hi : before.length < target.length := by
        simp [hSplit, inputWireRecord]
      have hi' : before.length + 1 < target.length := by
        simp [hSplit, inputWireRecord]
      have hcell : target[before.length] = u.val := by
        simp [hSplit, inputWireRecord]
      have hcell' : target[before.length + 1] = v.val := by
        simp [hSplit, inputWireRecord]
      have hFirst := PrefixFilled.step target current before.length hPrefix hi
      have hSecond := PrefixFilled.step target
        (current.set before.length target[before.length])
        (before.length + 1) hFirst hi'
      simpa [appendPortCells, PureGate.inputArity, hcell, hcell', Nat.add_assoc]
        using hSecond
  | purify u v w =>
      have hi : before.length < target.length := by
        simp [hSplit, inputWireRecord]
      have hcell : target[before.length] = u.val := by
        simp [hSplit, inputWireRecord]
      simpa [appendPortCells, PureGate.inputArity, hcell] using
        PrefixFilled.step target current before.length hPrefix hi

def firstSlotWords {n gates : ℕ} (C : PureCircuit n gates) : List ℕ :=
  List.ofFn (fun g : Fin gates => (inputWirePrefix C g.val).length)

def secondSlotWords {n gates : ℕ} (C : PureCircuit n gates) : List ℕ :=
  List.ofFn (fun g : Fin gates =>
    secondSlotValue (C.gate g) (inputWirePrefix C g.val).length)

theorem firstSlotWords_at {n gates : ℕ}
    (C : PureCircuit n gates) (g : Fin gates) :
    (firstSlotWords C)[g.val]'(by
      simpa only [firstSlotWords, List.length_ofFn] using g.isLt) =
      (inputWirePrefix C g.val).length := by
  simp [firstSlotWords]

theorem secondSlotWords_at {n gates : ℕ}
    (C : PureCircuit n gates) (g : Fin gates) :
    (secondSlotWords C)[g.val]'(by
      simpa only [secondSlotWords, List.length_ofFn] using g.isLt) =
      secondSlotValue (C.gate g) (inputWirePrefix C g.val).length := by
  simp [secondSlotWords]

/-- The actual old-wire bank has enough slots for this raw gate's
whole next record, including NOR's second input. -/
theorem inputWirePrefix_next_room {n gates : ℕ}
    (C : PureCircuit n gates) (g : Fin gates) :
    (inputWirePrefix C g.val).length + (C.gate g).inputArity ≤
      C.fanoutSlotCount := by
  have hSplit := inputWireWords_split C g.val
  rw [inputWireSuffix_step C g.val g.isLt] at hSplit
  have hLength := congrArg List.length hSplit
  simp only [List.length_append, inputWireRecord_length,
    inputWireWords_length, Fin.eta] at hLength
  omega

theorem inputWirePrefix_length_le {n gates : ℕ}
    (C : PureCircuit n gates) (k : ℕ) :
    (inputWirePrefix C k).length ≤ C.fanoutSlotCount := by
  have hLength := congrArg List.length (inputWireWords_split C k)
  simp only [List.length_append, inputWireWords_length] at hLength
  omega

end PureCircuitFanoutInputPortPrefix
end FairDivision.FE.Hardness
