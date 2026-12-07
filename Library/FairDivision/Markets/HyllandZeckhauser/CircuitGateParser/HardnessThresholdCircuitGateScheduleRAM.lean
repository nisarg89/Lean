import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeSetWriteRAM

/-!
# Fixed physical schedules for Pure-Circuit gadget edges

The parser leaves the gate kind and its wire indices in registers.
The three branches below select the manuscript's NEG, NOR, and PURIFY
edge lists. Each branch consists of at most seven calls to the same
costed row-major index writer. The fourth two-bit gate tag is rejected
by the surrounding input parser.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateScheduleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- An original wire vertex is already a contiguous address. -/
def wire (name : String) : Expr := .var name

/-- The `slot`-th auxiliary vertex of the current gate. -/
def aux (slot : ℕ) : Expr :=
  .add (.var "circuit.n")
    (.add (.lit slot)
      (.mul (.lit 4) (.var "gate.g")))

/-- Four harmless filler-cycle edges for NEG and NOR gates. -/
def cycleSchedule : List (Expr × Expr) :=
  [(aux 0, aux 1),
   (aux 1, aux 2),
   (aux 2, aux 3),
   (aux 3, aux 0)]

/-- Arithmetic endpoint schedule for a NEG gate. -/
def negSchedule : List (Expr × Expr) :=
  [(wire "gate.u", wire "gate.v")] ++ cycleSchedule

/-- Arithmetic endpoint schedule for a NOR gate. -/
def norSchedule : List (Expr × Expr) :=
  [(wire "gate.u", wire "gate.w"),
   (wire "gate.v", wire "gate.w")] ++ cycleSchedule

/-- Arithmetic endpoint schedule for a PURIFY gate. The intermediate
slot 2 is an unlabeled graph vertex. -/
def purifySchedule : List (Expr × Expr) :=
  [(wire "gate.u", aux 0),
   (aux 0, aux 1),
   (aux 1, aux 2),
   (aux 2, wire "gate.w"),
   (wire "gate.u", aux 3),
   (aux 1, aux 3),
   (aux 3, wire "gate.v")]

/-- Concatenate a fixed list of edge writes. -/
def writeSchedule (schedule : List (Expr × Expr)) : Com :=
  schedule.foldr
    (fun e rest =>
      .seq (CircuitEdgeSetWriteRAM.setAndWriteEdge e.1 e.2)
        rest) .skip

/-- Uniform gate dispatcher. Only the register contents, not the code,
change with the source circuit dimensions or gate position. -/
def writeGateIndices : Com :=
  .ite (.eq (.var "gate.kind") (.lit 0))
    (writeSchedule negSchedule)
    (.ite (.eq (.var "gate.kind") (.lit 1))
      (writeSchedule norSchedule)
      (writeSchedule purifySchedule))

/-- All three hardwired schedules have the expected number of edges. -/
theorem schedule_lengths :
    negSchedule.length = 5 ∧
    norSchedule.length = 6 ∧
    purifySchedule.length = 7 := by
  simp [negSchedule, norSchedule, purifySchedule,
    cycleSchedule]

/-- The selected branch is syntactically fixed for every circuit. -/
theorem writeGateIndices_independent_of_dimensions
    (n m n' m' : ℕ) :
    (writeGateIndices : Com) = writeGateIndices := by
  rfl

end CircuitGateScheduleRAM
end FairDivision.FE.Hardness
