import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordTransform
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Pure-Circuit answer words and fanout answer decoding

A three-valued wire assignment is a fixed-length sequence of two-bit
records. The fourth record `11` is invalid. The decoder rejects truncated
and trailing data. Given the raw circuit, the fanout decoder reads a target
answer word and selects the old-wire values through the concrete wire code.
It does not check whether the target assignment satisfies its circuit;
that premise belongs to the soundness theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Fixed two-bit code for each Pure-Circuit wire value. -/
def pureValueBits : PureValue → List Bool
  | .zero => [false, false]
  | .one => [false, true]
  | .garbage => [true, false]

/-- Read one three-valued wire, retaining any following records. -/
def decodePureValuePrefix : List Bool → Option (PureValue × List Bool)
  | false :: false :: rest => some (.zero, rest)
  | false :: true :: rest => some (.one, rest)
  | true :: false :: rest => some (.garbage, rest)
  | _ => none

/-- Each value record parses back exactly. -/
theorem decodePureValuePrefix_append (v : PureValue) (tail : List Bool) :
    decodePureValuePrefix (pureValueBits v ++ tail) = some (v, tail) := by
  cases v <;> simp [pureValueBits, decodePureValuePrefix]

/-- Serialize an indexed assignment in increasing wire order. -/
def pureAssignmentBits :
    (n : ℕ) → (Fin n → PureValue) → List Bool
  | 0, _ => []
  | n + 1, x => pureValueBits (x 0) ++
      pureAssignmentBits n (Fin.tail x)

/-- Parse exactly `n` consecutive value records. -/
def decodePureAssignmentPrefix :
    (n : ℕ) → List Bool →
      Option ((Fin n → PureValue) × List Bool)
  | 0, bits => some (Fin.elim0, bits)
  | n + 1, bits => do
      let (head, rest) ← decodePureValuePrefix bits
      let (tail, remaining) ← decodePureAssignmentPrefix n rest
      pure (Fin.cons head tail, remaining)

/-- Assignment parsing is an exact left inverse of serialization. -/
theorem decodePureAssignmentPrefix_append (n : ℕ)
    (x : Fin n → PureValue) (tail : List Bool) :
    decodePureAssignmentPrefix n (pureAssignmentBits n x ++ tail) =
      some (x, tail) := by
  induction n generalizing tail with
  | zero =>
      have hx : x = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst x
      simp [pureAssignmentBits, decodePureAssignmentPrefix]
  | succ n ih =>
      simpa [pureAssignmentBits, decodePureAssignmentPrefix,
        decodePureValuePrefix_append, List.append_assoc,
        ih, Fin.cons_self_tail]

/-- Parse one complete answer word, rejecting trailing bits. -/
def decodePureAssignmentWord (n : ℕ) (bits : List Bool) :
    Option (Fin n → PureValue) := do
  let (x, rest) ← decodePureAssignmentPrefix n bits
  if rest.isEmpty then some x else none

/-- A serialized assignment is accepted exactly. -/
theorem decodePureAssignmentWord_roundtrip (n : ℕ)
    (x : Fin n → PureValue) :
    decodePureAssignmentWord n (pureAssignmentBits n x) = some x := by
  have hp : decodePureAssignmentPrefix n (pureAssignmentBits n x) =
      some (x, []) := by
    simpa using decodePureAssignmentPrefix_append n x []
  simp [decodePureAssignmentWord, hp]

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Canonical Boolean words denoting satisfying assignments of this
particular finite circuit. This relation fixes both the word format and the
mathematical gate semantics. -/
def IsSolutionWord (bits : List Bool) : Prop :=
  ∃ x : Fin n → PureValue,
    bits = pureAssignmentBits n x ∧ C.IsSolution x

/-- Read an expanded-circuit answer and serialize its raw old-wire
restriction. The output is absent if the expanded answer word is malformed. -/
def pureFanoutAnswerWordDecode (bits : List Bool) :
    Option (List Bool) := do
  let x ← decodePureAssignmentWord C.fanoutClosedWireCount bits
  pure <| pureAssignmentBits n (fun u =>
    x ((C.closedWireCode C.slotCode) (C.oldTag u)))

/-- The concrete answer decoder returns precisely the old-wire values. -/
theorem pureFanoutAnswerWordDecode_on_assignment
    (x : Fin C.fanoutClosedWireCount → PureValue) :
    C.pureFanoutAnswerWordDecode
        (pureAssignmentBits C.fanoutClosedWireCount x) =
      some (pureAssignmentBits n (fun u =>
        x ((C.closedWireCode C.slotCode) (C.oldTag u)))) := by
  simp [pureFanoutAnswerWordDecode,
    decodePureAssignmentWord_roundtrip]

/-- Every solution word of the expanded circuit decodes to a solution
word of the raw circuit. This states both the exact decoded word and its
semantic validity. -/
theorem pureFanoutAnswerWordDecode_sound
    (hC : C.ProducerWellFormed)
    (x : Fin C.fanoutClosedWireCount → PureValue)
    (hx : C.closedCircuit.IsSolution x) :
    ∃ y : Fin n → PureValue,
      C.pureFanoutAnswerWordDecode
          (pureAssignmentBits C.fanoutClosedWireCount x) =
        some (pureAssignmentBits n y) ∧
      C.IsSolution y := by
  refine ⟨(fun u =>
    x ((C.closedWireCode C.slotCode) (C.oldTag u))),
    C.pureFanoutAnswerWordDecode_on_assignment x, ?_⟩
  exact C.closedCircuit_solution_decodes hC x hx

end PureCircuit
end FairDivision.FE.Hardness
