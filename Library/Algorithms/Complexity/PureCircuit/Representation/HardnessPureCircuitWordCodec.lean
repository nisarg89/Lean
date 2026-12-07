import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource
import ArithmeticPrograms.Rational.RationalDimensionStream
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A concrete Boolean word for finite Pure-Circuits

This codec writes two length-prefixed binary dimensions, followed by one
framed record per gate in index order. A record has a two-bit gate-kind
code and a framed binary field for each wire index. The prefix parser is
total on arbitrary input words and rejects malformed/truncated records or
out-of-range indices. Its exact round trip is proved below.

This is a representation theorem. It does not certify polynomial machine
runtime for the encoder, parser, or the later fanout transformer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Encode a bounded wire index using FE's existing self-delimiting binary
natural-number field. -/
def pureWireIndexBits {n : ℕ} (u : Fin n) : List Bool :=
  FairDivision.FE.lengthPrefixedNatBits u.val

/-- Parse a bounded wire index, preserving the remaining bitstream. -/
def decodePureWireIndexPrefix (n : ℕ) (bits : List Bool) :
    Option (Fin n × List Bool) := do
  let (k, rest) ← FairDivision.FE.decodeLengthPrefixedNatPrefix bits
  if h : k < n then
    pure (⟨k, h⟩, rest)
  else
    none

/-- A genuine bounded index is read back exactly, with any tail intact. -/
theorem decodePureWireIndexPrefix_append {n : ℕ}
    (u : Fin n) (tail : List Bool) :
    decodePureWireIndexPrefix n (pureWireIndexBits u ++ tail) =
      some (u, tail) := by
  simp [decodePureWireIndexPrefix, pureWireIndexBits,
    FairDivision.FE.decodeLengthPrefixedNatPrefix_append, u.isLt]

/-- The three gate kinds use `00`, `01`, and `10`; `11` is invalid. -/
def pureGateBits {n : ℕ} : PureGate n → List Bool
  | .neg u v =>
      [false, false] ++ pureWireIndexBits u ++ pureWireIndexBits v
  | .nor u v w =>
      [false, true] ++ pureWireIndexBits u ++
        pureWireIndexBits v ++ pureWireIndexBits w
  | .purify u v w =>
      [true, false] ++ pureWireIndexBits u ++
        pureWireIndexBits v ++ pureWireIndexBits w

/-- Parse one gate record over the declared wire range. -/
def decodePureGatePrefix (n : ℕ) (bits : List Bool) :
    Option (PureGate n × List Bool) :=
  match bits with
  | false :: false :: rest => do
      let (u, rest) ← decodePureWireIndexPrefix n rest
      let (v, rest) ← decodePureWireIndexPrefix n rest
      pure (.neg u v, rest)
  | false :: true :: rest => do
      let (u, rest) ← decodePureWireIndexPrefix n rest
      let (v, rest) ← decodePureWireIndexPrefix n rest
      let (w, rest) ← decodePureWireIndexPrefix n rest
      pure (.nor u v w, rest)
  | true :: false :: rest => do
      let (u, rest) ← decodePureWireIndexPrefix n rest
      let (v, rest) ← decodePureWireIndexPrefix n rest
      let (w, rest) ← decodePureWireIndexPrefix n rest
      pure (.purify u v w, rest)
  | _ => none

/-- One encoded gate is parsed exactly, leaving the next records intact. -/
theorem decodePureGatePrefix_append {n : ℕ}
    (g : PureGate n) (tail : List Bool) :
    decodePureGatePrefix n (pureGateBits g ++ tail) =
      some (g, tail) := by
  cases g <;>
    simp [pureGateBits, decodePureGatePrefix,
      decodePureWireIndexPrefix_append, List.append_assoc]

/-- Encode a gate table in `Fin` index order. -/
def pureGateTableBits (n : ℕ) :
    (G : ℕ) → (Fin G → PureGate n) → List Bool
  | 0, _ => []
  | G + 1, gate =>
      pureGateBits (gate 0) ++ pureGateTableBits n G (Fin.tail gate)

/-- Parse exactly `G` gate records into a finite indexed table. -/
def decodePureGateTable (n : ℕ) :
    (G : ℕ) → List Bool →
      Option ((Fin G → PureGate n) × List Bool)
  | 0, bits => some (Fin.elim0, bits)
  | G + 1, bits => do
      let (head, rest) ← decodePureGatePrefix n bits
      let (tail, remaining) ← decodePureGateTable n G rest
      pure (Fin.cons head tail, remaining)

/-- An encoded finite gate table is parsed exactly, including `G = 0`. -/
theorem decodePureGateTable_append (n G : ℕ)
    (gate : Fin G → PureGate n) (tail : List Bool) :
    decodePureGateTable n G (pureGateTableBits n G gate ++ tail) =
      some (gate, tail) := by
  induction G generalizing tail with
  | zero =>
      have hgate : gate = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst gate
      simp [pureGateTableBits, decodePureGateTable]
  | succ G ih =>
      simpa [pureGateTableBits, decodePureGateTable,
        decodePureGatePrefix_append, List.append_assoc,
        ih, Fin.cons_self_tail] 

/-- A circuit with dynamically decoded wire and gate dimensions. -/
abbrev PackedPureCircuit : Type :=
  Σ n : ℕ, Σ G : ℕ, PureCircuit n G

/-- Complete framed bitstream of a finite Pure-Circuit. -/
def pureCircuitBits {n G : ℕ} (C : PureCircuit n G) : List Bool :=
  FairDivision.FE.lengthPrefixedNatBits n ++
    FairDivision.FE.lengthPrefixedNatBits G ++
      pureGateTableBits n G C.gate

/-- Parse a framed circuit prefix and return the unused suffix. -/
def decodePureCircuitPrefix (bits : List Bool) :
    Option (PackedPureCircuit × List Bool) := do
  let (n, rest) ← FairDivision.FE.decodeLengthPrefixedNatPrefix bits
  let (G, rest) ← FairDivision.FE.decodeLengthPrefixedNatPrefix rest
  let (gate, rest) ← decodePureGateTable n G rest
  pure (⟨n, G, ⟨gate⟩⟩, rest)

/-- The circuit prefix parser recovers every genuine circuit exactly. -/
theorem decodePureCircuitPrefix_append {n G : ℕ}
    (C : PureCircuit n G) (tail : List Bool) :
    decodePureCircuitPrefix (pureCircuitBits C ++ tail) =
      some ((⟨n, G, C⟩ : PackedPureCircuit), tail) := by
  cases C with
  | mk gate =>
      simp [decodePureCircuitPrefix, pureCircuitBits,
        FairDivision.FE.decodeLengthPrefixedNatPrefix_append,
        decodePureGateTable_append, List.append_assoc]

/-- A standalone circuit word must end exactly after its declared gate
records; malformed or trailing data is rejected. -/
def decodePureCircuitWord (bits : List Bool) :
    Option PackedPureCircuit := do
  let (C, rest) ← decodePureCircuitPrefix bits
  if rest.isEmpty then some C else none

/-- The standalone word parser accepts and recovers every encoded circuit. -/
theorem decodePureCircuitWord_roundtrip {n G : ℕ}
    (C : PureCircuit n G) :
    decodePureCircuitWord (pureCircuitBits C) =
      some (⟨n, G, C⟩ : PackedPureCircuit) := by
  have hp : decodePureCircuitPrefix (pureCircuitBits C) =
      some ((⟨n, G, C⟩ : PackedPureCircuit), []) := by
    simpa using decodePureCircuitPrefix_append C []
  simp [decodePureCircuitWord, hp]

end FairDivision.FE.Hardness
