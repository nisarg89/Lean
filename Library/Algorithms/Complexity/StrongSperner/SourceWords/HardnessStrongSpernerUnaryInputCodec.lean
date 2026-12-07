import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitSource
import Mathlib.Tactic

/-!
# Unary-size public StrongSperner circuit word

The paper's source has polynomial size in the numerical side length M.
The public format therefore gives N, M, the gate count, and gate/output
addresses in unary. Seven fixed gate tags cover the Boolean circuit
language. Parsing is total on arbitrary words and checks scope before
returning a StrongSpernerCircuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryInputCodec

/-- A self-delimiting unary natural field. -/
def unaryNatBits (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-- Total parser for one unary field. -/
def decodeUnaryNatPrefix : List Bool →
    Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => do
      let (k, tail) ← decodeUnaryNatPrefix rest
      some (k + 1, tail)

theorem decodeUnaryNatPrefix_append
    (k : ℕ) (tail : List Bool) :
    decodeUnaryNatPrefix
      (unaryNatBits k ++ tail) =
      some (k, tail) := by
  induction k with
  | zero => simp [unaryNatBits, decodeUnaryNatPrefix]
  | succ k ih =>
      have hTail : decodeUnaryNatPrefix (List.replicate k true ++ false :: tail) =
          some (k, tail) := by
        simpa only [unaryNatBits, List.append_assoc, List.singleton_append] using ih
      simp [unaryNatBits, decodeUnaryNatPrefix,
        List.replicate_succ, List.append_assoc, hTail]

def unaryFinBits {n : ℕ} (i : Fin n) : List Bool :=
  unaryNatBits i.val

def decodeUnaryFinPrefix (n : ℕ) (word : List Bool) :
    Option (Fin n × List Bool) := do
  let (k, tail) ← decodeUnaryNatPrefix word
  if h : k < n then some (⟨k, h⟩, tail)
  else none

theorem decodeUnaryFinPrefix_append
    {n : ℕ} (i : Fin n) (tail : List Bool) :
    decodeUnaryFinPrefix n
      (unaryFinBits i ++ tail) =
      some (i, tail) := by
  simp [decodeUnaryFinPrefix, unaryFinBits,
    decodeUnaryNatPrefix_append, i.isLt]

/-- Seven gate kinds use `000` through `110`; `111` is rejected. -/
def boolGateBits
    {inputs gates : ℕ} :
    FairDivision.FE.BoolGate inputs gates → List Bool
  | .input i =>
      [false, false, false] ++ unaryFinBits i
  | .constant false =>
      [false, false, true]
  | .constant true =>
      [false, true, false]
  | .negate i =>
      [false, true, true] ++ unaryFinBits i
  | .conj i j =>
      [true, false, false] ++
        unaryFinBits i ++ unaryFinBits j
  | .disj i j =>
      [true, false, true] ++
        unaryFinBits i ++ unaryFinBits j
  | .exclusiveOr i j =>
      [true, true, false] ++
        unaryFinBits i ++ unaryFinBits j

def decodeBoolGatePrefix
    (inputs gates : ℕ) (word : List Bool) :
    Option (FairDivision.FE.BoolGate inputs gates × List Bool) :=
  match word with
  | false :: false :: false :: rest => do
      let (i, tail) ← decodeUnaryFinPrefix inputs rest
      some (.input i, tail)
  | false :: false :: true :: rest =>
      some (.constant false, rest)
  | false :: true :: false :: rest =>
      some (.constant true, rest)
  | false :: true :: true :: rest => do
      let (i, tail) ← decodeUnaryFinPrefix gates rest
      some (.negate i, tail)
  | true :: false :: false :: rest => do
      let (i, tail) ← decodeUnaryFinPrefix gates rest
      let (j, tail) ← decodeUnaryFinPrefix gates tail
      some (.conj i j, tail)
  | true :: false :: true :: rest => do
      let (i, tail) ← decodeUnaryFinPrefix gates rest
      let (j, tail) ← decodeUnaryFinPrefix gates tail
      some (.disj i j, tail)
  | true :: true :: false :: rest => do
      let (i, tail) ← decodeUnaryFinPrefix gates rest
      let (j, tail) ← decodeUnaryFinPrefix gates tail
      some (.exclusiveOr i j, tail)
  | _ => none

theorem decodeBoolGatePrefix_append
    {inputs gates : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (tail : List Bool) :
    decodeBoolGatePrefix inputs gates
      (boolGateBits gate ++ tail) =
      some (gate, tail) := by
  cases gate with
  | input i =>
      simp [boolGateBits, decodeBoolGatePrefix,
        decodeUnaryFinPrefix_append]
  | constant b =>
      cases b <;>
        simp [boolGateBits, decodeBoolGatePrefix]
  | negate i =>
      simp [boolGateBits, decodeBoolGatePrefix,
        decodeUnaryFinPrefix_append]
  | conj i j =>
      simp [boolGateBits, decodeBoolGatePrefix,
        decodeUnaryFinPrefix_append, List.append_assoc]
  | disj i j =>
      simp [boolGateBits, decodeBoolGatePrefix,
        decodeUnaryFinPrefix_append, List.append_assoc]
  | exclusiveOr i j =>
      simp [boolGateBits, decodeBoolGatePrefix,
        decodeUnaryFinPrefix_append, List.append_assoc]

/-- Fin-indexed gate records are serialized in address order.
The total address space stays fixed while the remaining count falls. -/
def boolGatePrefixBits (inputs total : ℕ) :
    (count : ℕ) →
      (Fin count → FairDivision.FE.BoolGate inputs total) →
      List Bool
  | 0, _ => []
  | count + 1, table =>
      boolGateBits (table 0) ++
        boolGatePrefixBits inputs total count
          (Fin.tail table)

def boolGateTableBits (inputs gates : ℕ)
    (table : Fin gates →
      FairDivision.FE.BoolGate inputs gates) : List Bool :=
  boolGatePrefixBits inputs gates gates table

/-- Parse exactly `gates` records, retaining the unused suffix. -/
def decodeBoolGatePrefixTable (inputs total : ℕ) :
    (count : ℕ) → List Bool →
      Option ((Fin count →
        FairDivision.FE.BoolGate inputs total) × List Bool)
  | 0, rest => some (Fin.elim0, rest)
  | count + 1, rest => do
      let (head, rest) ←
        decodeBoolGatePrefix inputs total rest
      let (tail, rest) ←
        decodeBoolGatePrefixTable inputs total count rest
      some (Fin.cons head tail, rest)

def decodeBoolGateTable (inputs gates : ℕ)
    (word : List Bool) :
    Option ((Fin gates →
      FairDivision.FE.BoolGate inputs gates) × List Bool) :=
  decodeBoolGatePrefixTable inputs gates gates word

/-- The fixed total gate-address range is retained by the induction. -/
theorem decodeBoolGatePrefixTable_append
    (inputs total count : ℕ)
    (table : Fin count →
      FairDivision.FE.BoolGate inputs total)
    (tail : List Bool) :
    decodeBoolGatePrefixTable inputs total count
      (boolGatePrefixBits inputs total count table ++ tail) =
      some (table, tail) := by
  induction count generalizing tail with
  | zero =>
      have htable : table = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst table
      simp [boolGatePrefixBits, decodeBoolGatePrefixTable]
  | succ k ih =>
      simpa [boolGatePrefixBits,
        decodeBoolGatePrefixTable,
        decodeBoolGatePrefix_append,
        List.append_assoc, ih,
        Fin.cons_self_tail]

/-- A gate table's own stream is parsed back exactly. -/
theorem decodeBoolGateTable_append
    (inputs gates : ℕ)
    (table : Fin gates →
      FairDivision.FE.BoolGate inputs gates)
    (tail : List Bool) :
    decodeBoolGateTable inputs gates
      (boolGateTableBits inputs gates table ++ tail) =
      some (table, tail) := by
  simpa [decodeBoolGateTable,
    boolGateTableBits] using
    decodeBoolGatePrefixTable_append
      inputs gates gates table tail

/-- Output-gate addresses follow the gate table. -/
def boolOutputBits (outputs gates : ℕ)
    (output : Fin outputs → Fin gates) : List Bool :=
  (List.ofFn output).flatMap unaryFinBits

def decodeBoolOutputPrefixTable (gates : ℕ) :
    (count : ℕ) → List Bool →
      Option ((Fin count → Fin gates) × List Bool)
  | 0, rest => some (Fin.elim0, rest)
  | count + 1, rest => do
      let (head, rest) ← decodeUnaryFinPrefix gates rest
      let (tail, rest) ←
        decodeBoolOutputPrefixTable gates count rest
      some (Fin.cons head tail, rest)

def decodeBoolOutputTable (outputs gates : ℕ)
    (word : List Bool) :
    Option ((Fin outputs → Fin gates) × List Bool) :=
  decodeBoolOutputPrefixTable gates outputs word

theorem decodeBoolOutputTable_append
    (outputs gates : ℕ)
    (output : Fin outputs → Fin gates)
    (tail : List Bool) :
    decodeBoolOutputTable outputs gates
      (boolOutputBits outputs gates output ++ tail) =
      some (output, tail) := by
  induction outputs generalizing tail with
  | zero =>
      have houtput : output = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst output
      simp [boolOutputBits,
        decodeBoolOutputTable, decodeBoolOutputPrefixTable]
  | succ k ih =>
      have htable :
          boolOutputBits (k + 1) gates output =
            unaryFinBits (output 0) ++
              boolOutputBits k gates
                (Fin.tail output) := by
        simp only [boolOutputBits, List.ofFn_succ, List.flatMap_cons] <;> rfl
      have hTail : decodeBoolOutputPrefixTable gates k
          (boolOutputBits k gates (Fin.tail output) ++ tail) =
          some (Fin.tail output, tail) := ih (Fin.tail output) tail
      simp [decodeBoolOutputTable,
        decodeBoolOutputPrefixTable, htable,
        decodeUnaryFinPrefix_append,
        List.append_assoc, hTail,
        Fin.cons_self_tail]

/-- A public typed source has unary dimensions and finite gate/output
tables. Its side length is charged linearly in the word length. -/
def strongSpernerCircuitBits
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : List Bool :=
  unaryNatBits N ++ unaryNatBits M ++
    unaryNatBits gates ++
      boolGateTableBits (N * Nat.size M) gates
        C.circuit.gate ++
      boolOutputBits N gates C.circuit.output

abbrev PackedStrongSpernerCircuit : Type :=
  Σ N : ℕ, Σ M : ℕ, Σ gates : ℕ,
    StrongSpernerCircuit N M gates

/-- The existing scope predicate is a finite conjunction of decidable
back-reference tests; keep this parser's decision computational. -/
local instance gateWellScopedDecidable {inputs gates : ℕ} (i : Fin gates)
    (gate : FairDivision.FE.BoolGate inputs gates) : Decidable (gate.WellScoped i) := by
  cases gate <;> simp only [FairDivision.FE.BoolGate.WellScoped] <;> infer_instance

local instance circuitWellScopedDecidable {inputs outputs gates : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates) : Decidable C.WellScoped := by
  unfold FairDivision.FE.BoolCircuit.WellScoped
  infer_instance

/-- Total standalone parser; it also checks the Boolean circuit's
straight-line scope promise. -/
def decodeStrongSpernerCircuitWord
    (word : List Bool) :
    Option PackedStrongSpernerCircuit := do
  let (N, rest) ← decodeUnaryNatPrefix word
  let (M, rest) ← decodeUnaryNatPrefix rest
  let (gates, rest) ← decodeUnaryNatPrefix rest
  let (table, rest) ←
    decodeBoolGateTable (N * Nat.size M) gates rest
  let (outputs, rest) ←
    decodeBoolOutputTable N gates rest
  if rest.isEmpty then
    let raw : FairDivision.FE.BoolCircuit
      (N * Nat.size M) N gates :=
      ⟨table, outputs⟩
    if h : raw.WellScoped then
      some ⟨N, M, gates, ⟨raw, h⟩⟩
    else none
  else none

/-- Every typed source word decodes to its original scoped circuit. -/
theorem decodeStrongSpernerCircuitWord_roundtrip
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    decodeStrongSpernerCircuitWord
      (strongSpernerCircuitBits C) =
        some (⟨N, M, gates, C⟩ :
          PackedStrongSpernerCircuit) := by
  cases C with
  | mk circuit hScoped =>
      cases circuit with
      | mk table outputs =>
          have hOutputs : decodeBoolOutputTable N gates
              (boolOutputBits N gates outputs) = some (outputs, []) := by
            simpa only [List.append_nil] using
              decodeBoolOutputTable_append N gates outputs []
          simp [decodeStrongSpernerCircuitWord,
            strongSpernerCircuitBits,
            decodeUnaryNatPrefix_append,
            decodeBoolGateTable_append,
            hOutputs, List.append_assoc, hScoped]

/-- The public input physically contains all three unary dimensions. -/
theorem dimensions_le_word_length
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    N + M + gates + 3 ≤
      (strongSpernerCircuitBits C).length := by
  simp only [strongSpernerCircuitBits, unaryNatBits,
    List.length_append, List.length_replicate, List.length_singleton]
  omega

end StrongSpernerUnaryInputCodec
end FairDivision.FE.Hardness
