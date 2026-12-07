/-
Copyright (c) 2025 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
public import Complexitylib.Circuits.Encoding.Defs
public import Complexitylib.Circuits.Family
public import Complexitylib.Encoding.Pairing

/-! Declaration-only tagged circuit-family semantics. Public names and bodies
are unchanged; encoding and machine proofs retain their original owners. -/
@[expose] public section
namespace Complexity
namespace CircuitFamily

/-- Encode the member of an AND/OR circuit family at input length `n`.

The zero-length member is the tag `false` followed by its explicit answer.
Positive lengths use the tag `true` followed by the ordinary circuit code. -/
def encodeAt (F : CircuitFamily Basis.andOr2) : (n : ℕ) → List Bool
  | 0 => [false, F.emptyOutput]
  | n + 1 => true :: CircuitCode.encodeCircuit (F.circuit (n + 1))

end CircuitFamily

namespace CircuitCode

/-- Evaluate a tagged family code on a variable-length input.

The zero tag is accepted only for the empty input and must carry exactly one
answer bit. The positive tag is accepted only for a nonempty input and delegates
to the exact-arity circuit evaluator. -/
def evalFamilyCode (code input : List Bool) : Option Bool :=
  if input.isEmpty then
    match code with
    | [false, answer] => some answer
    | _ => none
  else
    match code with
    | true :: circuitCode => evalCode input.length circuitCode input
    | _ => none

/-- Decode one self-delimiting machine input into a tagged family code and
its argument, then evaluate the code. Malformed outer pairs and malformed
inner circuit codes both return `none`. -/
def evalFamilyPair? (z : List Bool) : Option Bool :=
  (unpair? z).bind fun (code, input) => evalFamilyCode code input

end CircuitCode
end Complexity
