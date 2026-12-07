/-
Copyright (c) 2025 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
public import Complexitylib.Circuits.Encoding.Internal.Codec

/-! The existing public exact raw-circuit codec wrapper has one focused owner.
Encoding publicly reexports it. The evaluator requires this codec statement,
not circuit construction, formula compilation or fixed-width conversion. -/

public section
namespace Complexity.CircuitCode.RawCircuit

/-- Exact decoding succeeds precisely on canonical raw-circuit encodings. -/
theorem decode?_eq_some_iff (bits : List Bool) (circuit : RawCircuit) :
    decode? bits = some circuit ↔ bits = circuit.encode :=
  decode?_eq_some_iff_internal bits circuit

end Complexity.CircuitCode.RawCircuit
