import ArithmeticPrograms.Machines.UniformMixedRulerTokensTM2
import ArithmeticPrograms.Machines.MixedRulerReservoirTM2

/-!
# One runtime-n actual reservoir-padding computer

This uses the same literal source-retaining copier, zero-token binary codec,
and absolute header computer as the fixed-parameter convenience interface.
Its token machine reads both dimensions, including the n-dependent exponent,
from its actual source tape. Thus one finite machine serves all n and m.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformMixedRulerReservoirTM2

open Lax759944.BinaryWordEncoding Polynomial FinitePointwiseRuntime
open UniformMixedRulerTokensRAM
open MixedRulerReservoirTM2 (HeaderInput headerWords headerComputer headerPolynomial)

noncomputable def reservoirComputer (ni mi C a d : ℕ) : Computer
    (fun input : Input ni mi => encode input.1) encode
    (fun input => [2 ^ ruler C a d input])
    (fun input => UniformMixedRulerTokensTM2.time ni mi C a d input +
      5 * ruler C a d input + 7) := by
  let tokens : Computer (fun input : Input ni mi => encode input.1)
      (fun W : ℕ => encode (List.replicate W 0)) (ruler C a d)
      (UniformMixedRulerTokensTM2.time ni mi C a d) :=
    (UniformMixedRulerTokensTM2.computer ni mi C a d).changeOutput (fun _ => rfl)
  let composed := FinitePointwiseRuntime.compose tokens UnaryTokenReservoirTM2.computer
  apply composed.weaken
  intro input
  simp [tokens, UnaryTokenReservoirTM2.encode_zero_tokens]
  omega

def joined (ni mi C a d : ℕ) (input : Input ni mi) : HeaderInput :=
  ⟨input.1 ++ [2 ^ ruler C a d input], by simp⟩

def outputWords (ni mi C a d : ℕ) (input : Input ni mi) : List ℕ :=
  ImpInputReservoir.paddedWords input.1 (ruler C a d input)

theorem header_joined (ni mi C a d : ℕ) (input : Input ni mi) :
    headerWords (joined ni mi C a d input) = outputWords ni mi C a d input := by
  simp [headerWords, joined, outputWords, ImpInputReservoir.paddedWords]

theorem joined_bits (ni mi C a d : ℕ) (input : Input ni mi) :
    bitSize (joined ni mi C a d input).1 = length input + ruler C a d input + 2 := by
  simp [joined, length, Lax109476Proofs.EncodingSize.bitSize_append,
    Lax759944Proofs.Encoding.bitSize_cons, Nat.size_eq_bits_len, Nat.size_pow]
  omega

noncomputable def time (ni mi C a d : ℕ) (input : Input ni mi) : ℕ :=
  UniformMixedRulerTokensTM2.time ni mi C a d input +
    5 * ruler C a d input + 7 + 31 * length input +
    10 * (ruler C a d input + 2) + 21 +
    headerPolynomial.eval (length input + ruler C a d input + 2) +
    2 * (length input + ruler C a d input + 2) + 2

/-- The full actual padding source, with no n-indexed machine selection. -/
noncomputable def computer (ni mi C a d : ℕ) : Computer
    (fun input : Input ni mi => encode input.1) encode (outputWords ni mi C a d)
    (time ni mi C a d) := by
  let reservoir := reservoirComputer ni mi C a d
  let retained := TypedContextCallPointwise.computer reservoir
  let interpreted : Computer (fun input : Input ni mi => encode input.1)
      (fun h : HeaderInput => encode h.1) (joined ni mi C a d)
      (fun input => UniformMixedRulerTokensTM2.time ni mi C a d input +
        5 * ruler C a d input + 7 + 31 * length input +
        10 * (ruler C a d input + 2) + 21) := by
    have hOutput := retained.changeOutput
      (ed := fun h : HeaderInput => encode h.1) (k := joined ni mi C a d)
      (by intro input; simp [joined, encode, List.flatMap_append])
    apply hOutput.weaken
    intro input
    have hsingle : (encode [2^ruler C a d input]).length=ruler C a d input+2 := by
      change bitSize [2^ruler C a d input]=_
      simp [Lax759944Proofs.Encoding.bitSize_cons,Nat.size_eq_bits_len,Nat.size_pow]
    rw [hsingle]
    rfl
  let complete := FinitePointwiseRuntime.compose interpreted headerComputer
  have hOutput := complete.changeOutput (ed := encode) (k := outputWords ni mi C a d)
    (fun input => congrArg encode (header_joined ni mi C a d input))
  apply hOutput.weaken
  intro input
  change _ + headerPolynomial.eval (bitSize (joined ni mi C a d input).1) + 2*bitSize (joined ni mi C a d input).1+2 ≤ time ni mi C a d input
  rw [joined_bits]
  rfl

noncomputable def bound (R W L : ℕ) : ℕ :=
  UniformMixedRulerTokensTM2.runtimeConstant * R ^ 8 * (W + 1) ^ 2 * (L + 2) ^ 14 +
    40 * L + 20 * W + 100 + headerPolynomial.eval (L + W + 2)

theorem time_le (ni mi C a d : ℕ) (input : Input ni mi) :
    time ni mi C a d input ≤ bound (UniformMixedRulerTokensTM2.parameter ni mi C a d)
      (ruler C a d input) (length input) := by
  have h := UniformMixedRulerTokensTM2.time_le ni mi C a d input
  dsimp only [time, bound]
  omega

noncomputable def boundedComputer (ni mi C a d : ℕ) : Computer
    (fun input : Input ni mi => encode input.1) encode (outputWords ni mi C a d)
    (fun input => bound (UniformMixedRulerTokensTM2.parameter ni mi C a d)
      (ruler C a d input) (length input)) :=
  (computer ni mi C a d).weaken (time_le ni mi C a d)

end FairDivision.Optimization.UniformMixedRulerReservoirTM2
