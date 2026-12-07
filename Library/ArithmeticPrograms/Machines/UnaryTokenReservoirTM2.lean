import ArithmeticPrograms.Machines.FiniteWordTransducerTM2
import ArithmeticPrograms.Machines.FinitePointwiseRuntime
import Lax759944.BinaryWordEncoding

/-!
# Literal binary reservoir from zero-word tokens

The RAM producer emits W zeros using small registers. Their canonical tape
is W separators. This fixed finite-state machine changes it to the literal
canonical word for 2^W, in linear tape time, with no wide RAM computation.
The separator begins a natural word in the pinned encoding.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UnaryTokenReservoirTM2

open Turing Lax218471Proofs Polynomial
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteWordTransducerTM2
open FairDivision.Optimization.FinitePointwiseRuntime

/-- `true` means no token has yet been encountered. The first token emits
its leading separator as well as one zero digit; a zero-token input gets
its separator from the final suffix. -/
def codec : Transducer Bool Symbol Symbol where
  initial := true
  step fresh _ := if fresh then (false, [.separator, .zero]) else (false, [.zero])
  finish fresh := if fresh then [.separator, .one] else [.one]
  slots := 2

private theorem outputFrom_used (W : ℕ) :
    codec.outputFrom false (List.replicate W .separator) =
      List.replicate W .zero ++ [.one] := by
  induction W with
  | zero => simp [Transducer.outputFrom, codec]
  | succ W ih =>
      simpa [Transducer.outputFrom, codec, List.replicate_succ,
        List.append_assoc] using congrArg (List.cons Symbol.zero) ih

private theorem bits_two_pow (W : ℕ) :
    (2 ^ W).bits = List.replicate W false ++ [true] := by
  induction W with
  | zero => simp
  | succ W ih =>
      rw [pow_succ, Nat.mul_comm, Nat.bit0_bits _ (by positivity), ih]
      simp [List.replicate_succ]

theorem encode_zero_tokens (W : ℕ) :
    encode (List.replicate W 0) = List.replicate W .separator := by
  induction W with
  | zero => rfl
  | succ W ih =>
      rw [List.replicate_succ, List.replicate_succ]
      change Symbol.separator :: encode (List.replicate W 0) = _
      rw [ih]

/-- Exact natural-word agreement, including W=0 and its reservoir value 1. -/
theorem output_tokens (W : ℕ) :
    codec.output (encode (List.replicate W 0)) = encode [2 ^ W] := by
  rw [encode_zero_tokens]
  cases W with
  | zero => simp [Transducer.output, Transducer.outputFrom, codec, encode, encodeNat]
  | succ W =>
      rw [show List.replicate (W + 1) Symbol.separator =
        .separator :: List.replicate W .separator by simp [List.replicate_succ]]
      have h := outputFrom_used W
      simp [Transducer.output, Transducer.outputFrom, codec,
        encode, encodeNat, bits_two_pow, List.replicate_succ, List.map_append]
      exact h

/-- One concrete finite machine chosen before W, with its actual linear
clock. Its finite control stores only a Boolean and one held symbol. -/
noncomputable def computer : Computer
    (fun W : ℕ => encode (List.replicate W 0)) encode
    (fun W => [2 ^ W]) (fun W => 3 * W + 5) where
  tm := codec.machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  workingAlphabetFinite := fun k => by
    change Fintype (Transducer.Alphabet (A := Symbol) (B := Symbol) k)
    cases k <;> dsimp [Transducer.Alphabet] <;> infer_instance
  outputsFun W := by
    apply Classical.choice
    obtain ⟨steps, hTime, hRun⟩ := codec.run (encode (List.replicate W 0))
    refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
    · have mapInvRefl {X : Type} (xs : List X) : xs.map (Equiv.refl X).invFun = xs := List.map_id xs
      change (flip bind codec.machine.step)^[steps]
          (some (initList codec.machine ((encode (List.replicate W 0)).map (Equiv.refl Symbol).invFun))) =
          some (haltList codec.machine ((encode [2^W]).map (Equiv.refl Symbol).invFun))
      have start := congrArg (fun xs : List Symbol => (flip bind codec.machine.step)^[steps]
        (some (initList codec.machine xs))) (mapInvRefl (encode (List.replicate W 0)))
      have done := congrArg (fun xs : List Symbol => some (haltList codec.machine xs))
        ((output_tokens W).trans (mapInvRefl (encode [2^W])).symm)
      exact start.trans (hRun.iterate.trans done)
    · simpa [Transducer.time, codec, encode_zero_tokens] using hTime

end FairDivision.Optimization.UnaryTokenReservoirTM2
