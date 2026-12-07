import ArithmeticPrograms.Machines.FiniteWordTransducerTM2
import Lax759944.BinaryWordEncoding
import Mathlib.Tactic

/-!
# Boolean tape codecs for the actual Lax symbol machines

Two bits encode one of the three Lax tape symbols. The fourth pair decodes
to a separator and an unmatched final bit is ignored, making the decoder
total. The separate natural-bit decoder removes the exact Lax encoding of
zero/one output words and returns their original Boolean word. All codecs
are instances of the same proved finite-state transducer compiler.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.BooleanWordCodecsTM2

open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteWordTransducerTM2
open FairDivision.Optimization.FiniteTM2

/-- A fixed two-bit tape-symbol code. -/
def symbolBits : Symbol → List Bool
  | .separator => [false, false]
  | .zero => [false, true]
  | .one => [true, false]

def pairSymbol : Bool → Bool → Symbol
  | false, false => .separator
  | false, true => .zero
  | true, false => .one
  | true, true => .separator

def encoder : Transducer Unit Symbol Bool where
  initial := ()
  step _ a := ((), symbolBits a)
  finish _ := []
  slots := 2

def decoder : Transducer (Option Bool) Bool Symbol where
  initial := none
  step
    | none, b => (some b, [])
    | some a, b => (none, [pairSymbol a b])
  finish _ := []
  slots := 1

def encodeSymbols (word : List Symbol) : List Bool := word.flatMap symbolBits

def decodeSymbols (word : List Bool) : List Symbol := decoder.output word

theorem encoder_output (word : List Symbol) : encoder.output word = encodeSymbols word := by
  induction word with
  | nil => rfl
  | cons a rest ih =>
      cases a <;>
        simp_all [Transducer.output, Transducer.outputFrom, encoder,
          encodeSymbols, symbolBits]

@[simp] theorem decodeSymbols_encode (word : List Symbol) :
    decodeSymbols (encodeSymbols word) = word := by
  induction word with
  | nil => rfl
  | cons a rest ih =>
      cases a <;>
        simp_all [decodeSymbols, encodeSymbols, symbolBits, decoder,
          Transducer.output, Transducer.outputFrom, pairSymbol]

theorem encodeSymbols_length (word : List Symbol) :
    (encodeSymbols word).length = 2 * word.length := by
  induction word with
  | nil => rfl
  | cons a rest ih =>
      change (symbolBits a ++ encodeSymbols rest).length = 2 * (rest.length + 1)
      rw [List.length_append, ih]
      cases a <;> simp only [symbolBits, List.length_cons, List.length_nil] <;> omega

theorem encodeSymbols_finitePolytime :
    FinitePolytime (id : List Symbol → List Symbol)
      (id : List Bool → List Bool) encodeSymbols := by
  have heq : encoder.output = encodeSymbols := funext encoder_output
  rw [← heq]
  exact encoder.finitePolytime

theorem decodeSymbols_finitePolytime :
    FinitePolytime (id : List Bool → List Bool)
      (id : List Symbol → List Symbol) decodeSymbols := decoder.finitePolytime

/-- The literal zero/one natural-word list emitted by the physical labeler. -/
def naturalBits (word : List Bool) : List ℕ :=
  word.map (fun b => if b then 1 else 0)

/-- A pending natural word emits when its next separator arrives, or at EOF.
Only the exact zero/one case is used by the FE output agreement theorem. -/
def naturalBitDecoder : Transducer (Option Bool) Symbol Bool where
  initial := none
  step
    | pending, .separator => (some false, pending.toList)
    | pending, .one => (pending.map (fun _ => true), [])
    | pending, .zero => (pending, [])
  finish pending := pending.toList
  slots := 1

def decodeNaturalBits (word : List Symbol) : List Bool :=
  naturalBitDecoder.output word

private theorem naturalBitDecoder_from (pending : Option Bool) (word : List Bool) :
    naturalBitDecoder.outputFrom pending (encode (naturalBits word)) =
      pending.toList ++ word := by
  induction word generalizing pending with
  | nil => cases pending <;> rfl
  | cons b rest ih =>
      have htake : pending.toList.take 1 = pending.toList := by
        cases pending <;> rfl
      cases b with
      | false =>
          change pending.toList.take 1 ++
            naturalBitDecoder.outputFrom (some false) (encode (naturalBits rest)) =
              pending.toList ++ false :: rest
          rw [htake]
          exact congrArg (fun suffix : List Bool => pending.toList ++ suffix)
            (ih (some false))
      | true =>
          change pending.toList.take 1 ++
            naturalBitDecoder.outputFrom (some true) (encode (naturalBits rest)) =
              pending.toList ++ true :: rest
          rw [htake]
          exact congrArg (fun suffix : List Bool => pending.toList ++ suffix)
            (ih (some true))

@[simp] theorem decodeNaturalBits_encode (word : List Bool) :
    decodeNaturalBits (encode (naturalBits word)) = word := by
  simpa [decodeNaturalBits, Transducer.output, naturalBitDecoder]
    using naturalBitDecoder_from none word

theorem decodeNaturalBits_finitePolytime :
    FinitePolytime (id : List Symbol → List Symbol)
      (id : List Bool → List Bool) decodeNaturalBits :=
  naturalBitDecoder.finitePolytime

end FairDivision.Optimization.BooleanWordCodecsTM2
