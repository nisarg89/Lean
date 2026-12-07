import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZArbitraryBinaryDecode
import Algorithms.Complexity.WordPrograms.HardnessPublicNatFieldSoundness
import ArithmeticPrograms.WordPrograms.UniformBoundedLoop

/-!
# Actual FP capped readers for arbitrary accepted public natural fields

The existing public natural codec accepts noncanonical binary bodies. Its
positive decoder treats a final zero differently from `Nat.fromBitsLE`.
Appending one high true bit exactly when the final supplied bit is false
reproduces that convention, including an empty positive body. The natural
zero code remains the empty body. The existing certified capped binary
reader then gives an actual FP implementation on every Boolean word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.PublicNaturalFieldFP

open Complexity Complexity.Tactic.PolyTime
open FairDivision.Optimization

abbrev Word := List Bool

/-- Mathlib's positive code has an implicit final high one precisely when
its supplied last bit is false (or the positive body is empty). -/
def positiveBody (bits : Word) : Word :=
  if bits.getD (bits.length - 1) false then bits else bits ++ [true]

/-- The empty natural body is the separate zero constructor. -/
def naturalBody (bits : Word) : Word := if bits.isEmpty then [] else positiveBody bits

private theorem positiveBody_cons_nonempty (b : Bool) (tail : Word) (hTail : tail ≠ []) :
    positiveBody (b :: tail) = b :: positiveBody tail := by
  cases tail with
  | nil => contradiction
  | cons a rest =>
      have hIndex : (b :: a :: rest).length - 1 = rest.length + 1 := by simp
      have hTailIndex : (a :: rest).length - 1 = rest.length := by simp
      simp only [positiveBody, hIndex, hTailIndex, List.getD_cons_succ]
      split <;> rfl

/-- Exact equality on every finite body, without a canonicality condition. -/
theorem positiveBody_value (bits : Word) :
    Nat.fromBitsLE (positiveBody bits) = decodePositiveBits bits := by
  induction bits with
  | nil => simp [positiveBody, decodePositiveBits, Nat.fromBitsLE, Nat.fromBits]
  | cons b tail ih =>
      cases tail with
      | nil => cases b <;> simp [positiveBody, decodePositiveBits, Nat.fromBitsLE, Nat.fromBits]
      | cons a rest =>
          rw [positiveBody_cons_nonempty b (a :: rest) (by simp)]
          cases b <;> simp [Nat.fromBitsLE_cons, decodePositiveBits, ih, two_mul, Nat.add_comm]

/-- The ordinary decoder, including empty zero and padded trailing zeros,
is exactly the value fed to the certified capped binary reader. -/
theorem naturalBody_value (bits : Word) :
    Nat.fromBitsLE (naturalBody bits) = Computability.decodeNat bits := by
  rw [← decodeNaturalBits_eq]
  cases bits with
  | nil => simp [naturalBody, decodeNaturalBits, Nat.fromBitsLE, Nat.fromBits]
  | cons b tail => simp [naturalBody, decodeNaturalBits, positiveBody_value]

@[polytime] theorem positiveBody_mem_FP : positiveBody ∈ FP := by
  have hLast : FPPred (fun bits : Word => bits.getD (bits.length - 1) false = true) :=
    FPPred.getBit id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.const 1))
  unfold positiveBody
  polytime

@[polytime] theorem naturalBody_mem_FP : naturalBody ∈ FP := by
  have hEmpty : FPPred (fun bits : Word => bits.length = 0) :=
    FPPred.eq (UnaryFn.length id_mem_FP) (UnaryFn.const 0)
  unfold naturalBody
  have h : (fun bits : Word => if bits.length = 0 then [] else positiveBody bits) ∈ FP := by polytime
  exact mem_FP_of_eq h (by intro bits; cases bits <;> simp)

/-- Unary header, total also on unterminated malformed prefixes. -/
def header (bits : Word) : ℕ := (bits.takeWhile id).length

def afterHeader (bits : Word) : Word := bits.drop (header bits + 1)
def body (bits : Word) : Word := (afterHeader bits).take (header bits)
def skip (bits : Word) : Word := (afterHeader bits).drop (header bits)

@[polytime] theorem header_unary : UnaryFn header := UnaryFn.leadingTrueLength id_mem_FP
@[polytime] theorem afterHeader_mem_FP : afterHeader ∈ FP :=
  drop_mem_FP id_mem_FP (header_unary.add (UnaryFn.const 1))
@[polytime] theorem body_mem_FP : body ∈ FP := take_mem_FP afterHeader_mem_FP header_unary
@[polytime] theorem skip_mem_FP : skip ∈ FP := drop_mem_FP afterHeader_mem_FP header_unary

theorem header_replicate (n : ℕ) (tail : Word) :
    header (List.replicate n true ++ false :: tail) = n := by
  induction n with
  | zero => simp [header]
  | succ n ih => simpa [header, List.replicate_succ] using congrArg Nat.succ ih

@[simp] theorem header_encoded (n : ℕ) (tail : Word) :
    header (FairDivision.FE.lengthPrefixedNatBits n ++ tail)=n.size := by
  simpa [FairDivision.FE.lengthPrefixedNatBits,List.append_assoc] using
    header_replicate n.size (Computability.encodeNat n ++ tail)

@[simp] theorem body_encoded (n : ℕ) (tail : Word) :
    body (FairDivision.FE.lengthPrefixedNatBits n ++ tail)=Computability.encodeNat n := by
  simp only [body, afterHeader, header_encoded]
  simp [FairDivision.FE.lengthPrefixedNatBits, FairDivision.FE.encodeNat_length,
    List.append_assoc, List.drop_append]

@[simp] theorem skip_encoded (n : ℕ) (tail : Word) :
    skip (FairDivision.FE.lengthPrefixedNatBits n ++ tail)=tail := by
  simp only [skip, afterHeader, header_encoded]
  simp [FairDivision.FE.lengthPrefixedNatBits, FairDivision.FE.encodeNat_length,
    List.append_assoc, List.drop_append]

/-- Exact field extraction from every successful existing parser call. -/
theorem parser_success (bits : Word) (value : ℕ) (tail : Word)
    (h : FairDivision.FE.decodeLengthPrefixedNatPrefix bits = some (value, tail)) :
    skip bits = tail ∧ Computability.decodeNat (body bits) = value := by
  obtain ⟨fieldBody, hBits, hValue⟩ :=
    PublicNatFieldReaderRAM.decodeLengthPrefixedNatPrefix_sound bits value tail h
  subst bits
  have hHead : header ((List.replicate fieldBody.length true ++ false :: fieldBody) ++ tail) =
      fieldBody.length := by simpa [List.append_assoc] using header_replicate fieldBody.length (fieldBody ++ tail)
  have hBody : body ((List.replicate fieldBody.length true ++ false :: fieldBody) ++ tail) =
      fieldBody := by
    simp only [body, afterHeader, hHead]
    simp [List.append_assoc, List.drop_append]
  constructor
  · simp only [skip, afterHeader, hHead]
    simp [List.append_assoc, List.drop_append]
  · rw [hBody]
    exact hValue

/-- Actual all-word polynomial capped natural decoding. Values larger than
the source's polynomial mesh are never expanded into a unary word. -/
def readCapped (cap : Word → ℕ) (bits : Word → Word) (z : Word) : ℕ :=
  min (Nat.fromBitsLE (naturalBody (body (bits z)))) (cap z)

@[polytime] theorem readCapped_unary {cap : Word → ℕ} {bits : Word → Word}
    (hCap : UnaryFn cap) (hBits : bits ∈ FP) : UnaryFn (readCapped cap bits) :=
  UnaryFn.fromBitsLE_min
    (mem_FP_comp (mem_FP_comp hBits body_mem_FP) naturalBody_mem_FP) hCap

theorem readCapped_success (cap : Word → ℕ) (bits : Word → Word) (z : Word)
    (value : ℕ) (tail : Word)
    (h : FairDivision.FE.decodeLengthPrefixedNatPrefix (bits z) = some (value, tail)) :
    readCapped cap bits z = min value (cap z) := by
  unfold readCapped
  rw [naturalBody_value, (parser_success (bits z) value tail h).2]

/-- One literal skip never increases its input length, even on malformed
or truncated fields. -/
theorem skip_length (bits : Word) : (skip bits).length ≤ bits.length := by
  simp [skip, afterHeader]

theorem iterate_skip_length (bits : Word) (k : ℕ) : (skip^[k] bits).length ≤ bits.length := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (skip_length _).trans ih

/-- Protected all-word source for advancing across a polynomial number of
fields. Since skips only shorten the stream, clipping is always inactive. -/
def advance (bits : Word → Word) (count : Word → ℕ) : Word → Word :=
  UniformBoundedLoop.run skip bits count (fun z => (bits z).length)

@[polytime] theorem advance_mem_FP {bits : Word → Word} {count : Word → ℕ}
    (hBits : bits ∈ FP) (hCount : UnaryFn count) : advance bits count ∈ FP :=
  UniformBoundedLoop.run_mem_FP skip_mem_FP hBits hCount (UnaryFn.length hBits)

theorem advance_eq (bits : Word → Word) (count : Word → ℕ) (z : Word) :
    advance bits count z = skip^[count z] (bits z) := by
  apply UniformBoundedLoop.run_exact
  intro j _
  exact iterate_skip_length (bits z) j

end FairDivision.FE.Hardness.PublicNaturalFieldFP
