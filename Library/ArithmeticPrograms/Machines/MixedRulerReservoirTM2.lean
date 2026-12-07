import ArithmeticPrograms.Machines.MixedRulerTokensTM2
import FairDivision.Computation.Optimization.Convexity.TypedContextCallPointwise
import ArithmeticPrograms.Machines.NaturalWordFrameTM2
import FairDivision.Computation.Optimization.Convexity.ImpInputReservoir

/-!
# Complete literal reservoir-padding front end

The source is retained around the actual token/codec computation, then a
fixed word-frame command prepends its original word count. The resulting
word is exactly `original.length :: original ++ [2^W]`, which the proved
reservoir consumer expects. The header computer is chosen once on the
whole nonempty-word domain, independently of every ruler parameter.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.MixedRulerReservoirTM2

open Lax759944.BinaryWordEncoding Polynomial
open FinitePointwiseRuntime MixedRulerTokensRAM

abbrev HeaderInput := {xs : List ℕ // xs ≠ []}

def headerWords (a : HeaderInput) := (a.1.length - 1) :: a.1

def headerPlan : NaturalWordFrame.Plan :=
  [.emitWord (.sub .length (.literal 1)), .emitSlice (.literal 0) .length]

private theorem header_valid (a : HeaderInput) :
    NaturalWordFrame.Valid a.1 headerPlan := by
  simp [NaturalWordFrame.Valid, NaturalWordFrame.Piece.Valid,
    NaturalWordFrame.Expr.eval, headerPlan]

private theorem header_eq (a : HeaderInput) :
    NaturalWordFrame.output headerPlan a.1 = headerWords a := by
  simp [NaturalWordFrame.output, NaturalWordFrame.Piece.output,
    NaturalWordFrame.Expr.eval, headerPlan, headerWords]

/-- One fixed absolute polynomial computer for the final frame operation. -/
noncomputable def headerFiniteComputer :
    FiniteTM2.FiniteComputer (fun a : HeaderInput => encode a.1) encode headerWords :=
  Classical.choice (NaturalWordFrame.finitePolytime_of_valid
    (fun a : HeaderInput => a.1) id headerWords headerPlan header_valid header_eq)

noncomputable def headerPolynomial : Polynomial ℕ := headerFiniteComputer.time

noncomputable def headerComputer := FinitePointwiseRuntime.ofFiniteComputer headerFiniteComputer

def joined (index C A d : ℕ) (a : Input index) : HeaderInput :=
  ⟨a.1 ++ [2 ^ ruler C A d a], by simp⟩

def outputWords (index C A d : ℕ) (a : Input index) : List ℕ :=
  ImpInputReservoir.paddedWords a.1 (ruler C A d a)

theorem header_joined (index C A d : ℕ) (a : Input index) :
    headerWords (joined index C A d a) = outputWords index C A d a := by
  simp [headerWords, joined, outputWords, ImpInputReservoir.paddedWords]

/-- Literal input length of the retained source plus the one reservoir
word; neither the original data nor its natural-word headers are recoded. -/
theorem joined_bits (index C A d : ℕ) (a : Input index) :
    bitSize (joined index C A d a).1 = length a + ruler C A d a + 2 := by
  simp [joined, length, Lax109476Proofs.EncodingSize.bitSize_append,
    Lax759944Proofs.Encoding.bitSize_cons, Nat.size_eq_bits_len, Nat.size_pow]
  omega

noncomputable def time (index C A d : ℕ) (a : Input index) : ℕ :=
  MixedRulerTokensTM2.tokenTime index C A d a + 5 * ruler C A d a + 7 +
    31 * length a + 10 * (ruler C A d a + 2) + 21 +
    headerPolynomial.eval (length a + ruler C A d a + 2) +
    2 * (length a + ruler C A d a + 2) + 2

/-- Actual complete finite padding computer. Its only input hypothesis is
the mathematical field-index/size condition needed to read the item count.
No machine, preprocessing, runtime or padding premise remains. -/
noncomputable def computer (index C A d : ℕ) : Computer
    (fun a : Input index => encode a.1) encode (outputWords index C A d)
    (time index C A d) := by
  let reservoir := MixedRulerTokensTM2.reservoirComputer index C A d
  let retained := TypedContextCallPointwise.computer reservoir
  let interpreted : Computer (fun a : Input index => encode a.1)
      (fun h : HeaderInput => encode h.1) (joined index C A d)
      (fun a => MixedRulerTokensTM2.tokenTime index C A d a + 5 * ruler C A d a + 7 +
        31 * length a + 10 * (ruler C A d a + 2) + 21) := by
    have hOutput := retained.changeOutput
      (ed := fun h : HeaderInput => encode h.1) (k := joined index C A d)
      (by intro a; simp [joined, encode, List.flatMap_append])
    apply hOutput.weaken
    intro a
    have hsingle : (encode [2^ruler C A d a]).length=ruler C A d a+2 := by
      change bitSize [2^ruler C A d a]=_
      simp [Lax759944Proofs.Encoding.bitSize_cons,Nat.size_eq_bits_len,Nat.size_pow]
    rw [hsingle]
    rfl
  let complete := FinitePointwiseRuntime.compose interpreted headerComputer
  have hOutput := complete.changeOutput (ed := encode) (k := outputWords index C A d)
    (fun a => congrArg encode (header_joined index C A d a))
  apply hOutput.weaken
  intro a
  change _ + headerPolynomial.eval (bitSize (joined index C A d a).1) + 2*bitSize (joined index C A d a).1+2 ≤ time index C A d a
  rw [joined_bits]
  rfl

/-- A closed scalar ruler, with the one absolute header polynomial retained
explicitly. Applying that fixed polynomial preserves a common O(n) exponent. -/
noncomputable def bound (R W L : ℕ) : ℕ :=
  MixedRulerTokensTM2.runtimeConstant * R ^ 8 * (W + 1) ^ 2 * (L + 2) ^ 10 +
    40 * L + 20 * W + 100 + headerPolynomial.eval (L + W + 2)

theorem time_le (index C A d : ℕ) (a : Input index) :
    time index C A d a ≤ bound (MixedRulerTokensTM2.parameter index C A d)
      (ruler C A d a) (length a) := by
  have h := MixedRulerTokensTM2.token_time_le index C A d a
  dsimp only [time, bound]
  omega

/-- The same literal machine exposed at the closed resource ruler. -/
noncomputable def boundedComputer (index C A d : ℕ) : Computer
    (fun a : Input index => encode a.1) encode (outputWords index C A d)
    (fun a => bound (MixedRulerTokensTM2.parameter index C A d)
      (ruler C A d a) (length a)) :=
  (computer index C A d).weaken (time_le index C A d)

end FairDivision.Optimization.MixedRulerReservoirTM2
