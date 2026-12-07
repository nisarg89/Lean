import Mathlib.Computability.Encoding
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Equiv.Nat
import Mathlib

/-!
# Binary encodings for rational FE instances

Mathlib supplies a binary encoding for naturals and a compositional encoding
for pairs. Here an integer is sent through its canonical equivalence with
naturals, and a rational is encoded by its normalized numerator and
denominator. The alphabet of the rational encoding has four symbols, so each
symbol can be represented by two bits in an ordinary binary file format.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A binary encoding of signed integers through Mathlib's zigzag
integer-natural equivalence. -/
def integerBinaryEncoding : Computability.Encoding ℤ Bool where
  encode z := Computability.encodeNat (Equiv.intEquivNat z)
  decode s := some (Equiv.intEquivNat.symm (Computability.decodeNat s))
  decode_encode z := by
    simp [Computability.decode_encodeNat]

/-- Rational numbers encoded by their canonical numerator and denominator.
The two tagged binary streams have a finite four-symbol alphabet. -/
def rationalBinaryEncoding : Computability.Encoding ℚ (Bool ⊕ Bool) := by
  let e := Computability.encodingProd integerBinaryEncoding
    Computability.encodingNatBool
  refine {
    encode := fun q => e.encode (q.num, q.den)
    decode := fun bits => (e.decode bits).map (fun p => mkRat p.1 p.2)
    decode_encode := ?_ }
  intro q
  change (e.decode (e.encode (q.num, q.den))).map
      (fun p => mkRat p.1 p.2) = some q
  rw [e.decode_encode]
  exact congrArg some (Rat.mkRat_num_den' q)

/-- Length of the finite-alphabet code for one rational. -/
def rationalEntrySymbolCost (q : ℚ) : ℕ :=
  (rationalBinaryEncoding.encode q).length

/-- A fixed three-bit code for each symbol of the four-symbol rational
alphabet. The first bit distinguishes symbols from the one-bit end marker. -/
def rationalSymbolBits : Bool ⊕ Bool → List Bool
  | .inl b => [true, false, b]
  | .inr b => [true, true, b]

@[simp] theorem rationalSymbolBits_length (s : Bool ⊕ Bool) :
    (rationalSymbolBits s).length = 3 := by
  cases s <;> rfl

/-- A self-delimiting bit string for one rational: three bits per symbol,
followed by the one-bit end marker `false`. -/
def rationalEntryBits (q : ℚ) : List Bool :=
  (rationalBinaryEncoding.encode q).flatMap rationalSymbolBits ++ [false]

/-- Exact bit length of one self-delimiting rational entry. -/
theorem rationalEntryBits_length (q : ℚ) :
    (rationalEntryBits q).length =
      1 + 3 * rationalEntrySymbolCost q := by
  have hflat (l : List (Bool ⊕ Bool)) :
      (l.flatMap rationalSymbolBits).length = 3 * l.length := by
    induction l with
    | nil => simp
    | cons s l ih =>
        simp [List.flatMap_cons, rationalSymbolBits_length, ih]
        omega
  simp [rationalEntryBits, rationalEntrySymbolCost, hflat]
  omega

/-- Parse the fixed-width symbol blocks until the end marker. -/
def parseRationalEntryBits : List Bool → List (Bool ⊕ Bool)
  | true :: false :: b :: rest => .inl b :: parseRationalEntryBits rest
  | true :: true :: b :: rest => .inr b :: parseRationalEntryBits rest
  | _ => []

/-- The parser recovers every finite-alphabet string from its framed bits. -/
theorem parseRationalEntryBits_encodeSymbols
    (symbols : List (Bool ⊕ Bool)) :
    parseRationalEntryBits
      (symbols.flatMap rationalSymbolBits ++ [false]) = symbols := by
  induction symbols with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | inl b => simp [rationalSymbolBits, parseRationalEntryBits, ih]
      | inr b => simp [rationalSymbolBits, parseRationalEntryBits, ih]

/-- An actual binary encoding of a rational, with a self-delimiting entry
marker and a proved decoder. -/
def rationalEntryEncoding : Computability.Encoding ℚ Bool where
  encode := rationalEntryBits
  decode bits := rationalBinaryEncoding.decode (parseRationalEntryBits bits)
  decode_encode q := by
    simp [rationalEntryBits, parseRationalEntryBits_encodeSymbols]

end FairDivision.FE
