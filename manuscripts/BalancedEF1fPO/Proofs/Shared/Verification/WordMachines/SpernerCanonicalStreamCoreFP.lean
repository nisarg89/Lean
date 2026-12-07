import ArithmeticPrograms.Rational.RationalEntryFraming
import Algorithms.Complexity.WordPrograms.HardnessPublicNaturalFieldFP
import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBitsBridge
import ArithmeticPrograms.Machines.FPWordPredicates

/-! Exact existing field and rational-prefix operations/proofs separated from
unfinished canonical-entry normalizer machine imports. No new codec. -/
set_option autoImplicit false
namespace FairDivision.FE.SpernerCanonicalStreamFP
open Complexity Complexity.Tactic.PolyTime
open FairDivision.Optimization Hardness

abbrev Word := List Bool

/-- A canonical nonzero natural body ends in one; zero has the empty body. -/
def CanonicalBody (bits : Word) : Prop :=
  bits = [] ∨ bits.getD (bits.length - 1) false = true

def CanonicalField (bits : Word) : Prop :=
  2 * PublicNaturalFieldFP.header bits + 1 ≤ bits.length ∧ CanonicalBody (PublicNaturalFieldFP.body bits)

instance : DecidablePred CanonicalBody := fun bits => by
  unfold CanonicalBody
  infer_instance
instance : DecidablePred CanonicalField := fun bits => by
  unfold CanonicalField
  infer_instance

theorem canonicalBody_pred : FPPred CanonicalBody := by
  apply ((FPPred.eq (UnaryFn.length id_mem_FP) (UnaryFn.const 0)).or
    (FPPred.getBit id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.const 1)))).of_iff
  intro bits
  simp [CanonicalBody, List.length_eq_zero_iff]

theorem canonicalField_pred : FPPred CanonicalField :=
  (FPPred.le (((UnaryFn.const 2).mul PublicNaturalFieldFP.header_unary).add (UnaryFn.const 1))
    (UnaryFn.length id_mem_FP)).and (canonicalBody_pred.comp PublicNaturalFieldFP.body_mem_FP)

private theorem positiveDecode_pos (bits : Word) : 0 < decodePositiveBits bits := by
  induction bits with
  | nil => simp [decodePositiveBits]
  | cons b rest ih => cases b <;> cases rest <;> simp_all [decodePositiveBits]

private theorem canonicalBody_cons (b : Bool) (tail : Word) (hTail : tail ≠ [])
    (h : CanonicalBody tail) : CanonicalBody (b :: tail) := by
  cases tail with
  | nil => contradiction
  | cons c rest =>
      simpa [CanonicalBody, List.getD_cons_zero, List.getD_cons_succ] using h

private theorem canonicalBody_bits (n : ℕ) : CanonicalBody n.bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [CanonicalBody]
  | bit b n h ih =>
      rw [Nat.bits_append_bit n b h]
      by_cases hn : n = 0
      · subst n
        have hb := h rfl
        subst b
        simp [CanonicalBody]
      · apply canonicalBody_cons b _ _ ih
        intro he
        have hz : n = 0 := by
          apply Nat.size_eq_zero.mp
          rw [← Nat.size_eq_bits_len n, he]
          rfl
        exact hn hz

private theorem header_split (bits : Word)
    (h : PublicNaturalFieldFP.header bits < bits.length) :
    bits = List.replicate (PublicNaturalFieldFP.header bits) true ++
      false :: PublicNaturalFieldFP.afterHeader bits := by
  induction bits with
  | nil => simp at h
  | cons b rest ih =>
      cases b
      · simp [PublicNaturalFieldFP.header, PublicNaturalFieldFP.afterHeader]
      · have hr : PublicNaturalFieldFP.header rest < rest.length := by
          simpa [PublicNaturalFieldFP.header] using h
        simpa [PublicNaturalFieldFP.header, PublicNaturalFieldFP.afterHeader,
          List.replicate_succ, List.drop_succ_cons] using congrArg (List.cons true) (ih hr)

/-- The short syntactic test is exactly the canonical natural encoder's
range. It does not expand the decoded natural into unary. -/
theorem canonicalBody_iff (bits : Word) :
    CanonicalBody bits ↔ Computability.encodeNat (Computability.decodeNat bits) = bits := by
  have main : ∀ bits : Word, CanonicalBody bits →
      (decodeNaturalBits bits).bits = bits := by
    intro bits
    induction bits with
    | nil => simp [decodeNaturalBits]
    | cons b rest ih =>
      intro h
      cases rest with
      | nil =>
          have hb : b = true := by simpa [CanonicalBody] using h
          subst b
          simp [decodeNaturalBits, decodePositiveBits]
      | cons c tail =>
          have hr : CanonicalBody (c :: tail) := by
            simpa [CanonicalBody, List.getD_cons_zero, List.getD_cons_succ] using h
          have ht := ih hr
          have hPos := positiveDecode_pos (c :: tail)
          cases b
          · change (2 * decodePositiveBits (c :: tail)).bits = false :: c :: tail
            rw [Nat.bit0_bits _ (ne_of_gt hPos)]
            simpa only [decodeNaturalBits, List.isEmpty_cons, Bool.false_eq_true, ite_false]
              using congrArg (List.cons false) ht
          · change (2 * decodePositiveBits (c :: tail) + 1).bits = true :: c :: tail
            rw [Nat.bit1_bits]
            simpa only [decodeNaturalBits, List.isEmpty_cons, Bool.false_eq_true, ite_false]
              using congrArg (List.cons true) ht
  constructor
  · intro h
    rw [Hardness.encodeNat_eq_bits, ←Hardness.decodeNaturalBits_eq]
    exact main bits h
  · intro h
    rw [←h, Hardness.encodeNat_eq_bits]
    exact canonicalBody_bits _

/-- A canonical field splits literally into one encoded natural and the
same suffix returned by the field reader. -/
theorem canonicalField_iff (bits : Word) :
    CanonicalField bits ↔
      ∃ n : ℕ, bits = lengthPrefixedNatBits n ++ PublicNaturalFieldFP.skip bits := by
  constructor
  · rintro ⟨hLen, hBody⟩
    let h := PublicNaturalFieldFP.header bits
    have hHead := header_split bits (by omega)
    have hBodyLength : (PublicNaturalFieldFP.body bits).length = h := by
      simp only [PublicNaturalFieldFP.body, PublicNaturalFieldFP.afterHeader,
        List.length_take, List.length_drop]
      dsimp only [h]
      omega
    refine ⟨Computability.decodeNat (PublicNaturalFieldFP.body bits), ?_⟩
    have hEncode := (canonicalBody_iff (PublicNaturalFieldFP.body bits)).mp hBody
    have hSize : Nat.size (Computability.decodeNat (PublicNaturalFieldFP.body bits)) = h := by
      rw [← encodeNat_length, hEncode, hBodyLength]
    calc
      bits = List.replicate h true ++ false :: PublicNaturalFieldFP.afterHeader bits := hHead
      _ = List.replicate h true ++ false ::
          (PublicNaturalFieldFP.body bits ++ PublicNaturalFieldFP.skip bits) := by
            simp only [PublicNaturalFieldFP.body, PublicNaturalFieldFP.skip,
              List.take_append_drop]
      _ = lengthPrefixedNatBits (Computability.decodeNat (PublicNaturalFieldFP.body bits)) ++
          PublicNaturalFieldFP.skip bits := by
            simp only [lengthPrefixedNatBits, hSize, hEncode, List.append_assoc,
              List.cons_append, List.nil_append]
  · rintro ⟨n, h⟩
    have hHeader : PublicNaturalFieldFP.header bits = n.size := calc
      _ = PublicNaturalFieldFP.header (lengthPrefixedNatBits n ++
          PublicNaturalFieldFP.skip bits) := congrArg PublicNaturalFieldFP.header h
      _ = n.size := PublicNaturalFieldFP.header_encoded n _
    have hBody : PublicNaturalFieldFP.body bits = Computability.encodeNat n := calc
      _ = PublicNaturalFieldFP.body (lengthPrefixedNatBits n ++
          PublicNaturalFieldFP.skip bits) := congrArg PublicNaturalFieldFP.body h
      _ = Computability.encodeNat n := PublicNaturalFieldFP.body_encoded n _
    refine ⟨?_, (canonicalBody_iff _).mpr ?_⟩
    · rw [hHeader, h, List.length_append, lengthPrefixedNatBits_length]
      omega
    · rw [hBody, Computability.decode_encodeNat]

/-- Number of complete tagged blocks preceding the first false marker.
A missing marker is bounded by the physical source length. -/
def symbolCount (bits : Word) : ℕ :=
  (List.range (bits.length + 1)).findIdx
    (fun i => !(bits.getD (3 * i) false))

def entrySkip (bits : Word) : Word := bits.drop (3 * symbolCount bits + 1)
def entryPrefix (bits : Word) : Word := bits.take (3 * symbolCount bits + 1)

theorem symbolCount_unary : UnaryFn symbolCount := by
  have hBit := FPPred.getBit Cobham.fstBlock_mem_FP
    ((UnaryFn.const 3).mul UnaryFn.index)
  exact (((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).find hBit.not).of_eq
    (fun bits => by simp [symbolCount])

theorem entrySkip_mem_FP : entrySkip ∈ FP :=
  drop_mem_FP id_mem_FP (((UnaryFn.const 3).mul symbolCount_unary).add (UnaryFn.const 1))

theorem entryPrefix_mem_FP : entryPrefix ∈ FP :=
  take_mem_FP id_mem_FP (((UnaryFn.const 3).mul symbolCount_unary).add (UnaryFn.const 1))

theorem entrySkip_length (bits : Word) : (entrySkip bits).length ≤ bits.length := by
  simp [entrySkip]

private theorem symbolsBits_length (symbols : List (Bool ⊕ Bool)) :
    (symbols.flatMap rationalSymbolBits).length=3*symbols.length := by
  induction symbols with
  | nil => simp
  | cons s rest ih =>
      cases s <;> simp only [List.flatMap_cons, List.length_append, rationalSymbolBits,
        List.length_cons, List.length_nil, ih] <;> omega

theorem symbolCount_framed (symbols : List (Bool ⊕ Bool)) (tail : Word) :
    symbolCount (HZTaggedEntryLoopRAM.framedEntryBits symbols tail) = symbols.length := by
  unfold symbolCount
  apply (List.findIdx_eq (by
    simp only [List.length_range]
    have hLength := HZPriceTableRAM.framedEntryBits_length symbols tail
    omega)).mpr
  constructor
  · simp only [List.getElem_range]
    have hLength:=symbolsBits_length symbols
    simp [HZTaggedEntryLoopRAM.framedEntryBits,List.getD_append,hLength]

  · intro i hi
    have hMarker : (HZTaggedEntryLoopRAM.framedEntryBits symbols tail).getD (3*i) false = true := by
      induction symbols generalizing i with
      | nil => simp at hi
      | cons s rest ih =>
          cases i with
          | zero => cases s <;> rfl
          | succ i =>
              have hi' : i < rest.length := by simpa using hi
              cases s <;> simpa [HZTaggedEntryLoopRAM.framedEntryBits, rationalSymbolBits,
                Nat.mul_add, List.getD_cons_zero, List.getD_cons_succ] using ih i hi'
    simp only [List.getElem_range]
    change (!(HZTaggedEntryLoopRAM.framedEntryBits symbols tail).getD (3 * i) false) = false
    rw [hMarker]
    rfl

/-- The bounded syntactic scanner returns precisely the semantic parser's
unconsumed suffix whenever parsing succeeds. -/
theorem entrySplit_of_parse (bits : Word) (symbols : List (Bool ⊕ Bool)) (tail : Word)
    (h : parseRationalEntryPrefix bits = some (symbols,tail)) :
    entrySkip bits = tail ∧
    entryPrefix bits = HZTaggedEntryLoopRAM.framedEntryBits symbols [] := by
  have hFramed : bits = HZTaggedEntryLoopRAM.framedEntryBits symbols tail :=
    Hardness.parseRationalEntryPrefix_success_shape bits symbols tail h
  have hCount : symbolCount bits = symbols.length := by
    rw [hFramed]
    exact symbolCount_framed symbols tail
  simp only [entrySkip, entryPrefix, hCount]
  rw [hFramed]
  have hConcat : HZTaggedEntryLoopRAM.framedEntryBits symbols tail =
      HZTaggedEntryLoopRAM.framedEntryBits symbols [] ++ tail := by
    simp only [HZTaggedEntryLoopRAM.framedEntryBits, List.append_assoc,
      List.cons_append, List.nil_append]
  have hLength : (HZTaggedEntryLoopRAM.framedEntryBits symbols []).length =
      3 * symbols.length + 1 := by
    simpa only [List.length_nil, Nat.add_zero] using
      HZPriceTableRAM.framedEntryBits_length symbols []
  rw [hConcat, ← hLength]
  exact ⟨List.drop_left, List.take_left⟩


end FairDivision.FE.SpernerCanonicalStreamFP
