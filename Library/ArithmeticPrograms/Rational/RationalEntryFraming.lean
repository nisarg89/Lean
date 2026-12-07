import ArithmeticPrograms.Rational.RationalEntryStream
import Mathlib.Tactic

/-! Exact existing rational-entry framing data/proofs, without parser RAM imports. -/
set_option autoImplicit false
namespace FairDivision.FE.Hardness
namespace HZTaggedEntryLoopRAM
/-- The complete Boolean block for a symbol sequence and its false end
marker, followed by the next table entry. -/
def framedEntryBits (symbols : List (Bool ⊕ Bool))
    (tail : List Bool) : List Bool :=
  symbols.flatMap FairDivision.FE.rationalSymbolBits ++ false :: tail


end HZTaggedEntryLoopRAM
namespace HZPriceTableRAM
open HZTaggedEntryLoopRAM
/-- Every rational symbol has exactly three bits in the FE stream. -/
theorem framedEntryBits_length
    (symbols : List (Bool ⊕ Bool)) (tail : List Bool) :
    (framedEntryBits symbols tail).length =
      3 * symbols.length + 1 + tail.length := by
  induction symbols with
  | nil => simp [framedEntryBits, Nat.add_comm]
  | cons s rest ih =>
      have hCons : framedEntryBits (s :: rest) tail =
          FairDivision.FE.rationalSymbolBits s ++ framedEntryBits rest tail := by
        simp only [framedEntryBits, List.flatMap_cons, List.append_assoc]
      have hSymbol : (FairDivision.FE.rationalSymbolBits s).length = 3 := by
        cases s <;> rfl
      rw [hCons, List.length_append, hSymbol, ih, List.length_cons]
      omega


end HZPriceTableRAM
/-- Every successful rational-symbol prefix parse has consumed exactly one
framed symbol stream. This is the converse of the encoder round trip. -/
theorem parseRationalEntryPrefix_success_shape
    (bits : List Bool) (symbols : List (Bool ⊕ Bool))
    (tail : List Bool)
    (h : FairDivision.FE.parseRationalEntryPrefix bits =
      some (symbols, tail)) :
    bits = symbols.flatMap FairDivision.FE.rationalSymbolBits ++
      false :: tail := by
  have main : ∀ L : ℕ, ∀ bits : List Bool, bits.length = L →
      ∀ symbols : List (Bool ⊕ Bool), ∀ tail : List Bool,
        FairDivision.FE.parseRationalEntryPrefix bits =
          some (symbols, tail) →
        bits = symbols.flatMap FairDivision.FE.rationalSymbolBits ++
          false :: tail := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro bits hlen symbols tail hp
      cases bits with
      | nil =>
          simp [FairDivision.FE.parseRationalEntryPrefix] at hp
      | cons first rest =>
          cases first with
          | false =>
              have heq : ([], rest) = (symbols, tail) := by
                simpa [FairDivision.FE.parseRationalEntryPrefix] using
                  hp
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              rfl
          | true =>
              cases rest with
              | nil =>
                  simp [FairDivision.FE.parseRationalEntryPrefix] at hp
              | cons second rest₂ =>
                  cases rest₂ with
                  | nil =>
                      simp [FairDivision.FE.parseRationalEntryPrefix] at hp
                  | cons digit suffix =>
                      cases hsub : FairDivision.FE.parseRationalEntryPrefix suffix with
                      | none =>
                          cases second <;>
                            simp [FairDivision.FE.parseRationalEntryPrefix,
                              hsub] at hp
                      | some pair =>
                          rcases pair with ⟨ss, tt⟩
                          have hsuffix : suffix.length < L := by
                            simp only [List.length_cons] at hlen
                            omega
                          have hshape := ih suffix.length hsuffix suffix rfl
                            ss tt hsub
                          cases second with
                          | false =>
                              have heq :
                                  (Sum.inl digit :: ss, tt) =
                                    (symbols, tail) := by
                                simpa [FairDivision.FE.parseRationalEntryPrefix,
                                  hsub] using hp
                              obtain ⟨hss, htt⟩ := Prod.mk.inj heq
                              subst symbols
                              subst tail
                              simp [FairDivision.FE.rationalSymbolBits,
                                hshape, List.append_assoc]
                          | true =>
                              have heq :
                                  (Sum.inr digit :: ss, tt) =
                                    (symbols, tail) := by
                                simpa [FairDivision.FE.parseRationalEntryPrefix,
                                  hsub] using hp
                              obtain ⟨hss, htt⟩ := Prod.mk.inj heq
                              subst symbols
                              subst tail
                              simp [FairDivision.FE.rationalSymbolBits,
                                hshape, List.append_assoc]
  exact main bits.length bits rfl symbols tail h

end FairDivision.FE.Hardness
