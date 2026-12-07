import ArithmeticPrograms.Rational.RationalEntryFraming
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceWordProjection

/-!
# Bit-consumption bounds for the HZ answer stream

Each rational entry contains one end marker and three bits for each alphabet
symbol. A successful price-only parse therefore crosses at least `A²+A`
input bits. The decomposition lemmas below are stated for arbitrary accepted
bitstreams, including noncanonical rational symbol strings. They are the
input-length invariants used by a bounded machine parser.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness


/-- One successfully parsed rational entry consumes a nonempty prefix, and
the same decomposition holds even when the symbol stream is noncanonical. -/
theorem decodeRationalEntryPrefix_consumes
    (bits : List Bool) (q : ℚ) (tail : List Bool)
    (h : FairDivision.FE.decodeRationalEntryPrefix bits =
      some (q, tail)) :
    ∃ «prefix» : List Bool,
      bits = «prefix» ++ tail ∧ 0 < «prefix».length := by
  unfold FairDivision.FE.decodeRationalEntryPrefix at h
  cases hparse : FairDivision.FE.parseRationalEntryPrefix bits with
  | none => simp [hparse] at h
  | some pair =>
      rcases pair with ⟨symbols, rest⟩
      have hrest : rest = tail := by
        simp only [hparse, Option.bind_some] at h
        cases hdecode : FairDivision.FE.rationalBinaryEncoding.decode
            symbols with
        | none => simp [hdecode] at h
        | some value =>
            have hpair : (value, rest) = (q, tail) := by
              simpa [hparse, hdecode] using h
            exact (Prod.mk.inj hpair).2
      subst rest
      let «prefix» :=
        symbols.flatMap FairDivision.FE.rationalSymbolBits ++ [false]
      refine ⟨«prefix», ?_, ?_⟩
      · simpa [«prefix», List.append_assoc] using
          parseRationalEntryPrefix_success_shape
            bits symbols tail hparse
      · simp [«prefix»]

/-- A successful known-length rational stream must contain at least one
bit per parsed entry. The prefix is exactly the portion consumed. -/
theorem decodeRationalEntries_consumes
    (count : ℕ) (bits : List Bool)
    (entries : List ℚ) (tail : List Bool)
    (h : FairDivision.FE.decodeRationalEntries count bits =
      some (entries, tail)) :
    ∃ «prefix» : List Bool,
      bits = «prefix» ++ tail ∧ count ≤ «prefix».length := by
  induction count generalizing bits entries tail with
  | zero =>
      have heq : ([], bits) = (entries, tail) := by
        simpa [FairDivision.FE.decodeRationalEntries] using
          h
      obtain ⟨_, htail⟩ := Prod.mk.inj heq
      subst tail
      exact ⟨[], by simp, by simp⟩
  | succ count ih =>
      cases hfirst : FairDivision.FE.decodeRationalEntryPrefix bits with
      | none =>
          simp [FairDivision.FE.decodeRationalEntries,
            hfirst] at h
      | some pair =>
          rcases pair with ⟨q, rest⟩
          have hfirstShape :=
            decodeRationalEntryPrefix_consumes bits q rest hfirst
          obtain ⟨firstPrefix, hbits, hpositive⟩ := hfirstShape
          cases hmore : FairDivision.FE.decodeRationalEntries
              count rest with
          | none =>
              simp [FairDivision.FE.decodeRationalEntries,
                hfirst, hmore] at h
          | some pair =>
              rcases pair with ⟨moreEntries, after⟩
              have htail : after = tail := by
                have heq : (q :: moreEntries, after) =
                    (entries, tail) := by
                  simpa [FairDivision.FE.decodeRationalEntries,
                    hfirst, hmore] using h
                exact (Prod.mk.inj heq).2
              subst after
              obtain ⟨morePrefix, hrest, hcount⟩ :=
                ih rest moreEntries tail hmore
              refine ⟨firstPrefix ++ morePrefix, ?_, ?_⟩
              · simp [hbits, hrest, List.append_assoc]
              · simp only [List.length_append]
                omega

/-- An accepted complete HZ answer must provide a framed allocation and
price record for every market buyer and good. -/
theorem decodeHZPricesOnly_length_lower
    (A : ℕ) (bits : List Bool) (p : Fin A → ℚ)
    (h : decodeHZPricesOnly A bits = some p) :
    A * A + A ≤ bits.length := by
  unfold decodeHZPricesOnly at h
  cases hskip : skipRationalEntries (A * A) bits with
  | none => simp [hskip] at h
  | some rest =>
      rw [hskip] at h
      simp only [Option.bind_some] at h
      rw [skipRationalEntries_eq] at hskip
      cases halloc : FairDivision.FE.decodeRationalEntries
          (A * A) bits with
      | none => simp [halloc] at hskip
      | some pair =>
          rcases pair with ⟨alloc, rest₀⟩
          have hrest : rest₀ = rest := by
            simpa [halloc] using hskip
          subst rest₀
          obtain ⟨allocPrefix, hbits, hallocCount⟩ :=
            decodeRationalEntries_consumes (A * A) bits
              alloc rest halloc
          cases hprices : FairDivision.FE.decodeRationalEntries
              A rest with
          | none => simp [hprices] at h
          | some pair =>
              rcases pair with ⟨prices, tail⟩
              have htail : tail = [] := by
                by_cases hempty : tail = []
                · exact hempty
                · simp [hprices, hempty] at h
              obtain ⟨pricePrefix, hrestBits, hpriceCount⟩ :=
                decodeRationalEntries_consumes A rest
                  prices tail hprices
              subst tail
              simp only [List.append_nil] at hrestBits
              rw [hbits, hrestBits]
              simp only [List.length_append]
              omega

end FairDivision.FE.Hardness
