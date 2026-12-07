import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordDecode

/-!
# Canonicality of accepted nested-state words

The decoder checks exact re-encoding before accepting a source or cell. Hence
an accepted word is precisely the unique canonical word for its decoded
state. This fact is useful when a local pointer chooses a self-loop.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every accepted nested-state word is the canonical encoding of the
state returned by the decoder. -/
theorem kuhnRecursiveStateWord_of_accepted {n q : ℕ}
    (w : EOLWord (kuhnNestedWordBits n q))
    (s : KuhnRecursiveState n q)
    (h : kuhnRecursiveStateFromWord? w = some s) :
    kuhnRecursiveStateWord s = w := by
  by_cases hf : kuhnNestedWordSourceFlag w = true
  · by_cases hw : w = kuhnNestedSourceWord n q
    · have hs : s = none := by
        rw [hw, kuhnRecursiveStateFromWord?_source] at h
        exact (Option.some.inj h).symm
      subst s
      exact hw.symm
    · simp [kuhnRecursiveStateFromWord?, hf, hw] at h
  · have hf' : kuhnNestedWordSourceFlag w = false := Bool.eq_false_iff.mpr hf
    cases hd : kuhnNestedDimensionFromBits? (kuhnNestedWordDimension w) with
    | none =>
        simp [kuhnRecursiveStateFromWord?, hf', hd] at h
    | some j =>
        cases hc : kuhnCellFromWord?
            (eolWordTrim (kuhnCellWordBits_le_nested (q := q) j)
              (kuhnNestedWordPayload w)) with
        | none =>
            simp [kuhnRecursiveStateFromWord?, hf', hd, hc] at h
        | some c =>
            by_cases hw : w = kuhnNestedCellWord j c
            · have hs : s = some ⟨j, c⟩ := by
                rw [hw, kuhnRecursiveStateFromWord?_cell] at h
                exact (Option.some.inj h).symm
              subst s
              exact hw.symm
            · simp [kuhnRecursiveStateFromWord?, hf', hd, hc, hw] at h

end FairDivision.FE
