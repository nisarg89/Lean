import Algorithms.Complexity.WordPrograms.HardnessPublicNaturalFieldFP
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerPointWord

/-!
# First-point field observations for every accepted StrongSperner word

Success of the existing full answer parser identifies each physical field
of its first point with that point's decoded coordinate. The statements
make no canonical-serialization assumption and hence include all accepted
padded natural bodies. Only the first point is needed by EOL rounding.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.StrongSpernerFirstPointFields

open PublicNaturalFieldFP

/-- A successful bounded-coordinate call has the exact existing natural
value and leaves exactly the total literal reader's skipped suffix. -/
theorem coordinate_success (M : ℕ) (bits : Word) (x : Fin M) (tail : Word)
    (h : decodeStrongSpernerCoordPrefix M bits = some (x, tail)) :
    skip bits = tail ∧ Computability.decodeNat (body bits) = x.val := by
  unfold decodeStrongSpernerCoordPrefix at h
  cases hNatural : FairDivision.FE.decodeLengthPrefixedNatPrefix bits with
  | none => simp [hNatural] at h
  | some decoded =>
      rcases decoded with ⟨value, rest⟩
      by_cases hBound : value < M
      · have hPair : ((⟨value, hBound⟩ : Fin M), rest) = (x, tail) := by
          simpa [hNatural, hBound] using h
        have hRest : rest = tail := congrArg Prod.snd hPair
        have hValue : value = x.val :=
          congrArg (fun decoded : Fin M × Word => decoded.1.val) hPair
        have hFields := parser_success bits value rest hNatural
        exact ⟨hFields.1.trans hRest, hFields.2.trans hValue⟩
      · simp [hNatural, hBound] at h

/-- The i-th physical field of any successfully parsed point is its exact
i-th decoded coordinate, irrespective of its binary presentation. -/
theorem point_coordinate (M N : ℕ) (bits : Word) (point : Fin N → Fin M) (remaining : Word)
    (h : decodeStrongSpernerPointPrefix M N bits = some (point, remaining)) (i : Fin N) :
    Computability.decodeNat (body (skip^[i.val] bits)) = (point i).val := by
  induction N generalizing bits remaining with
  | zero => exact Fin.elim0 i
  | succ N ih =>
      unfold decodeStrongSpernerPointPrefix at h
      cases hHead : decodeStrongSpernerCoordPrefix M bits with
      | none => simp [hHead] at h
      | some first =>
          rcases first with ⟨head, rest⟩
          cases hTail : decodeStrongSpernerPointPrefix M N rest with
          | none => simp [hHead, hTail] at h
          | some next =>
              rcases next with ⟨tail, left⟩
              have hPair : (Fin.cons head tail, left) = (point, remaining) := by
                simpa [hHead, hTail] using h
              have hPoint : Fin.cons head tail = point := congrArg Prod.fst hPair
              rw [← hPoint]
              refine Fin.cases ?_ (fun j => ?_) i
              · simpa using (coordinate_success M bits head rest hHead).2
              · have hSkip := (coordinate_success M bits head rest hHead).1
                simpa [Function.iterate_succ_apply, hSkip] using ih rest tail left hTail j

/-- A successful nonempty point-table parse first parses precisely the
reported first point. Later points need not be read by the answer map. -/
theorem table_first (N M K : ℕ) (hK : 0 < K) (bits : Word)
    (points : Fin K → Fin N → Fin M) (remaining : Word)
    (h : decodeStrongSpernerPointTable N M K bits = some (points, remaining)) :
    ∃ tail, decodeStrongSpernerPointPrefix M N bits = some (points ⟨0, hK⟩, tail) := by
  cases K with
  | zero => omega
  | succ K =>
      unfold decodeStrongSpernerPointTable at h
      cases hFirst : decodeStrongSpernerPointPrefix M N bits with
      | none => simp [hFirst] at h
      | some first =>
          rcases first with ⟨head, rest⟩
          cases hTail : decodeStrongSpernerPointTable N M K rest with
          | none => simp [hFirst, hTail] at h
          | some next =>
              rcases next with ⟨tail, left⟩
              have hPair : (Fin.cons head tail, left) = (points, remaining) := by
                simpa [hFirst, hTail] using h
              cases hPair
              exact ⟨rest, by simpa using hFirst⟩

/-- An arbitrary accepted full answer exposes its literal first point.
Neither a re-encoding equation nor a minimal binary-body condition appears. -/
theorem answer_first (N M : ℕ) (hN : 0 < N) (bits : Word)
    (points : Fin (N + N) → Fin N → Fin M)
    (h : decodeStrongSpernerTwoSignAnswerWord N M bits = some points) :
    ∃ tail, decodeStrongSpernerPointPrefix M N bits = some (points ⟨0, by omega⟩, tail) := by
  unfold decodeStrongSpernerTwoSignAnswerWord at h
  cases hTable : decodeStrongSpernerPointTable N M (N + N) bits with
  | none => simp [hTable] at h
  | some table =>
      rcases table with ⟨parsed, rest⟩
      have hParsed : rest = [] ∧ parsed = points := by
        simpa [hTable] using h
      have hPoints : parsed = points := hParsed.2
      subst parsed
      exact table_first N M (N + N) (by omega) bits points rest hTable

/-- Exact decoded coordinate value of a field in the first accepted point. -/
theorem answer_coordinate (N M : ℕ) (hN : 0 < N) (bits : Word)
    (points : Fin (N + N) → Fin N → Fin M)
    (h : decodeStrongSpernerTwoSignAnswerWord N M bits = some points) (i : Fin N) :
    Computability.decodeNat (body (skip^[i.val] bits)) = (points ⟨0, by omega⟩ i).val := by
  obtain ⟨tail, hPoint⟩ := answer_first N M hN bits points h
  exact point_coordinate M N bits _ tail hPoint i

end FairDivision.FE.Hardness.StrongSpernerFirstPointFields
