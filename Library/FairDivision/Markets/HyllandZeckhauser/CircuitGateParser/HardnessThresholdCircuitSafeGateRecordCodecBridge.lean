import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeThreeWireTotalRAM
import Mathlib.Tactic

/-!
# Public gate-codec bridge for physical field decoders

The physical reader treats the tag and bounded fields separately.
These lemmas recombine the successful field parses into the exact
public `decodePureGatePrefix` result. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateRecordCodecBridge

open CircuitSafeTwoWireTotalRAM
open CircuitSafeThreeWireTotalRAM

/-- The `00` tag followed by two decoded fields is a NEG record. -/
theorem decode_neg_of_two_fields
    (n : ℕ) (bits tail : List Bool)
    (u v : Fin n)
    (h : decodePureTwoWirePrefix n bits =
      some ((u, v), tail)) :
    decodePureGatePrefix n
      (false :: false :: bits) =
        some (.neg u v, tail) := by
  unfold decodePureTwoWirePrefix at h
  cases hu : decodePureWireIndexPrefix n bits with
  | none => simp [hu] at h
  | some ur =>
      rcases ur with ⟨u', rest⟩
      cases hv : decodePureWireIndexPrefix n rest with
      | none => simp [hu, hv] at h
      | some vr =>
          rcases vr with ⟨v', tail'⟩
          have heq :
              ((u', v'), tail') =
                ((u, v), tail) := by
            exact Option.some.inj
              (by simpa [hu, hv] using h)
          cases heq
          simp [decodePureGatePrefix,
            hu, hv]

/-- The `01` tag followed by three decoded fields is a NOR record. -/
theorem decode_nor_of_three_fields
    (n : ℕ) (bits tail : List Bool)
    (u v w : Fin n)
    (h : decodePureThreeWirePrefix n bits =
      some ((u, v, w), tail)) :
    decodePureGatePrefix n
      (false :: true :: bits) =
        some (.nor u v w, tail) := by
  unfold decodePureThreeWirePrefix at h
  cases hp : decodePureTwoWirePrefix n bits with
  | none => simp [hp] at h
  | some pr =>
      rcases pr with ⟨⟨u', v'⟩, rest⟩
      cases hw : decodePureWireIndexPrefix n rest with
      | none => simp [hp, hw] at h
      | some wr =>
          rcases wr with ⟨w', tail'⟩
          have heq :
              ((u', v', w'), tail') =
                ((u, v, w), tail) := by
            exact Option.some.inj
              (by simpa [hp, hw] using h)
          cases heq
          unfold decodePureTwoWirePrefix at hp
          cases hu : decodePureWireIndexPrefix n bits with
          | none => simp [hu] at hp
          | some ur =>
              rcases ur with ⟨u'', rest'⟩
              cases hv : decodePureWireIndexPrefix n rest' with
              | none => simp [hu, hv] at hp
              | some vr =>
                  rcases vr with ⟨v'', rest''⟩
                  have hpair :
                      ((u'', v''), rest'') =
                        ((u, v), rest) := by
                    exact Option.some.inj
                      (by simpa [hu, hv] using hp)
                  cases hpair
                  simp [decodePureGatePrefix,
                    hu, hv, hw]

/-- The `10` tag followed by three decoded fields is a PURIFY record. -/
theorem decode_purify_of_three_fields
    (n : ℕ) (bits tail : List Bool)
    (u v w : Fin n)
    (h : decodePureThreeWirePrefix n bits =
      some ((u, v, w), tail)) :
    decodePureGatePrefix n
      (true :: false :: bits) =
        some (.purify u v w, tail) := by
  unfold decodePureThreeWirePrefix at h
  cases hp : decodePureTwoWirePrefix n bits with
  | none => simp [hp] at h
  | some pr =>
      rcases pr with ⟨⟨u', v'⟩, rest⟩
      cases hw : decodePureWireIndexPrefix n rest with
      | none => simp [hp, hw] at h
      | some wr =>
          rcases wr with ⟨w', tail'⟩
          have heq :
              ((u', v', w'), tail') =
                ((u, v, w), tail) := by
            exact Option.some.inj
              (by simpa [hp, hw] using h)
          cases heq
          unfold decodePureTwoWirePrefix at hp
          cases hu : decodePureWireIndexPrefix n bits with
          | none => simp [hu] at hp
          | some ur =>
              rcases ur with ⟨u'', rest'⟩
              cases hv : decodePureWireIndexPrefix n rest' with
              | none => simp [hu, hv] at hp
              | some vr =>
                  rcases vr with ⟨v'', rest''⟩
                  have hpair :
                      ((u'', v''), rest'') =
                        ((u, v), rest) := by
                    exact Option.some.inj
                      (by simpa [hu, hv] using hp)
                  cases hpair
                  simp [decodePureGatePrefix,
                    hu, hv, hw]

end CircuitSafeGateRecordCodecBridge
end FairDivision.FE.Hardness
