import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitIndexArrayFinish
import Mathlib.Tactic

/-!
# Reading the used prefix of a padded sparse index bank

The total source parser allocates seven index cells per gate, the
largest possible gadget schedule. The actual schedule may be shorter.
Only the cells below `edge.write` are passed to the graph marker.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitPaddedIndexArray

open CircuitGateScheduleRAM
open CircuitGateIndexArrayFinish

/-- The written prefix of an array filled from cursor zero is exactly
the supplied numeric list; unused cells remain outside the prefix. -/
theorem take_fillIndexSuffix_zero
    (arr values : List ℕ)
    (hcap : values.length ≤ arr.length) :
    (fillIndexSuffix arr 0 values).take
      values.length = values := by
  apply List.ext_getElem
  · rw [List.length_take,
      fillIndexSuffix_length]
    simp [hcap]
  · intro k hk₁ hk₂
    have hinside :=
      fillIndexSuffix_inside arr 0 values
        (by simpa using hcap) k hk₂
    simpa using hinside

/-- A length-`7m` zero bank carries the exact used list in its prefix
whenever that list has at most seven positions per gate. -/
theorem take_filled_zero_bank
    (m : ℕ) (values : List ℕ)
    (hlen : values.length ≤ 7 * m) :
    (fillIndexSuffix
      (List.replicate (7 * m) 0)
      0 values).take values.length =
        values := by
  exact take_fillIndexSuffix_zero
    (List.replicate (7 * m) 0)
    values (by simpa using hlen)

end CircuitPaddedIndexArray
end FairDivision.FE.Hardness
