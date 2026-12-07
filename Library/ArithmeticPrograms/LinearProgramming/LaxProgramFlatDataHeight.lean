import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import Lax109476Proofs.RamRational

/-!
# Transfer component height to the flat costed LP writer

The costed writer consumes one matrix/bound/cost array. This lemma derives
its elementwise height premise from the conventional three-part program
height premise, without adding an encoding assumption.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.LinearProgram
open Lax109476Proofs.RationalArithmeticBounds

theorem flatProgramData_height {r s : ℕ}
    (P : Program ℚ r s) (H : ℕ)
    (hA : ∀ i j, Height (P.A i j) H)
    (hb : ∀ i, Height (P.b i) H)
    (hc : ∀ j, Height (P.c j) H) :
    ∀ q ∈ flatProgramData P, Height q H := by
  intro q hq
  simp only [flatProgramData, List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    exact hA k.divNat k.modNat
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hb i
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact hc j

end FairDivision.Optimization
