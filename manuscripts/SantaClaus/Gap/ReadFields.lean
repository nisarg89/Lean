import SantaClaus.Gap.PaddedPlan
import Algorithms.SC.CodeGeneration

/-! The explicit code generator supplies the matrix plans on every padded source. -/
namespace SantaClaus

theorem readsPadded (short : Bool) : ReadsPadded short := by
  apply PaddedPlan.build
  intro e r hr
  exact multiplicativeCodesFP e hr

end SantaClaus
