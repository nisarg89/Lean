import SantaClaus.Hardness.Accuracy
import SantaClaus.Hardness.AccuracySAT
import SantaClaus.Hardness.PromiseXP
import SantaClaus.Hardness.Parameters
import SantaClaus.Hardness.Grouping
import SantaClaus.Algorithm.Main

/-! Effective and uniform parameterized implications, including the gap promise. -/
noncomputable section
namespace SantaClaus
open Filter

-- endpoint
-- uses: parameterizedGap_of_uniform uniformApproximation
theorem parameterizedGap :
    XP promiseBits promiseParam (fun p => opt p.1 = 1) promiseNo ∧
    XP promiseBits promiseParam (fun p => 1 ≤ opt p.1) promiseNo ∧
    WHard promiseBits promiseParam (fun p => opt p.1 = 1) promiseNo := by
  exact parameterizedGap_of_uniform uniformApproximation

end SantaClaus
