import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdSource

/-!
# Constructive admissibility check for finite threshold graphs

The source promise consists only of a positive dimension and finite degree
counts. Its decision procedure is therefore executable on a decoded graph
word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

instance thresholdGraphAdmissibleDecidable {n : ℕ}
    (G : ThresholdGraph n) : Decidable G.IsAdmissible := by
  unfold ThresholdGraph.IsAdmissible
  infer_instance

end FairDivision.FE.Hardness
