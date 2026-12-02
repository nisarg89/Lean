import FairDivision.Finite.OrderedBundles
import FairDivision.Finite.DeletionFairness

/-! Compatibility names for the addendum proofs. -/

namespace FairDivision.BF.Addendum

export FairDivision (itemInterval HasAtMostIntervals IsIntervalConnected hasAtMostIntervals_of_card_le
  CanDelete IsEFkk IsEFkkWithWitnesses isEFkk_one_iff)
namespace IsEFkkWithWitnesses

export FairDivision.IsEFkkWithWitnesses (isEFkk)

end IsEFkkWithWitnesses

end FairDivision.BF.Addendum
