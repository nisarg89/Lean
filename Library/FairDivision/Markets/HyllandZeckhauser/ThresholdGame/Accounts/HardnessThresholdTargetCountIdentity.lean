import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdIdealResidual

/-!
# Concrete target counts in the threshold market

These are the two numerical identities behind Lemma 4.11's exact revenue
cancellation, specialized to `a=1/2` and the manuscript's integer counts.
They are independent of any HZ equilibrium or approximate-demand estimate.

These count identities are checked in a focused audit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The low/middle/high target supplies have weighted high-price slope
`4k·o`, so the ideal target revenue is `(4k·o) p_v`. -/
theorem targetWeightedSupply_eq (s : ThresholdMarketScale)
    (o : ℕ) (ho : 1 ≤ o) :
    (1 / 4 : ℝ) * (s.lowGoods o : ℝ) +
        (1 / 2 : ℝ) * (s.middleGoods o : ℝ) +
        (s.highGoods : ℝ) =
      4 * (s.k : ℝ) * (o : ℝ) := by
  have hko : 28032 ≤ s.k * o := by
    apply s.k_lower.trans
    simpa using Nat.mul_le_mul_left s.k ho
  have htwice : 2 * s.k * o = 2 * (s.k * o) := by ring
  have hmidNat : s.middleGoods o + 96 = 2 * s.k * o := by
    unfold middleGoods
    omega
  have hmid := congrArg (fun t : ℕ => (t : ℝ)) hmidNat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hmid
  simp only [lowGoods, highGoods, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  nlinarith [hmid]

/-- The lower-link and upper-buyer counts leave exactly the constant `−1`
in the target-revenue residual. -/
theorem targetPopulation_cancellation (s : ThresholdMarketScale)
    (incomingDegree outgoingDegree : ℕ)
    (hin : incomingDegree ≤ 2) (hout : 1 ≤ outgoingDegree) :
    s.lowerLinks incomingDegree +
        s.upperBuyers outgoingDegree + 3 * incomingDegree =
      4 * s.k * outgoingDegree + 1 := by
  have hko : 28032 ≤ s.k * outgoingDegree := by
    apply s.k_lower.trans
    simpa using Nat.mul_le_mul_left s.k hout
  have hfour : 4 * s.k * outgoingDegree = 4 * (s.k * outgoingDegree) := by ring
  unfold lowerLinks upperBuyers
  omega

/-- The target-supply identity evaluated at the ideal chain prices
`q=p/4`, `m=p/2`. -/
theorem idealTargetRevenue_eq (s : ThresholdMarketScale)
    (o : ℕ) (ho : 1 ≤ o) (p : ℝ) :
    (p / 4) * (s.lowGoods o : ℝ) +
        (p / 2) * (s.middleGoods o : ℝ) +
        p * (s.highGoods : ℝ) =
      (4 * (s.k : ℝ) * (o : ℝ)) * p := by
  calc
    (p / 4) * (s.lowGoods o : ℝ) +
        (p / 2) * (s.middleGoods o : ℝ) +
        p * (s.highGoods : ℝ) =
      ((1 / 4 : ℝ) * (s.lowGoods o : ℝ) +
        (1 / 2 : ℝ) * (s.middleGoods o : ℝ) +
        (s.highGoods : ℝ)) * p := by ring
    _ = (4 * (s.k : ℝ) * (o : ℝ)) * p := by
      rw [s.targetWeightedSupply_eq o ho]

/-- The population-count cancellation in the exact real form used by the
finite residual lemma. -/
theorem targetPopulation_cancellation_real (s : ThresholdMarketScale)
    (incomingDegree outgoingDegree : ℕ)
    (hin : incomingDegree ≤ 2) (hout : 1 ≤ outgoingDegree) :
    (outgoingDegree : ℝ) * (4 * (s.k : ℝ)) -
        (s.lowerLinks incomingDegree : ℝ) -
        (s.upperBuyers outgoingDegree : ℝ) -
        3 * (incomingDegree : ℝ) = -1 := by
  have hnat := s.targetPopulation_cancellation incomingDegree outgoingDegree
    hin hout
  have hreal := congrArg (fun t : ℕ => (t : ℝ)) hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hreal
  linear_combination -hreal

end ThresholdMarketScale
end FairDivision.FE.Hardness
