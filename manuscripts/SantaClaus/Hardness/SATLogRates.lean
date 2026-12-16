import SantaClaus.Hardness.SATLogRounding
import SantaClaus.Hardness.SATLogCharge

/-! The logarithmic and polylogarithmic SAT table rows with rounded group sizes. -/
noncomputable section
namespace SantaClaus.SATLogRates
open Filter Topology

-- uses: accurate_log log_charge fits log_profile logarithm_tends logarithm_nonneg
theorem logarithmic {α : ℕ → ℝ} (ha : Factor α) (ε : ℝ) (he : 0 < ε)
    (h : LogBound α (fun n => lg n / lg (lg n) ^ (3/2 + 3*ε))) :
    Fits α (fun n => (n : ℝ) / lg n ^ (1/2 + ε)) roundsLog (1/2 + ε) := by
  let p := 1/2 + ε
  have hp : 0 < p := by unfold p; positivity
  rw [show 3/2 + 3*ε = p*3 by unfold p; ring] at h
  obtain ⟨ht,hf,hs⟩ := log_profile hp
  refine fits ha (fun n => div_nonneg (Nat.cast_nonneg n)
    (Real.rpow_nonneg (logarithm_nonneg n) _)) ht
    (hs.mono fun n hn => ⟨hn.1,hn.2.1⟩) (accurate_log hp) ?_
  exact log_charge ha hp h hf (hs.mono fun n hn => ⟨hn.2.2, hn.2.1,rfl⟩) logarithm_tends

-- uses: accurate_poly poly_tends poly_profile poly_charge fits logarithm_nonneg logarithm_tends
theorem polylog {α : ℕ → ℝ} (h : Polylog α) :
    Fits α (fun n => (n : ℝ)^(3/4 : ℝ) * lg n^(1/4 : ℝ)) (fun n => n / roundsLog n)
      (1/4) := by
  obtain ⟨hf,hs⟩ := poly_profile
  refine fits h.1 (fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (logarithm_nonneg n) _))
    poly_tends (hs.mono fun n hn => ⟨hn.1, hn.2.1⟩) accurate_poly ?_
  exact poly_charge h hf (hs.mono fun n hn => hn.2.2) logarithm_tends

end SantaClaus.SATLogRates
