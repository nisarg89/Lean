import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PriceKKTData
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalFaceLP

/-! A uniform numeric denominator bound from the bit length of a feasible masked LP. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PriceMaskBits
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding Lax109476.LinearProgram
open Lax109476.RationalCertificates Lax109476Proofs.EncodingSize

def denCap (B : ℕ) := 2^(1024*(B+1)^3)

theorem short_solution {r c : ℕ} (P : Program ℚ r c) (B : ℕ) (hs : bitSize (encodeProgram P) ≤ B)
    (hf : ∃ x, PrimalFeasible P x) :
    ∃ x, PrimalFeasible P x ∧ ∀ i j, (x i-x j).den ≤ denCap B := by
  obtain ⟨u,hu⟩ := hf
  have cast_iff (z : Fin c → ℚ) : PrimalFeasible (Lax109476.RationalCertificates.toReal P) (realVector z) ↔ PrimalFeasible P z := by
    constructor
    · intro h
      refine ⟨fun j => ?_,fun i => ?_⟩
      · have h0 : (0:ℝ) ≤ (z j:ℝ) := h.1 j
        exact_mod_cast h0
      · have e := h.2 i
        change (∑ j, (P.A i j:ℝ)*(z j:ℝ)) ≤ (P.b i:ℝ) at e
        change (∑ j,P.A i j*z j) ≤ P.b i
        exact_mod_cast e
    · intro h
      refine ⟨fun j => ?_,fun i => ?_⟩
      · change 0 ≤ (z j:ℝ)
        exact_mod_cast h.1 j
      · change (∑ j, (P.A i j:ℝ)*(z j:ℝ)) ≤ (P.b i:ℝ)
        have e := h.2 i
        change (∑ j,P.A i j*z j) ≤ P.b i at e
        exact_mod_cast e
  obtain ⟨x,hx,hw⟩ := small_feasible_vector P ⟨_,(cast_iff u).2 hu⟩
  let K := 512*(B+1)^3
  have hsum : (∑ j, bitSize (encodeRational (x j))) ≤ K := by
    rw [←vector_size]
    exact hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have den (j : Fin c) : (x j).den ≤ 2^K := by
    have ha : bitSize (encodeRational (x j)) ≤ K := (Finset.single_le_sum
      (fun (i:Fin c) (_: i∈Finset.univ) => Nat.zero_le (bitSize (encodeRational (x i)))) (Finset.mem_univ j)).trans hsum
    have hb := (rational_size_bounds (x j)).2
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨x,(cast_iff x).1 hx,fun i j => ?_⟩
  have h := Nat.le_of_dvd (Nat.mul_pos (x i).den_pos (x j).den_pos) (Rat.sub_den_dvd (x i) (x j))
  apply h.trans ((Nat.mul_le_mul (den i) (den j)).trans_eq ?_)
  unfold denCap
  rw [←pow_add]
  exact congrArg (fun k:ℕ => 2^k) (show K+K=1024*(B+1)^3 by dsimp [K]; omega)

end FairDivision.FE.MixedManna.Interval.PriceMaskBits
