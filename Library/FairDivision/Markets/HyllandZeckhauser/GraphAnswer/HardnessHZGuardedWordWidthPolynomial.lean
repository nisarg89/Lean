import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWorkspaceSelector
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerPolynomial
import Mathlib.Tactic

/-!
# Uniform binary-word width for guarded public graph/HZ answers

The accepted branch uses the earlier HZ rational word bound. The
rejected branch's graph scan uses a simple quadratic numeric bound.
Both have polynomial binary length in the physical graph/HZ input.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphWorkspaceSelector

open HZGraphWordPreprocessorRAM LiteralBitEmitterRAM

variable (s : ThresholdMarketScale)

/-- One width polynomial for the selected accepted/rejected word bound. -/
theorem totalGraphHZWordBound_width_polynomial
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) :
    Nat.size (s.totalGraphHZWordBound
      (thresholdGraphBits G) bits) ≤
      (graphHZResourceCoefficient s + 1000) *
        ((graphHZPhysicalPayload G bits).length + 1) ^ 2 := by
  classical
  let P := (graphHZPhysicalPayload G bits).length
  by_cases hG : G.IsAdmissible
  · rw [s.totalGraphHZWordBound_on_admissible
      G hG bits]
    have hwidth := graphHZAnswerWordBound_width_polynomial
      s G hG bits
    exact hwidth.trans (Nat.mul_le_mul_right _ (by omega))
  · rw [s.totalGraphHZWordBound_on_rejected
      G hG bits]
    let L := (thresholdGraphBits G).length
    let A := bits.length
    have hlen : P + 1 = L + A + 2 := by
      simp only [P, graphHZPhysicalPayload, bitWords, List.length_append, List.length_cons,
        List.length_map, L, A]
      omega
    have hsize : Nat.size
        (rejectedGraphHZWordBound
          (thresholdGraphBits G) bits) ≤
        rejectedGraphHZWordBound
          (thresholdGraphBits G) bits :=
      Lax109476Proofs.RationalSizeBounds.size_le_self _
    let q := (L + A + 2) ^ 2
    have hq : 1 ≤ q := Nat.pow_pos (Nat.zero_lt_succ _)
    have hLayout : 11 ≤ 11 * q := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 11 hq
    change _ ≤ (graphHZResourceCoefficient s + 1000) * (P + 1) ^ 2
    rw [hlen]
    refine hsize.trans ?_
    change 10 * q + 11 ≤ (graphHZResourceCoefficient s + 1000) * q
    calc
      _ ≤ 10 * q + 11 * q := Nat.add_le_add_left hLayout _
      _ = 21 * q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end HZGuardedGraphWorkspaceSelector

namespace ThresholdMarketScale

export HZGuardedGraphWorkspaceSelector (totalGraphHZWordBound_width_polynomial)

end ThresholdMarketScale
end FairDivision.FE.Hardness
