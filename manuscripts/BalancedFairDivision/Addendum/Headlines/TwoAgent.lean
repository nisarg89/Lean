import BalancedFairDivision.Addendum.TwoAgentProtocol

/-! Contract: `thm:two-agent`. For two agents with arbitrary valuations, a
balanced 2-connected EF[1,1] allocation can be computed using O(log(q+1)) value
queries in total, by a deterministic adaptive protocol. The constant C is
uniform over all item counts m and valuations v. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum

theorem two_agent :
    ∃ C : ℕ, ∀ (m : ℕ) (v : TwoValuation m),
      let r := (twoAgentProtocol m).run v
      IsBalanced r.1 ∧ IsIntervalConnected 2 r.1 ∧ IsEF11 v r.1 ∧
        r.2 ≤ C * (Nat.log 2 (upperSize 2 m + 1) + 1) := by
  refine ⟨8, fun m v => ?_⟩
  obtain ⟨hbal, hconn, hef, hcount⟩ := twoAgentProtocol_spec v
  refine ⟨hbal, hconn, hef, ?_⟩
  split_ifs at hcount with hm
  · omega
  · have hpos : 0 < upperSize 2 m := by unfold upperSize; omega
    have hsize : Nat.size (upperSize 2 m) ≤ Nat.log 2 (upperSize 2 m) + 1 := by
      rw [Nat.size_le]
      have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (upperSize 2 m)
      rw [Nat.pow_succ] at h
      omega
    have hlog : Nat.log 2 (upperSize 2 m) ≤ Nat.log 2 (upperSize 2 m + 1) :=
      Nat.log_mono_right (Nat.le_succ _)
    omega

end FairDivision.BF.Headlines
