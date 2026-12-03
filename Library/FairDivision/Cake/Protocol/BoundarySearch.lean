import FairDivision.Cake.Protocol.IntervalProgram
import FairDivision.Query.BooleanBisection

/-! Query a sign transition between ordered boundaries without monotonicity. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open FairDivision.Cake

def signSearchOn {n : ℕ} (query : ℕ → IntervalProgram n ℝ) :
    ℕ → ℕ → ℕ → IntervalProgram n ℕ
  | 0, lo, _ => .done lo
  | budget + 1, lo, hi =>
    if hi ≤ lo + 1 then .done lo else
      let mid := (lo + hi) / 2
      (query mid).bind fun reply =>
        if 0 ≤ reply then signSearchOn query budget lo mid
        else signSearchOn query budget mid hi

theorem signSearchOn_spec {n : ℕ} (query : ℕ → IntervalProgram n ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (lo hi fuel : ℕ) (ordered : lo < hi) (rangeSize : hi - lo ≤ 2 ^ fuel)
    (value : ℕ → ℝ) (lower : value lo ≤ 0) (upper : 0 ≤ value hi)
    (admitted : RobertsonWebb.History (Agent n) → Prop)
    (persistent : ∀ h g, PrefixTrace profile h g → admitted h → admitted g)
    (query_spec : ∀ j, lo ≤ j → j ≤ hi → ∀ h, admitted h →
      let result := (query j).run oracle h
      PrefixTrace profile h result.2 ∧ result.1 = value j ∧
        AddedCuts h result.2 ≤ 0 ∧ AddedEvals h result.2 ≤ 1)
    (h : RobertsonWebb.History (Agent n)) (ready : admitted h) :
    let result := (signSearchOn query fuel lo hi).run oracle h
    PrefixTrace profile h result.2 ∧ lo ≤ result.1 ∧ result.1 < hi ∧
      value result.1 ≤ 0 ∧ 0 ≤ value (result.1 + 1) ∧
      AddedCuts h result.2 ≤ 0 ∧ AddedEvals h result.2 ≤ fuel := by
  induction fuel generalizing lo hi h with
  | zero =>
    norm_num at rangeSize
    have he : hi = lo + 1 := by omega
    simp only [signSearchOn, IntervalProgram.run, AddedCuts, AddedEvals, Nat.sub_self]
    exact ⟨.nil _, le_rfl, ordered, lower, he ▸ upper, le_rfl, le_rfl⟩
  | succ fuel ih =>
    by_cases hshort : hi ≤ lo + 1
    · have he : hi = lo + 1 := by omega
      simp only [signSearchOn, ite_eq_left hshort, IntervalProgram.run, AddedCuts,
        AddedEvals, Nat.sub_self]
      exact ⟨.nil _, le_rfl, ordered, lower, he ▸ upper, le_rfl, Nat.zero_le _⟩
    · let mid := (lo + hi) / 2
      have hleft : lo < mid := by dsimp [mid]; omega
      have hright : mid < hi := by dsimp [mid]; omega
      have hLeftRange : mid - lo ≤ 2 ^ fuel := by
        rw [pow_succ] at rangeSize
        dsimp [mid]
        omega
      have hRightRange : hi - mid ≤ 2 ^ fuel := by
        rw [pow_succ] at rangeSize
        dsimp [mid]
        omega
      let Q := (query mid).run oracle h
      obtain ⟨hTrace, hAnswer, hCuts, hEvals⟩ :=
        query_spec mid hleft.le hright.le h ready
      change PrefixTrace profile h Q.2 at hTrace
      change AddedCuts h Q.2 ≤ 0 at hCuts
      change AddedEvals h Q.2 ≤ 1 at hEvals
      have hReady := persistent h Q.2 hTrace ready
      dsimp only
      rw [signSearchOn, ite_eq_right hshort, IntervalProgram.run_bind]
      change let result := (if 0 ≤ Q.1 then signSearchOn query fuel lo mid
        else signSearchOn query fuel mid hi).run oracle Q.2
        PrefixTrace profile h result.2 ∧ lo ≤ result.1 ∧ result.1 < hi ∧
          value result.1 ≤ 0 ∧ 0 ≤ value (result.1 + 1) ∧
          AddedCuts h result.2 ≤ 0 ∧ AddedEvals h result.2 ≤ fuel + 1
      by_cases hLabel : 0 ≤ Q.1
      · rw [ite_eq_left hLabel]
        have hMid : 0 ≤ value mid := hAnswer ▸ hLabel
        obtain ⟨hAfter, hLow, hHigh, hNeg, hPos, hCAfter, hEAfter⟩ :=
          ih lo mid hleft hLeftRange lower hMid
            (fun j hlo hmid => query_spec j hlo (hmid.trans hright.le)) Q.2 hReady
        refine ⟨hTrace.trans hAfter, hLow, hHigh.trans hright, hNeg, hPos, ?_, ?_⟩
        · rw [hTrace.addedCuts_trans hAfter]
          omega
        · rw [hTrace.addedEvals_trans hAfter]
          omega
      · rw [ite_eq_right hLabel]
        have hMid : value mid ≤ 0 := hAnswer ▸ (not_le.mp hLabel).le
        obtain ⟨hAfter, hLow, hHigh, hNeg, hPos, hCAfter, hEAfter⟩ :=
          ih mid hi hright hRightRange hMid upper
            (fun j hmid hhi => query_spec j (hleft.le.trans hmid) hhi) Q.2 hReady
        refine ⟨hTrace.trans hAfter, hleft.le.trans hLow, hHigh, hNeg, hPos, ?_, ?_⟩
        · rw [hTrace.addedCuts_trans hAfter]
          omega
        · rw [hTrace.addedEvals_trans hAfter]
          omega

end FairDivision.Cake
