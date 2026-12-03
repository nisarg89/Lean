import EF1FPO.StronglyPolynomial.RoundLeafUpdateRAM
import EF1FPO.StronglyPolynomial.RoundLeafScanRAM

/-! Candidate and direction adapter for the verified leaf scanner and update. -/

set_option autoImplicit false

namespace EF1FPO.V5RoundLeafABI

open OAI.Optimization.LinearProgramming RAM
open V5RoundLeafUpdateRAM

def ofScan (good : Bool) : Option (ℕ × ℕ) → Candidate
  | none => .none
  | some (i,g) => if good then .good i g else .agent i g

theorem abi (good : Bool) (s : Memory ℚ) (p : Option (ℕ × ℕ))
    (h : V5RoundLeafScanRAM.Output good s p) : candidateABI (ofScan good p) s := by
  cases p with
  | none => exact h.1
  | some e =>
    rcases e with ⟨i,g⟩
    have e := h.2 (i,g) rfl
    cases good <;> exact ⟨h.1,e.1,e.2⟩

theorem selection (upper : Bool) (d : RoundData.Packed) (r : RoundKernel.Roster) :
    (if upper then ofScan false (V5RoundLeafScanRAM.expected false d r) else
      match V5RoundLeafScanRAM.expected true d r with
      | none => ofScan false (V5RoundLeafScanRAM.expected false d r)
      | some p => ofScan true (some p)) = expected upper d r := by
  cases upper <;> cases hG : RoundKernel.goodLeaves d r <;>
    cases hA : RoundKernel.agentLeaves d r <;>
    simp [ofScan,expected,V5RoundLeafScanRAM.expected,V5RoundLeafScanRAM.orient,
      V5RoundLeafScanRAM.neighbor,hG,hA]

/-- Reuse the audited scan trace verbatim and expose the updater's packet predicate. -/
theorem scan_candidate {d : RoundData.Packed} {r : RoundKernel.Roster} {s : Memory ℚ}
    (good : Bool) (P : ℚ → Prop) (hs : ∀ j, P (s.data j)) (h0 : P 0)
    (hsIn : V5RoundLeafScanRAM.Input d r s) :
    ∃ t, (V5RoundLeafScanRAM.fragment good).Run P s (V5RoundLeafScanRAM.cost good d) t ∧
      candidateABI (ofScan good (V5RoundLeafScanRAM.expected good d r)) t ∧
      (∀ j, V5RoundLeafScanRAM.protectedData j → t.data j = s.data j) ∧
      ∀ j, V5RoundLeafScanRAM.protectedIndex j → t.index j = s.index j := by
  obtain ⟨_,_,t,_,run,out,hData,hIndex⟩ := V5RoundLeafScanRAM.scan_correct good P hs h0 hsIn
  exact ⟨t,run,abi good t _ out,hData,hIndex⟩

end EF1FPO.V5RoundLeafABI

