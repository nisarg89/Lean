import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdHighTargetRevenue

/-!
# Actual low and middle target revenue in Claim 3

At `v`, low goods are paid for only by lower links, floors, and outgoing
wires. Middle goods are paid for only by lower links, upper buyers, and
floors. The source role table and restricted-HZ zero-value condition give
exact payment sums; the later approximate account must bound the lower-link
budget and the actual wire payment against their ideal values.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

noncomputable def targetRolePayersFin
    (P : BuyerRole n → Prop) : Finset (Fin (s.marketSize G)) := by
  classical
  exact Finset.univ.filter (fun i => P
    (s.buyerRole G ((s.buyerEquivFin G).symm i)))

/-- Exact low-target revenue by its three disjoint approved roles. -/
theorem lowTarget_revenue_eq_rolePayments
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g) =
      (∑ i ∈ s.targetRolePayersFin G (fun r => r = .lower v),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) +
      (∑ i ∈ s.targetRolePayersFin G (fun r => r = .floor v),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) +
      (∑ i ∈ s.targetRolePayersFin G
          (fun r => ∃ w : Fin n, r = .wire v w),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) := by
  classical
  let L := s.targetRolePayersFin G (fun r => r = .lower v)
  let F := s.targetRolePayersFin G (fun r => r = .floor v)
  let O := s.targetRolePayersFin G
    (fun r => ∃ w : Fin n, r = .wire v w)
  have hLF : Disjoint L F := by
    apply Finset.disjoint_left.mpr
    intro i hiL hiF
    simp only [L, F, targetRolePayersFin, Finset.mem_filter,
      Finset.mem_univ, true_and] at hiL hiF
    rw [hiL] at hiF
    cases hiF
  have hLFO : Disjoint (L ∪ F) O := by
    apply Finset.disjoint_left.mpr
    intro i hi hiO
    rcases Finset.mem_union.mp hi with hiL | hiF
    · simp only [L, O, targetRolePayersFin, Finset.mem_filter,
        Finset.mem_univ, true_and] at hiL hiO
      obtain ⟨w, hw⟩ := hiO
      rw [hiL] at hw
      cases hw
    · simp only [F, O, targetRolePayersFin, Finset.mem_filter,
        Finset.mem_univ, true_and] at hiF hiO
      obtain ⟨w, hw⟩ := hiO
      rw [hiF] at hw
      cases hw
  have hcoverage (i : Fin (s.marketSize G))
      (hiL : i ∉ L) (hiF : i ∉ F) (hiO : i ∉ O)
      (g : Fin (s.marketSize G))
      (hg : g ∈ s.goodSetFin G hG (s.lowGoodSet G v)) :
      s.marketValueFin G hG i g = 0 := by
    by_contra hne
    have hgRole : s.goodRole G ((s.goodEquivFin G hG).symm g) = .low v :=
      (s.mem_lowGoodSet_iff_goodRole G v _).mp
        ((s.mem_goodSetFin_iff G hG (s.lowGoodSet G v) g).mp hg)
    have hrole := s.lowTarget_nonzero_role G v
      ((s.buyerEquivFin G).symm i)
      ((s.goodEquivFin G hG).symm g) hgRole
      (by simpa [marketValueFin] using hne)
    rcases hrole with hrole | hrole | ⟨w, hrole⟩
    · exact hiL (by simp [L, targetRolePayersFin, hrole])
    · exact hiF (by simp [F, targetRolePayersFin, hrole])
    · exact hiO (by simp [O, targetRolePayersFin]; exact ⟨w, hrole⟩)
  exact hzTargetGroup_revenue_eq_rolePayments ε
    (s.marketValueFin G hG) x p hHZ
    (s.goodSetFin G hG (s.lowGoodSet G v)) L F O
    hLF hLFO hcoverage

/-- Exact middle-target revenue by its three disjoint approved roles. -/
theorem middleTarget_revenue_eq_rolePayments
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g) =
      (∑ i ∈ s.targetRolePayersFin G (fun r => r = .lower v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) +
      (∑ i ∈ s.targetRolePayersFin G (fun r => r = .upper v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) +
      (∑ i ∈ s.targetRolePayersFin G (fun r => r = .floor v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) := by
  classical
  let L := s.targetRolePayersFin G (fun r => r = .lower v)
  let U := s.targetRolePayersFin G (fun r => r = .upper v)
  let F := s.targetRolePayersFin G (fun r => r = .floor v)
  have hLU : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro i hiL hiU
    simp only [L, U, targetRolePayersFin, Finset.mem_filter,
      Finset.mem_univ, true_and] at hiL hiU
    rw [hiL] at hiU
    cases hiU
  have hLUF : Disjoint (L ∪ U) F := by
    apply Finset.disjoint_left.mpr
    intro i hi hiF
    rcases Finset.mem_union.mp hi with hiL | hiU
    · simp only [L, F, targetRolePayersFin, Finset.mem_filter,
        Finset.mem_univ, true_and] at hiL hiF
      rw [hiL] at hiF
      cases hiF
    · simp only [U, F, targetRolePayersFin, Finset.mem_filter,
        Finset.mem_univ, true_and] at hiU hiF
      rw [hiU] at hiF
      cases hiF
  have hcoverage (i : Fin (s.marketSize G))
      (hiL : i ∉ L) (hiU : i ∉ U) (hiF : i ∉ F)
      (g : Fin (s.marketSize G))
      (hg : g ∈ s.goodSetFin G hG (s.middleGoodSet G v)) :
      s.marketValueFin G hG i g = 0 := by
    by_contra hne
    have hgRole : s.goodRole G ((s.goodEquivFin G hG).symm g) = .middle v :=
      (s.mem_middleGoodSet_iff_goodRole G v _).mp
        ((s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).mp hg)
    have hrole := s.middleTarget_nonzero_role G v
      ((s.buyerEquivFin G).symm i)
      ((s.goodEquivFin G hG).symm g) hgRole
      (by simpa [marketValueFin] using hne)
    rcases hrole with hrole | hrole | hrole
    · exact hiL (by simp [L, targetRolePayersFin, hrole])
    · exact hiU (by simp [U, targetRolePayersFin, hrole])
    · exact hiF (by simp [F, targetRolePayersFin, hrole])
  exact hzTargetGroup_revenue_eq_rolePayments ε
    (s.marketValueFin G hG) x p hHZ
    (s.goodSetFin G hG (s.middleGoodSet G v)) L U F
    hLU hLUF hcoverage

end ThresholdMarketScale
end FairDivision.FE.Hardness
