import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnRainbowNearRegion
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonLPSolver
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnRationalQueryFamily

/-! Recover a single common weight for the actual allocations retained by every label, by the manuscript's LP gap. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FairDivision.FE.MixedManna.ManuscriptCommonWeight
open CRNT.Analysis.SpernerN SpernerND SpernerRecordedSlotCommonLP
theorem retained {d m q : ℕ} (hq : 0 < q) (hm : d+1 ≤ m) (v : Fin (d+1)→Fin m→ℚ)
    (rho eps lam box gamma delta : ℚ) (c : Cell d q)
    (F : SpernerRationalGridQueryFamily (d:=d) (q:=q) v rho eps lam box)
    (pan : isPanchromatic (F.color hm gamma delta) c.simplexVerts)
    (fine : mesh v rho eps lam box gamma delta ≤ q)
    (localProof : ∀ p : Pt d q,∃ (T : SpernerRecordedSlotCommonTemplate (d+1) m) (z : SpernerRecordedSlotCommonAux (d+1) m),
      T.base.slots=(F.query p).slots ∧ SpernerRecordedSlotCommonQ (Nat.succ_pos d) hm v rho eps lam box gamma delta
        (fun _=>T) (F.color hm gamma delta p) (kuhnRationalGridPoint p) z) :
    ∃ (T : Fin (d+1)→SpernerRecordedSlotCommonTemplate (d+1) m) (w : Fin (d+1)→ℚ),
      InSimplex w ∧ (∀ i,SpernerRecordedSlotCommonValid (Nat.succ_pos d) hm v rho eps lam box gamma delta i (T i) w) ∧
      ∀ i,∃ k : Fin (d+1),(F.color hm gamma delta) (c.vertex k)=i ∧ (T i).base.slots=(F.query (c.vertex k)).slots := by
  classical
  choose selected color using kuhnCell_rainbow_vertex_for_color c _ pan
  choose T z same localRow using fun i=>localProof (c.vertex (selected i))
  let R:=SpernerRecordedSlotCommonQ (Nat.succ_pos d) hm v rho eps lam box gamma delta T
  have rows (i : Fin (d+1)) : R i (kuhnRationalGridPoint (c.vertex (selected i))) (z i) := by
    simpa only [color i,R,SpernerRecordedSlotCommonQ] using localRow i
  obtain ⟨a,_,simplex,reg,_,diam⟩:=kuhnCell_local_retained_regions_near hq c selected R z rows
  let t:ℚ:=2*((d+1:ℕ):ℚ)/q
  let x:=pack a z t
  have feasible : Feasible (Nat.succ_pos d) hm v rho eps lam box gamma delta T x := by
    apply (feasible_iff ..).2
    change CommonLabelFeasible R (weights x) (auxiliary x) (x objectiveVar) ∧ _
    simp only [x,weights_pack,auxiliary_pack]
    exact ⟨⟨by change 0≤t; unfold t; positivity,reg,diam⟩,simplex⟩
  have hnear : x objectiveVar ≤ 2*((d+1:ℕ):ℚ)/(mesh v rho eps lam box gamma delta:ℚ) := by
    change 2*((d+1:ℕ):ℚ)/q ≤ _
    apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast mesh_pos v rho eps lam box gamma delta)
    exact_mod_cast fine
  obtain ⟨w,hw,all⟩:=exists_common_simplex_of_near (Nat.succ_pos d) hm v rho eps lam box gamma delta T x feasible hnear
  exact ⟨T,w,hw,all,fun i=>⟨selected i,color i,same i⟩⟩
end FairDivision.FE.MixedManna.ManuscriptCommonWeight
