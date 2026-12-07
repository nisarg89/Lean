import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.ManuscriptCommonWeight
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptQueryRegion

/-! Every panchromatic simplex of actual KKT and optimal-slot queries certifies one common weight for retained vertices. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ManuscriptRetainedSlots
open CRNT.Analysis.SpernerN SpernerND SpernerRecordedSlotCommonLP
theorem common {d m q : ℕ} (hq : 0 < q) (hm : d+1 ≤ m) (v : Fin (d+1)→Fin m→ℚ)
    (rho eps lam box gamma delta : ℚ) (c : Cell d q)
    (F : SpernerRationalGridQueryFamily (d:=d) (q:=q) v rho eps lam box)
    (kkt : ∀ p : Pt d q,Nonempty (SpernerRationalQPKKT v rho box lam (kuhnRationalGridPoint p) (F.query p).dual))
    (pan : isPanchromatic (F.color hm gamma delta) c.simplexVerts) (fine : mesh v rho eps lam box gamma delta ≤ q) :
    ∃ (T : Fin (d+1)→SpernerRecordedSlotCommonTemplate (d+1) m) (w : Fin (d+1)→ℚ),
      InSimplex w ∧ (∀ i,SpernerRecordedSlotCommonValid (Nat.succ_pos d) hm v rho eps lam box gamma delta i (T i) w) ∧
      ∀ i,∃ k : Fin (d+1),(F.color hm gamma delta) (c.vertex k)=i ∧ (T i).base.slots=(F.query (c.vertex k)).slots := by
  apply ManuscriptCommonWeight.retained hq hm v rho eps lam box gamma delta c F pan fine
  intro p
  exact ManuscriptQueryRegion.retained (Nat.succ_pos d) hm v rho eps lam box gamma delta
    (kuhnRationalGridPoint p) (F.query p) (kkt p).some
end FairDivision.FE.MixedManna.ManuscriptRetainedSlots
