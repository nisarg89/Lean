import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceRegions
import Mathlib.Order.Preorder.Finite

/-! The increasing public row and column numberings agree with the ordinary Fin indices. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.FaceFiniteIndex
def Code (r c : ℕ) := Fin ((c+(r+c))^c*3^c)
theorem points {r c : ℕ} (a : Fin r→Ordering→Fin c→ℚ) (b : Fin r→ℚ) (l h : Fin c→ℚ) :
    BoxedLPFaceGrid.points a b l h = List.ofFn (BoxedLPFaceGrid.point a b l h) := by
  have convertBank {r' c' : ℕ} (hr : r'=r) (hc : c'=c) (f : Fin r' ≃o Fin r) (e : Fin c' ≃o Fin c) :
      List.ofFn (fun k=>BoxedLPFaceGrid.point (fun i s j=>a (f i) s (e j)) (b∘f) (l∘e) (h∘e) k ∘ e.symm) =
        List.ofFn (BoxedLPFaceGrid.point a b l h) := by
    subst r'; subst c'
    have ef : f=OrderIso.refl _:=by apply OrderIso.ext; exact f.strictMono.eq_id
    have ee : e=OrderIso.refl _:=by apply OrderIso.ext; exact e.strictMono.eq_id
    rw [ef,ee]; rfl
  exact convertBank (Fintype.card_fin r) (Fintype.card_fin c)
    (Fintype.orderIsoFinOfCardEq (Fin r) rfl) (Fintype.orderIsoFinOfCardEq (Fin c) rfl)
end FairDivision.FE.MixedManna.Interval.FaceFiniteIndex
