import Algorithms.Complexity.Kuhn.Combinatorics.KuhnCellCoordinateMachine
import Algorithms.Complexity.Kuhn.Combinatorics.KuhnCellColumns
import Algorithms.Complexity.Kuhn.SpernerLemmas.KuhnNestedPointCoordinates

/-! Recover the actual zero-extended coordinate at a specified vertex of a canonical nested cell. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCellCoordinateExact
open FairDivision.Optimization Complexity RationalWordOpsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN SpernerKuhnCoordinateFormula SpernerKuhnVertexQueryRAM
open KuhnCellCoordinateMachine KuhnCellColumns
private theorem flag_eq (P : List Bool→Prop) (z : List Bool) (a : ℕ) (bound : a≤1) (e : P z↔a=1) :
    flag P z=rat (a:ℚ) := by
  classical
  by_cases h : a=1
  · simp [flag,e,h]
  · have h0 : a=0:=by omega
    simp [flag,e,h0]
theorem coordinate {n q : ℕ} (x : List Bool) (j : Fin n) (c : Cell (j.val+1) q)
    (k : Fin (j.val+2)) (i : Fin (n+1)) :
    entry (child (child (state x j c) k.val) i.val)=block [(kuhnNestedPointAt n j (c.vertex k)).1 i] := by
  let z:=child (child (state x j c) k.val) i.val
  change entry z=_
  have rt : root z=state x j c:=by simp [z,KuhnCellCoordinateMachine.root,child]
  have rk : rank z=k.val:=by simp [z,rank,child]
  have ix : index z=i.val:=by simp [z,index,child]
  have ds : KuhnWordFieldSlices.dim (root z)=j.val+1:=by rw [rt];simp [state,KuhnWordFieldSlices.ctx,KuhnWordFieldSlices.dim]
  have spell (h : Fin (j.val+1)) : permutation (child (root z) h.val)=(c.perm h).val.bits := by
    change KuhnCoordinateField.minimal (permField _) = _
    rw [rt,(fields_exact x j c).2 h]
    exact KuhnCoordinateField.minimal_padded _ _ ((c.perm h).isLt.trans_le (Nat.lt_size_self _).le)
  rw [nestedPoint_coordinate]
  by_cases h : i.val < j.val+2
  · let l : Fin (j.val+2):=⟨i.val,h⟩
    have hb : baseWord z=block [c.base l] := by
      change KuhnCoordinateField.field (baseField (pair (root z) (pairSnd z)))=_
      have snd : pairSnd z=List.replicate l.val true:=by simp [z,child,l]
      rw [rt,snd]
      change KuhnCoordinateField.field (baseField (child (state x j c) l.val))=_
      rw [(fields_exact x j c).1 l]
      exact KuhnCoordinateField.field_padded _ _ ((kuhnCell_base_le c l).trans_lt (Nat.lt_size_self _))
    have hp : plus z↔positiveFlag c.perm k l=1 := by
      simpa only [plus,positiveFlag,ix,l] using
        (KuhnPrefixDirection.hit_exact (i:=index) z c.perm k rk spell)
    have hm : minus z↔negativeFlag c.perm k l=1 := by
      have he:=KuhnPrefixDirection.hit_exact (i:=fun z=>index z-1) z c.perm k rk spell
      change (0 < index z ∧ _) ↔ (if 0 < i.val then prefixFlag c.perm k (i.val-1) else 0)=1
      rw [he,ix]
      by_cases hi : 0 < i.val
      · rw [if_pos hi]; exact and_iff_right hi
      · rw [if_neg hi]; simp [hi]
    rw [entry,if_pos (by simpa only [ix,ds] using h),KuhnCoordinateShift.word_exact z _ _ _
      (negativeFlag_le_base_add c k l) hb (flag_eq _ _ _ (positiveFlag_le_one _ _ _) hp)
      (flag_eq _ _ _ (negativeFlag_le_one _ _ _) hm),extendedCoordinate,dif_pos h,vertex_eq_natural]
  · rw [entry,if_neg (by simpa only [ix,ds] using h),extendedCoordinate,dif_neg h]
end FairDivision.FE.MixedManna.KuhnCellCoordinateExact
