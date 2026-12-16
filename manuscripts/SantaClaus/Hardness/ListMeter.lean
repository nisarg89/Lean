import SantaClaus.Hardness.ListReader

/-! Shared width bounds for canonical list inputs. -/
noncomputable section
namespace SantaClaus.ListMeter
open ListReader ListRows

-- uses:
theorem field_width (x : Word) (i : ℕ) : (fieldAt x i).length ≤ x.length := by
  have hl (z : Word) : (frameBody z).length ≤ z.length := by
    simp only [frameBody,List.length_take,List.length_drop]
    omega
  apply (hl _).trans
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [frameRest,List.length_drop]
    omega

-- uses:
theorem count_bound (x : Word) : packedCount x ≤ x.length := by
  apply Finset.card_filter_le _ _ |>.trans
  rw [Finset.card_range]

-- uses: field_width count_bound ListReader.width_eq ListReader.row_size
theorem read_width {α : Type} (e : α → Word) (rs : List (List α)) :
    readWidth (table e rs) ((table e rs).length + 1) = width rs := by
  apply width_eq
  refine (width_le _ _).mpr ⟨Nat.succ_pos _,?_⟩
  intro i
  rw [← row_size e rs i]
  exact ((count_bound _).trans (field_width _ _)).trans (Nat.le_succ _)

end SantaClaus.ListMeter
