/-
Selective pinned port of the predecessor geometry from
marpaia/crnt-lean, CRNT/Analysis/SpernerNClose.lean,
commit 99137993e729c8add247388718a22a0e0f393dab.
Original license: MIT, copyright (c) 2026 Mike Arpaia.
Source: https://github.com/marpaia/crnt-lean/blob/99137993e729c8add247388718a22a0e0f393dab/CRNT/Analysis/SpernerNClose.lean
Adaptation: import only the local BaseShift port; omit the later door-graph
proof, which depends on other upstream modules.
-/

import Algorithms.Complexity.Kuhn.Triangulation.SpernerNBaseShift
import Mathlib.Data.ZMod.Basic

/-!
# Extreme last-facet predecessor geometry

This is the first, self-contained geometry segment of the upstream closing
module. It gives the inverse rotation, the down-valid predicate, the
predecessor cell, and its inverse laws with `shiftCell`.
-/

namespace CRNT.Analysis.SpernerN

open scoped BigOperators
open Finset

variable {n N : ℕ}

/-! ### The predecessor permutation (the inverse rotation) -/

/-- The **predecessor permutation**: the right-rotation `σ' = σ ∘ (finRotate (n+1))⁻¹`, i.e.
`σ'(l) = σ(l-1)` (wrapping `σ(0) ↦ σ(last)`). -/
def predPerm (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 1)) :=
  σ * (finRotate (n + 1))⁻¹

theorem finRotate_inv_apply (l : Fin (n + 1)) : (finRotate (n + 1))⁻¹ l = l - 1 := by
  have : (finRotate (n + 1)) (l - 1) = l := by rw [finRotate_apply, sub_add_cancel]
  exact (Equiv.Perm.inv_eq_iff_eq).mpr this.symm

theorem predPerm_apply (σ : Equiv.Perm (Fin (n + 1))) (l : Fin (n + 1)) :
    predPerm σ l = σ (l - 1) := by
  simp only [predPerm, Equiv.Perm.mul_apply, finRotate_inv_apply]

/-- `0 - 1 = Fin.last n` in `Fin (n+1)`. -/
theorem zero_sub_one_eq_last : (0 : Fin (n + 1)) - 1 = Fin.last n := by
  apply Fin.ext
  rw [Fin.coe_sub_one, if_pos rfl, Fin.val_last]

/-- **Predecessor offset.** For `k ≠ 0` the predecessor offset is the original offset of the previous
vertex, plus the last root (the wrapped `σ(0) ↦ σ(last)` step). -/
theorem voff_predPerm_ne_zero (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 2))
    (hk : k ≠ 0) (i : Fin (n + 2)) :
    voff (predPerm σ) k i = root (σ (Fin.last n)) i + voff σ (k - 1) i := by
  have hkpos : 0 < (k : ℕ) := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · exact absurd (Fin.ext h) hk
    · exact h
  have hkval : ((k - 1 : Fin (n + 2)) : ℕ) = (k : ℕ) - 1 := by
    rw [Fin.coe_sub_one, if_neg hk]
  have hL : voff (predPerm σ) k i
      = ∑ l ∈ univ.filter (fun l : Fin (n + 1) => (l : ℕ) < (k : ℕ)), root (σ (l - 1)) i := by
    simp only [voff]
    exact Finset.sum_congr rfl (fun l _ => by rw [predPerm_apply])
  have hsplit : (univ.filter (fun l : Fin (n + 1) => (l : ℕ) < (k : ℕ)))
      = insert (0 : Fin (n + 1))
          ((univ.filter (fun l' : Fin (n + 1) => (l' : ℕ) < ((k - 1 : Fin (n + 2)) : ℕ))).image (· + 1)) := by
    rw [hkval]
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
    constructor
    · intro hl
      rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | hpos
      · exact Or.inl (Fin.ext (by rw [h0, Fin.val_zero]))
      · refine Or.inr ⟨⟨(l : ℕ) - 1, by omega⟩, by simp only; omega, ?_⟩
        apply Fin.ext
        have hlne : (⟨(l : ℕ) - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
          intro hc
          have hv : ((⟨(l : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ) = n := by rw [hc, Fin.val_last]
          simp only at hv; omega
        rw [Fin.val_add_one, if_neg hlne]
        simp only; omega
    · rintro (rfl | ⟨l', hl', rfl⟩)
      · simp only [Fin.val_zero]; omega
      · have hlne : l' ≠ Fin.last n := by
          intro hc; rw [hc, Fin.val_last] at hl'; omega
        rw [Fin.val_add_one, if_neg hlne]; omega
  have h0notin : (0 : Fin (n + 1))
      ∉ (univ.filter (fun l' : Fin (n + 1) => (l' : ℕ) < ((k - 1 : Fin (n + 2)) : ℕ))).image (· + 1) := by
    simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
    intro l' hl' hc
    rw [hkval] at hl'
    have hlne : l' ≠ Fin.last n := by
      intro h; rw [h, Fin.val_last] at hl'; omega
    have h1 : ((l' + 1 : Fin (n + 1)) : ℕ) = (l' : ℕ) + 1 := by rw [Fin.val_add_one, if_neg hlne]
    have h2 : ((l' + 1 : Fin (n + 1)) : ℕ) = 0 := by rw [hc, Fin.val_zero]
    omega
  rw [hL, hsplit, Finset.sum_insert h0notin, zero_sub_one_eq_last]
  congr 1
  rw [Finset.sum_image (fun a _ b _ h => add_one_injective h)]
  simp only [voff]
  refine Finset.sum_congr rfl (fun l' hl' => ?_)
  rw [mem_filter] at hl'
  have hlne : l' ≠ Fin.last n := by
    intro hc; rw [hc, Fin.val_last] at hl'; omega
  rw [add_sub_cancel_right]

/-! ### The predecessor cell -/

/-- **Down-validity (the predecessor interior condition).** The base-change predecessor across the
*last* facet exists when the coordinate decremented by the down-step (`(σ last).castSucc`) is positive
in the base. -/
def DownValid (c : Cell (n + 1) N) : Prop :=
  1 ≤ c.base ((c.perm (Fin.last n)).castSucc)

instance (c : Cell (n + 1) N) : Decidable (DownValid c) := by unfold DownValid; infer_instance

/-- The base of the predecessor: `c.base − root (σ last)`, i.e. decrement coordinate
`(σ last).castSucc` and increment `(σ last).succ`. -/
def predBase (c : Cell (n + 1) N) (i : Fin (n + 2)) : ℕ :=
  c.base i + (if i = (c.perm (Fin.last n)).succ then 1 else 0)
    - (if i = (c.perm (Fin.last n)).castSucc then 1 else 0)

/-- Under down-validity the predecessor base casts to `c.base − root (σ last)` without truncation. -/
theorem predBase_cast (c : Cell (n + 1) N) (h : DownValid c) (i : Fin (n + 2)) :
    ((predBase c i : ℕ) : ℤ) = (c.base i : ℤ) - root (c.perm (Fin.last n)) i := by
  have hcs_ne_succ : (c.perm (Fin.last n)).castSucc ≠ (c.perm (Fin.last n)).succ := by
    intro hh
    have hv : ((c.perm (Fin.last n)).castSucc : ℕ) = ((c.perm (Fin.last n)).succ : ℕ) :=
      congrArg Fin.val hh
    simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
  rcases eq_or_ne i (c.perm (Fin.last n)).castSucc with hcs | hcs
  · have hsucc : i ≠ (c.perm (Fin.last n)).succ := by
      intro h2; exact hcs_ne_succ (by rw [← hcs]; exact h2)
    have hge : 1 ≤ c.base i := by rw [hcs]; exact h
    simp only [predBase, root, if_pos hcs, if_neg hsucc]; omega
  · rcases eq_or_ne i (c.perm (Fin.last n)).succ with hsucc | hsucc
    · simp only [predBase, root, if_pos hsucc, if_neg hcs]; omega
    · simp only [predBase, root, if_neg hsucc, if_neg hcs]; omega

/-- **The base-change predecessor** of `c` across the *last* facet: the cell whose `shiftCell` is `c`.
Permutation `σ ∘ (finRotate)⁻¹` (right-rotation) and base `c.base − root (σ last)`. -/
def predCell (c : Cell (n + 1) N) (h : DownValid c) : Cell (n + 1) N where
  base := predBase c
  perm := predPerm c.perm
  sum_base := by
    have key : ((∑ i, predBase c i : ℕ) : ℤ) = (N : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl (fun i _ => predBase_cast c h i),
        Finset.sum_sub_distrib]
      have hb : ∑ i : Fin (n + 2), (c.base i : ℤ) = (N : ℤ) := by rw [← Nat.cast_sum, c.sum_base]
      have hr : ∑ i : Fin (n + 2), root (c.perm (Fin.last n)) i = 0 := root_sum _
      rw [hb, hr]; ring
    exact_mod_cast key
  valid := by
    intro k i
    by_cases hk : k = 0
    · subst hk
      have hz : voff (predPerm c.perm) 0 i = 0 := by
        simp only [voff]
        apply Finset.sum_eq_zero
        intro l hl
        simp at hl
      rw [hz, add_zero]
      exact_mod_cast Nat.zero_le (predBase c i)
    · rw [voff_predPerm_ne_zero c.perm k hk i, predBase_cast c h i]
      have hval : (0 : ℤ) ≤ (c.base i : ℤ) + voff c.perm (k - 1) i := c.valid (k - 1) i
      have heq : (c.base i : ℤ) - root (c.perm (Fin.last n)) i
            + (root (c.perm (Fin.last n)) i + voff c.perm (k - 1) i)
          = (c.base i : ℤ) + voff c.perm (k - 1) i := by ring
      rw [heq]; exact hval

@[simp] theorem predCell_base (c : Cell (n + 1) N) (h : DownValid c) :
    (predCell c h).base = predBase c := rfl
@[simp] theorem predCell_perm (c : Cell (n + 1) N) (h : DownValid c) :
    (predCell c h).perm = predPerm c.perm := rfl

/-- `voff` at vertex `0` is zero. -/
theorem voff_zero (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 2)) : voff σ 0 i = 0 := by
  simp only [voff]
  apply Finset.sum_eq_zero
  intro l hl
  simp at hl

/-- **Vertex `1` of the predecessor recovers `c.base`.** -/
theorem predCell_vertex_one (c : Cell (n + 1) N) (h : DownValid c) (i : Fin (n + 2)) :
    ((predCell c h).vertex 1).1 i = c.base i := by
  have hcast : (((predCell c h).vertex 1).1 i : ℤ) = (c.base i : ℤ) := by
    rw [Cell.vertex_val, predCell_base, predCell_perm,
      voff_predPerm_ne_zero c.perm 1 one_ne_zero i, predBase_cast c h i]
    have hz : voff c.perm (1 - 1 : Fin (n + 2)) i = 0 := by rw [sub_self]; exact voff_zero c.perm i
    rw [hz]; ring
  exact_mod_cast hcast

/-- **The predecessor is shift-valid** (its `shiftCell` reconstructs `c`, whose last vertex is in the
orthant). -/
theorem shiftValid_predCell (c : Cell (n + 1) N) (h : DownValid c) : ShiftValid (predCell c h) := by
  intro i
  rw [show (((predCell c h).vertex 1).1 i : ℤ) = (c.base i : ℤ) from by
    rw [predCell_vertex_one c h i]]
  have hsr : ((if i = 0 then (1 : ℤ) else 0) - (if i = Fin.last (n + 1) then 1 else 0))
      = voff c.perm (Fin.last (n + 1)) i := by rw [voff_last_eq_sum_root, sum_root]
  rw [hsr]
  exact c.valid (Fin.last (n + 1)) i

/-- The shift permutation undoes the predecessor permutation. -/
theorem shiftPerm_predPerm (σ : Equiv.Perm (Fin (n + 1))) : shiftPerm (predPerm σ) = σ := by
  rw [shiftPerm, predPerm, mul_assoc, inv_mul_cancel, mul_one]

/-- **The shift cell undoes the predecessor: `shiftCell (predCell c) = c`.** -/
theorem shiftCell_predCell (c : Cell (n + 1) N) (h : DownValid c) :
    shiftCell (predCell c h) (shiftValid_predCell c h) = c := by
  apply Cell.eq_of_base_perm
  · funext i
    show ((predCell c h).vertex 1).1 i = c.base i
    exact predCell_vertex_one c h i
  · show shiftPerm (predPerm c.perm) = c.perm
    exact shiftPerm_predPerm c.perm

/-- `shiftPerm σ` sends the last position to `σ 0` (the wrapped step). -/
theorem shiftPerm_last (σ : Equiv.Perm (Fin (n + 1))) : shiftPerm σ (Fin.last n) = σ 0 := by
  rw [shiftPerm_apply]
  congr 1
  apply Fin.ext
  rw [Fin.val_add_one, if_pos rfl, Fin.val_zero]

/-- The shift of a cell is down valid (its predecessor is `c` itself). -/
theorem downValid_shiftCell (c : Cell (n + 1) N) (hsv : ShiftValid c) :
    DownValid (shiftCell c hsv) := by
  show 1 ≤ (shiftCell c hsv).base (((shiftCell c hsv).perm (Fin.last n)).castSucc)
  have hperm : (shiftCell c hsv).perm (Fin.last n) = c.perm 0 := shiftPerm_last c.perm
  rw [hperm]
  show 1 ≤ (c.vertex 1).1 ((c.perm 0).castSucc)
  have hne : ((c.perm 0).castSucc) ≠ ((c.perm 0).succ) := by
    intro hh
    have hv2 : ((c.perm 0).castSucc : ℕ) = ((c.perm 0).succ : ℕ) := congrArg Fin.val hh
    simp only [Fin.val_succ, Fin.val_castSucc] at hv2; omega
  have hroot : root (c.perm 0) ((c.perm 0).castSucc) = 1 := by
    rw [root, if_pos rfl, if_neg hne]; ring
  have hc : ((c.vertex 1).1 ((c.perm 0).castSucc) : ℤ) = (c.base ((c.perm 0).castSucc) : ℤ) + 1 := by
    rw [Cell.vertex_val, voff_one, hroot]
  have h2 : (1 : ℤ) ≤ ((c.vertex 1).1 ((c.perm 0).castSucc) : ℤ) := by
    rw [hc]; have := Int.natCast_nonneg (c.base ((c.perm 0).castSucc)); omega
  exact_mod_cast h2

/-- **The predecessor undoes the shift: `predCell (shiftCell c) = c`.** -/
theorem predCell_shiftCell (c : Cell (n + 1) N) (hsv : ShiftValid c) :
    predCell (shiftCell c hsv) (downValid_shiftCell c hsv) = c := by
  apply Cell.eq_of_base_perm
  · funext i
    show predBase (shiftCell c hsv) i = c.base i
    have hcast : ((predBase (shiftCell c hsv) i : ℕ) : ℤ) = (c.base i : ℤ) := by
      rw [predBase_cast (shiftCell c hsv) (downValid_shiftCell c hsv) i]
      show ((c.vertex 1).1 i : ℤ) - root (shiftPerm c.perm (Fin.last n)) i = c.base i
      rw [shiftPerm_last, Cell.vertex_val, voff_one]; ring
    exact_mod_cast hcast
  · show predPerm (shiftPerm c.perm) = c.perm
    rw [predPerm, shiftPerm, mul_assoc, mul_inv_cancel, mul_one]

/-- `shiftCell` is injective. -/
theorem shiftCell_injective {c c' : Cell (n + 1) N} (h : ShiftValid c) (h' : ShiftValid c')
    (heq : shiftCell c h = shiftCell c' h') : c = c' := by
  have hp : shiftPerm c.perm = shiftPerm c'.perm := congrArg Cell.perm heq
  rw [shiftPerm, shiftPerm] at hp
  have hperm : c.perm = c'.perm := mul_right_cancel hp
  have hb : (c.vertex 1).1 = (c'.vertex 1).1 := congrArg Cell.base heq
  apply Cell.eq_of_base_perm _ hperm
  funext i
  have h1 := congrFun hb i
  have e1 : ((c.vertex 1).1 i : ℤ) = (c.base i : ℤ) + root (c.perm 0) i := by
    rw [Cell.vertex_val, voff_one]
  have e2 : ((c'.vertex 1).1 i : ℤ) = (c'.base i : ℤ) + root (c'.perm 0) i := by
    rw [Cell.vertex_val, voff_one]
  rw [hperm] at e1
  have hc : (c.base i : ℤ) = (c'.base i : ℤ) := by
    have : ((c.vertex 1).1 i : ℤ) = ((c'.vertex 1).1 i : ℤ) := by rw [h1]
    rw [e1, e2] at this; linarith
  exact_mod_cast hc

end CRNT.Analysis.SpernerN
