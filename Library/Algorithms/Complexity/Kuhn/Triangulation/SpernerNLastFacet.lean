/-
Selective pinned port of the last-facet rigidity section of
marpaia/crnt-lean, CRNT/Analysis/SpernerNHandshake.lean,
commit 99137993e729c8add247388718a22a0e0f393dab.
Original license: MIT, copyright (c) 2026 Mike Arpaia.
Source: https://github.com/marpaia/crnt-lean/blob/99137993e729c8add247388718a22a0e0f393dab/CRNT/Analysis/SpernerNHandshake.lean
Adaptation: import only the local BaseShift port; omit unrelated door-count
and coloring dependencies.
-/

import Algorithms.Complexity.Kuhn.Triangulation.SpernerNBaseShift

/-! # Last-facet incidence rigidity for the Kuhn grid -/

namespace CRNT.Analysis.SpernerN

open scoped BigOperators
open Finset Function

variable {n N : ℕ}

/-! ### Last-facet rigidity -/

/-- **Extreme index dichotomy for the last facet.** A cell sharing `facetVerts c last` either also
drops the last vertex (same weighted sum) or drops vertex `0` (weighted sum one higher). -/
theorem facetLast_eq_index (c c' : Cell (n + 1) N) (m' : Fin (n + 2))
    (heq : facetVerts c (Fin.last (n + 1)) = facetVerts c' m') :
    (m' = Fin.last (n + 1) ∧ Wb c = Wb c') ∨ (m' = 0 ∧ Wb c' = Wb c + 1) := by
  have hs : (∑ k ∈ univ.erase (Fin.last (n + 1)), (Wb c - (k : ℕ)))
      = ∑ k ∈ univ.erase m', (Wb c' - (k : ℕ)) := by
    rw [← facetWsum_image, ← facetWsum_image, heq]
  rw [Finset.sum_erase_eq_sub (mem_univ (Fin.last (n + 1))), Finset.sum_erase_eq_sub (mem_univ m'),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin] at hs
  simp only [nsmul_eq_mul, Fin.val_last] at hs
  have key : ((n : ℤ) + 1) * (Wb c' - Wb c) = ((n : ℤ) + 1) - (m' : ℕ) := by
    push_cast at hs ⊢; ring_nf at hs ⊢; linarith
  have hpos : (0 : ℤ) < (n : ℤ) + 1 := by positivity
  have hm'lt : ((m' : ℕ) : ℤ) < (n : ℤ) + 2 := by exact_mod_cast m'.isLt
  have hm'nn : (0 : ℤ) ≤ ((m' : ℕ) : ℤ) := Int.natCast_nonneg _
  have hDnn : 0 ≤ Wb c' - Wb c := by nlinarith [key, hpos, hm'lt]
  have hDle : Wb c' - Wb c ≤ 1 := by nlinarith [key, hpos, hm'nn]
  have hcases : Wb c' - Wb c = 0 ∨ Wb c' - Wb c = 1 := by omega
  rcases hcases with hD | hD
  · left
    refine ⟨?_, by linarith [hD]⟩
    have hv : ((m' : ℕ) : ℤ) = (n : ℤ) + 1 := by rw [hD] at key; linarith
    exact Fin.ext (by rw [Fin.val_last]; exact_mod_cast hv)
  · right
    refine ⟨?_, by linarith [hD]⟩
    have hv : ((m' : ℕ) : ℤ) = 0 := by rw [hD] at key; linarith
    exact Fin.ext (by rw [Fin.val_zero]; exact_mod_cast hv)

/-- **Last-facet incidence rigidity.** Any cell sharing `facetVerts c last` is either `c` itself or
the base-change predecessor `c'` whose shift is `c`. -/
theorem facetLast_eq_imp (c c' : Cell (n + 1) N) (m' : Fin (n + 2))
    (heq : facetVerts c (Fin.last (n + 1)) = facetVerts c' m') :
    c' = c ∨ (m' = 0 ∧ ∃ h : ShiftValid c', shiftCell c' h = c) := by
  rcases facetLast_eq_index c c' m' heq with ⟨hm', hWb⟩ | ⟨hm', hWb⟩
  · -- `m' = last`, same weighted sum: forces `c' = c`
    subst hm'
    left
    have halign : ∀ k : Fin (n + 2), k ≠ Fin.last (n + 1) → c'.vertex k = c.vertex k :=
      fun k hk => facet_eq_vertex_align c c' (Fin.last (n + 1)) heq hWb k hk
    have hperm : ∀ p : Fin (n + 1), p ≠ Fin.last n → c'.perm p = c.perm p := by
      intro p hp
      apply root_injective; funext i
      have hcs : (p.castSucc : Fin (n + 2)) ≠ Fin.last (n + 1) := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; have := p.isLt; omega
      have hsc : (p.succ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
        intro hc
        apply hp
        apply Fin.ext
        have := congrArg Fin.val hc
        rw [Fin.val_succ, Fin.val_last] at this
        rw [Fin.val_last]; omega
      have e := vertex_step c p i
      have e' := vertex_step c' p i
      rw [halign p.succ hsc, halign p.castSucc hcs] at e'
      linarith [e, e']
    have hpermeq : c'.perm = c.perm := perm_eq_of_eq_off_one c.perm c'.perm (Fin.last n) hperm
    have hbaseeq : c'.base = c.base := by
      funext i
      have h1 : ((c'.vertex 0).1 i) = ((c.vertex 0).1 i) := by
        rw [halign 0 (by simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega)]
      rw [vertex_zero c' i, vertex_zero c i] at h1
      exact h1
    exact Cell.eq_of_base_perm hbaseeq hpermeq
  · -- `m' = 0`, weighted sum one higher: `c = shiftCell c'`
    subst hm'
    right
    refine ⟨rfl, ?_⟩
    have heq' : facetVerts c' 0 = facetVerts c (Fin.last (n + 1)) := heq.symm
    rcases facet0_eq_imp c' c (Fin.last (n + 1)) heq' with hcc | ⟨h, hc⟩
    · exfalso; rw [hcc] at hWb; omega
    · exact ⟨h, hc.symm⟩

end CRNT.Analysis.SpernerN
