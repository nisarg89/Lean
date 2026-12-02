import BalancedFairDivision.Addendum.SmallThreeGridModel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Lattice

/-! The global hat formula is continuous and its positive vertices share narrow cut bins. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeHatGeometry

open FairDivision.Topology
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallThreeGridModel
open scoped BigOperators Classical

def rowPrefix (x : Vertex 3 → ℝ) (s : Fin 3) (stop : Prefix) : ℝ :=
  ∑ c : Slot 3, if c.val < stop.val then x (s, c) else 0

noncomputable def gridDistance (x y : Vertex 3 → ℝ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty (fun a : Vertex 3 => |x a - y a|))
    (Finset.univ.sup' Finset.univ_nonempty
      (fun cuts : Fin 3 → Prefix => |∑ s : Fin 3, (rowPrefix x s (cuts s) - rowPrefix y s (cuts s))|))

noncomputable def hat {m : ℕ} (x : slice 3) (k : GridVertex m) : ℝ :=
  max 0 (1 - gridDistance (fun a => 3 * (m : ℝ) * x.val.val a)
    (fun a => ((k.val a).val : ℝ)))

noncomputable def hatSupport {m : ℕ} (x : slice 3) : Finset (GridVertex m) :=
  Finset.univ.filter fun k => 0 < hat x k

theorem hat_nonneg {m : ℕ} (x : slice 3) (k : GridVertex m) : 0 ≤ hat x k :=
  le_max_left _ _

private theorem abs_column_le (x y : Vertex 3 → ℝ) (a : Vertex 3) :
    |x a - y a| ≤ gridDistance x y := by
  unfold gridDistance
  exact (Finset.le_sup' (fun b => |x b - y b|) (Finset.mem_univ a)).trans (le_max_left _ _)

private theorem abs_prefix_le (x y : Vertex 3 → ℝ) (cuts : Fin 3 → Prefix) :
    |∑ s : Fin 3, (rowPrefix x s (cuts s) - rowPrefix y s (cuts s))| ≤ gridDistance x y := by
  let diff (prefixes : Fin 3 → Prefix) :=
    |∑ s : Fin 3, (rowPrefix x s (prefixes s) - rowPrefix y s (prefixes s))|
  unfold gridDistance
  exact (Finset.le_sup' diff (Finset.mem_univ cuts)).trans (le_max_right _ _)

theorem distance_lt_one_of_hat_pos {m : ℕ} {x : slice 3} {k : GridVertex m}
    (positive : 0 < hat x k) :
    gridDistance (fun a => 3 * (m : ℝ) * x.val.val a) (fun a => ((k.val a).val : ℝ)) < 1 := by
  by_contra! distance
  simp [hat, max_eq_left (sub_nonpos.mpr distance)] at positive

theorem hat_positive_support_subset {m : ℕ} {x : slice 3} {k : GridVertex m}
    (positive : 0 < hat x k) : gridSupport k.val ⊆ finiteSimplexSupport x.val := by
  intro a member
  apply (mem_finiteSimplexSupport_iff x.val a).mpr
  by_contra! zero
  have coordinateZero : x.val.val a = 0 := le_antisymm zero (x.val.property.1 a)
  have diff := (abs_column_le (fun b => 3 * (m : ℝ) * x.val.val b)
    (fun b => ((k.val b).val : ℝ)) a).trans_lt (distance_lt_one_of_hat_pos positive)
  have nonnegK : 0 ≤ ((k.val a).val : ℝ) := by positivity
  simp only [coordinateZero, mul_zero, zero_sub, abs_neg, abs_of_nonneg nonnegK] at diff
  have one : 1 ≤ (k.val a).val := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp member).2
  exact (not_lt_of_ge (by exact_mod_cast one)) diff

private theorem gridCut_cast {m : ℕ} (k : GridVertex m) (stop : Prefix) :
    (gridCut k stop : ℝ) = ∑ s : Fin 3, rowPrefix (fun a => ((k.val a).val : ℝ)) s stop := by
  unfold gridCut rowPrefix
  push_cast
  rw [Fintype.sum_prod_type]

private theorem gridCut_close {m : ℕ} {x : slice 3} {k : GridVertex m}
    (positive : 0 < hat x k) (stop : Prefix) :
    |(∑ s : Fin 3, rowPrefix (fun a => 3 * (m : ℝ) * x.val.val a) s stop) - (gridCut k stop : ℝ)| < 1 := by
  rw [gridCut_cast, ← Finset.sum_sub_distrib]
  exact (abs_prefix_le _ _ (fun _ => stop)).trans_lt (distance_lt_one_of_hat_pos positive)

theorem hatSupport_isGridFace {m : ℕ} (x : slice 3) (hne : (hatSupport (m := m) x).Nonempty)
    (hcard : (hatSupport (m := m) x).card ≤ 3) : IsGridFace (hatSupport (m := m) x) := by
  have allowed : Allowed (finiteSimplexSupport x.val) := x.property.1
  refine ⟨hne, hcard, allowed.mono ?_, ?_⟩
  · intro a member
    obtain ⟨k, hk, ha⟩ := Finset.mem_biUnion.mp member
    exact hat_positive_support_subset (Finset.mem_filter.mp hk).2 ha
  · intro k hk l hl stop
    have nearK := abs_lt.mp (gridCut_close (Finset.mem_filter.mp hk).2 stop)
    have nearL := abs_lt.mp (gridCut_close (Finset.mem_filter.mp hl).2 stop)
    by_contra! h
    have hgap : gridCut l stop + 2 ≤ gridCut k stop := by omega
    have realGap : (gridCut l stop : ℝ) + 2 ≤ gridCut k stop := by exact_mod_cast hgap
    linarith [nearK.1, nearL.2]

theorem hat_continuous {m : ℕ} (k : GridVertex m) :
    Continuous (fun x : slice 3 => hat x k) := by
  have weightCoord (a : Vertex 3) : Continuous (fun x : slice 3 => x.val.val a) :=
    (continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val)
  have scaledCoord (a : Vertex 3) : Continuous (fun x : slice 3 => 3 * (m : ℝ) * x.val.val a) :=
    continuous_const.mul (weightCoord a)
  have scaledPrefix (s : Fin 3) (stop : Prefix) : Continuous (fun x : slice 3 =>
      rowPrefix (fun a => 3 * (m : ℝ) * x.val.val a) s stop) := by
    unfold rowPrefix
    apply continuous_finsetSum
    intro c _
    split_ifs
    · exact scaledCoord (s, c)
    · exact continuous_const
  unfold hat gridDistance
  apply continuous_const.max
  apply continuous_const.sub
  apply Continuous.max
  · apply Continuous.finset_sup'_apply
    intro a _
    exact ((scaledCoord a).sub continuous_const).abs
  · apply Continuous.finset_sup'_apply
    intro cuts _
    apply Continuous.abs
    apply continuous_finsetSum
    intro s _
    exact (scaledPrefix s (cuts s)).sub continuous_const

private theorem sup_univ_equiv {V W : Type*} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (e : V ≃ W) (f : W → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f =
      Finset.univ.sup' Finset.univ_nonempty (fun v => f (e v)) := by
  apply le_antisymm
  · refine (Finset.sup'_le_iff Finset.univ_nonempty f).mpr ?_
    intro w _
    obtain ⟨v, rfl⟩ := e.surjective w
    exact Finset.le_sup' (fun v => f (e v)) (Finset.mem_univ v)
  · refine (Finset.sup'_le_iff Finset.univ_nonempty (fun v => f (e v))).mpr ?_
    intro v _
    exact Finset.le_sup' f (Finset.mem_univ (e v))

private def permutePrefixes (p : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3 → Prefix) where
  toFun cuts s := cuts (p.symm s)
  invFun cuts s := cuts (p s)
  left_inv cuts := by funext s; simp
  right_inv cuts := by funext s; simp

private theorem distance_relabel (p : Equiv.Perm (Fin 3)) {x y xp yp : Vertex 3 → ℝ}
    (hx : ∀ s c, xp (p s, c) = x (s, c)) (hy : ∀ s c, yp (p s, c) = y (s, c)) :
    gridDistance xp yp = gridDistance x y := by
  have prefixX (s : Fin 3) (stop : Prefix) : rowPrefix xp (p s) stop = rowPrefix x s stop := by
    simp only [rowPrefix, hx]
  have prefixY (s : Fin 3) (stop : Prefix) : rowPrefix yp (p s) stop = rowPrefix y s stop := by
    simp only [rowPrefix, hy]
  unfold gridDistance
  apply congrArg₂ max
  · rw [sup_univ_equiv (vertexPerm p)]
    congr 1
    funext a
    rcases a with ⟨s, c⟩
    change |xp (p s, c) - yp (p s, c)| = _
    rw [hx, hy]
  · rw [sup_univ_equiv (permutePrefixes p)]
    congr 1
    funext cuts
    apply congrArg abs
    let terms (s : Fin 3) := rowPrefix xp s (permutePrefixes p cuts s) -
      rowPrefix yp s (permutePrefixes p cuts s)
    change ∑ s, terms s = _
    rw [← Equiv.sum_comp p terms]
    apply Finset.sum_congr rfl
    intro s _
    have prefixAt : permutePrefixes p cuts (p s) = cuts s := by
      change cuts (p.symm (p s)) = cuts s
      rw [Equiv.symm_apply_apply]
    simp only [terms, prefixAt, prefixX, prefixY]

theorem hat_relabel {m : ℕ} (p : Equiv.Perm (Fin 3))
    (x : slice 3) (k : GridVertex m) :
    hat ⟨relabel p x.val, relabel_mem_slice p x.property⟩ (gridRelabel p k) = hat x k := by
  unfold hat
  apply congrArg (fun distance : ℝ => max 0 (1 - distance))
  apply distance_relabel p
  · intro s c; rw [relabel_apply]
  · intro s c; rw [gridRelabel_apply]


end FairDivision.BF.Addendum.SmallThreeHatGeometry
