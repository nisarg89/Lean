import FairDivision.Cake.Geometry.ConnectedGeometry
import RandomizedProportionalCake.Lower.HardMeasures
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite

/-! Canonical positive-length hulls of exact connected divisions. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.ConnectedGeometry

open FairDivision.Cake

open Set MeasureTheory Geometry HardMeasures FairDivision.Cake.ConnectedGeometry

variable {n : ℕ}

private theorem guard_left_val (hn : 2 ≤ n) (j : Block n) :
    (guardLeft j).val = rawGuardLeft j := by
  by_cases h : j.val = 0
  · simp [guardLeft, rawGuardLeft, h]
  · rw [guardLeft, ite_eq_right h]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨rawGuardLeft_nonneg hn j,
      ((rawGuardLeft_lt_rawGuardRight hn j).trans (rawGuardRight_lt_one hn j)).le⟩)

private theorem guard_right_val (hn : 2 ≤ n) (j : Block n) :
    (guardRight j).val = rawGuardRight j :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    ⟨(rawGuardLeft_nonneg hn j).trans (rawGuardLeft_lt_rawGuardRight hn j).le,
      (rawGuardRight_lt_one hn j).le⟩)

theorem guard_left_lt_right (hn : 2 ≤ n) (j : Block n) : guardLeft j < guardRight j := by
  change (guardLeft j).val < (guardRight j).val
  rw [guard_left_val hn, guard_right_val hn]
  exact rawGuardLeft_lt_rawGuardRight hn j

theorem guard_adjacent (hn : 2 ≤ n) (i : Fin n) : guardRight i.castSucc < guardLeft i.succ := by
  change (guardRight i.castSucc).val < (guardLeft i.succ).val
  rw [guard_right_val hn, guard_left_val hn]
  exact rawGuard_adjacent hn i

theorem guard_separate (hn : 2 ≤ n) {i j : Block n} (hij : i < j) :
    guardRight i < guardLeft j := by
  have hl : StrictMono (@guardLeft n) := Fin.strictMono_iff_lt_succ.mpr
    fun k => (guard_left_lt_right hn k.castSucc).trans (guard_adjacent hn k)
  have hi : i.val < n := by have := j.isLt; change i.val < j.val at hij; omega
  let k : Fin n := ⟨i.val, hi⟩
  exact (guard_adjacent hn k).trans_le (hl.monotone (show k.succ ≤ j from hij))

theorem goods_positiveCount (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hp : D.Proportional .cake (profile hn .cake T)) : positiveCount D = n := by
  have hall : ∀ p, hullLeft D p < hullRight D p := by
    intro p
    by_contra h
    have hp' := hp p
    change (profile hn .cake T p).total / (n : ℝ) ≤
      (profile hn .cake T p).measure.real (D.piece p) at hp'
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [totals hn, Measure.real, null_of_not_positive D (profile hn .cake T p) h,
      ENNReal.toReal_zero] at hp'
    exact (not_le_of_gt (div_pos zero_lt_one hn')) hp'
  let e : PositiveAgent D ≃ Agent n :=
    ⟨Subtype.val, fun p => ⟨p, hall p⟩, fun _ => rfl, fun _ => rfl⟩
  simpa [positiveCount] using Fintype.card_congr e

private theorem exists_hull_containing (D : Division n) (hc : D.Complete) (hi : D.Connected)
    {a b : Point} (hab : a < b)
    (h : ∀ k, positiveBoundary D hc hi k ∉ Ioo a b) :
    ∃ j : Fin (positiveCount D),
      Icc a b ⊆ Icc (positiveBoundary D hc hi j.castSucc) (positiveBoundary D hc hi j.succ) := by
  obtain ⟨p, x, hx, hxp⟩ := exists_positive_between D hc hab
  obtain ⟨j, rfl⟩ := (positiveOrder D hc hi).surjective p
  rw [← positiveBoundary_left D hc hi j, ← positiveBoundary_right D hc hi j] at hxp
  refine ⟨j, Icc_subset_Icc ?_ ?_⟩
  · exact le_of_not_gt fun hh => h j.castSucc ⟨hh, hxp.1.trans hx.2⟩
  · exact le_of_not_gt fun hh => h j.succ ⟨hx.1.trans hxp.2, hh⟩

private theorem burnt_guard_cut (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .burntCake (profile hn .burntCake T))
    (j : Block n) (hj : 0 < j.val ∧ j.val < n) :
    ∃ k : Block (positiveCount D),
      positiveBoundary D hc hi k ∈ Ioo (guardLeft j) (guardRight j) := by
  by_contra! h
  obtain ⟨i, hsub⟩ := exists_hull_containing D hc hi (guard_left_lt_right hn j) h
  let p : Agent n := positiveOrder D hc hi i
  let μ := profile hn .burntCake T p
  have hm := measureReal_mono (μ := μ.measure) hsub
  have hg : μ.measure.real (guard j) = burntMass n := by
    simpa only [μ, profile, hj.1, hj.2, and_self, ite_true] using
      (measureFor_blockMass_support hn .burntCake T p).1 j
  change μ.measure.real (guard j) ≤ μ.eval (positiveBoundary D hc hi i.castSucc)
    (positiveBoundary D hc hi i.succ) at hm
  rw [hg, positiveBoundary_left, positiveBoundary_right, ← piece_real_eq_hull D hi μ p] at hm
  have hp' := hp p
  change μ.measure.real (D.piece p) ≤ μ.total / (n : ℝ) at hp'
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlt : 1 / (n : ℝ) < burntMass n := by
    unfold burntMass
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have ht : μ.total = 1 := totals hn _ _ _
  rw [ht] at hp'
  exact (not_le_of_gt hlt) (hm.trans hp')

private theorem burnt_guard_internal_cut (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .burntCake (profile hn .burntCake T))
    (j : Fin (n - 1)) :
    ∃ k : Fin (positiveCount D - 1),
      positiveBoundary D hc hi ⟨k.val + 1, by omega⟩ ∈
        Ioo (guardLeft (⟨j.val + 1, by omega⟩ : Block n))
            (guardRight (⟨j.val + 1, by omega⟩ : Block n)) := by
  let b : Block n := ⟨j.val + 1, by omega⟩
  obtain ⟨k, hk⟩ := burnt_guard_cut hn T D hc hi hp b (by dsimp [b]; omega)
  have h₀ : 0 < k.val := by
    by_contra! h
    have he : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [he, positiveBoundary_first] at hk
    exact (not_lt_of_ge (show (0 : Point) ≤ guardLeft b from bot_le)) hk.1
  have h₁ : k.val < positiveCount D := by
    by_contra! h
    have he : k = Fin.last _ := Fin.ext (by simp; omega)
    rw [he, positiveBoundary_last] at hk
    exact (not_lt_of_ge (show guardRight b ≤ (1 : Point) from le_top)) hk.2
  refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
  convert hk using 1
  congr 1
  exact Fin.ext (by simp; omega)

private def burntCutIndex (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .burntCake (profile hn .burntCake T))
    (j : Fin (n - 1)) : Fin (positiveCount D - 1) :=
  (burnt_guard_internal_cut hn T D hc hi hp j).choose

private theorem burntCutIndex_strictMono (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .burntCake (profile hn .burntCake T)) :
    StrictMono (burntCutIndex hn T D hc hi hp) := by
  intro j k hjk
  have hj := (burnt_guard_internal_cut hn T D hc hi hp j).choose_spec
  have hk := (burnt_guard_internal_cut hn T D hc hi hp k).choose_spec
  have hsep := guard_separate hn (show (⟨j.val + 1, by omega⟩ : Block n) <
    ⟨k.val + 1, by omega⟩ from Nat.add_lt_add_right hjk 1)
  have h := (positiveBoundary_strictMono D hc hi).lt_iff_lt.mp
    (hj.2.trans (hsep.trans hk.1))
  exact Nat.lt_of_add_lt_add_right h

theorem burnt_positiveCount (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .burntCake (profile hn .burntCake T)) :
    positiveCount D = n := by
  have h₁ : n - 1 ≤ positiveCount D - 1 := by
    simpa using Fintype.card_le_of_injective _ (burntCutIndex_strictMono hn T D hc hi hp).injective
  have h₂ := positiveCount_le D
  omega

def _root_.FairDivision.Cake.ConnectedGeometry.OrderedPartition.InGuards (A : OrderedPartition n) : Prop :=
  ∀ j : Fin n, j.val + 1 < n →
    A.boundary j.succ ∈ Ioo (guardLeft j.succ) (guardRight j.succ)

theorem burnt_orderedPartition_inGuards (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .burntCake (profile hn .burntCake T)) :
    (orderedPartition D hc hi (burnt_positiveCount hn T D hc hi hp)).InGuards := by
  let h := burnt_positiveCount hn T D hc hi hp
  let f := Fin.cast (congrArg (· - 1) h) ∘ burntCutIndex hn T D hc hi hp
  have hid : f = id := ((Fin.cast_strictMono _).comp
    (burntCutIndex_strictMono hn T D hc hi hp)).eq_id
  intro j hj
  let k : Fin (n - 1) := ⟨j.val, by omega⟩
  have he : (burntCutIndex hn T D hc hi hp k).val = j.val := congrArg Fin.val (congrFun hid k)
  have hs := (burnt_guard_internal_cut hn T D hc hi hp k).choose_spec
  change positiveBoundary D hc hi
    ⟨(burntCutIndex hn T D hc hi hp k).val + 1, _⟩ ∈
      Ioo (guardLeft j.succ) (guardRight j.succ) at hs
  change positiveBoundary D hc hi (Fin.cast (congrArg Nat.succ h.symm) j.succ) ∈
    Ioo (guardLeft j.succ) (guardRight j.succ)
  simpa only [show (⟨(burntCutIndex hn T D hc hi hp k).val + 1, by omega⟩ :
      Block (positiveCount D)) = Fin.cast (congrArg Nat.succ h.symm) j.succ from
    Fin.ext (by exact congrArg (· + 1) he)] using hs

private theorem goods_piece_crosses_gap (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    {a b : Point} (hm : 1 / (n : ℝ) ≤ (profile hn .cake T p).eval a b) :
    ∃ k : Fin n, a < guardRight k.castSucc ∧ guardLeft k.succ < b := by
  let μ := (profile hn .cake T p).measure
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt : goodsMass n < 1 / (n : ℝ) := by
    unfold goodsMass
    exact one_div_lt_one_div_of_lt hn' (lt_add_one _)
  have hmass := (measureFor_blockMass_support hn .cake T p).1
  have hz := (measureFor_blockMass_support hn .cake T p).2
  have he : (profile hn .cake T p).eval a b = μ.real (Ioo a b) :=
    (measureReal_congr Ioo_ae_eq_Icc).symm
  have many : ∀ j : Block n, ∃ k : Block n, (Ioo a b ∩ guard k).Nonempty ∧ k ≠ j := by
    intro j
    by_contra! h
    have hsub : Ioo a b ⊆ guard j ∪ (⋃ k : Block n, guard k)ᶜ := by
      intro x hx
      by_cases hg : x ∈ ⋃ k : Block n, guard k
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hg
        exact Or.inl (h k ⟨x, hx, hk⟩ ▸ hk)
      · exact Or.inr hg
    have hb := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    change μ.real (Ioo a b) ≤ (measureFor .cake T p).real (guard j) +
      (measureFor .cake T p).real (⋃ k : Block n, guard k)ᶜ at hb
    have hz' : (measureFor .cake T p).real (⋃ k : Block n, guard k)ᶜ = 0 :=
      (measureReal_eq_zero_iff (μ := μ)).mpr hz
    rw [hmass, hz', add_zero] at hb
    rw [he] at hm
    exact hlt.not_ge (hm.trans hb)
  obtain ⟨j, hj, _⟩ := many 0
  obtain ⟨k, hk, hkj⟩ := many j
  have cross : ∀ {u v : Block n}, u < v → (Ioo a b ∩ guard u).Nonempty →
      (Ioo a b ∩ guard v).Nonempty →
      ∃ w : Fin n, a < guardRight w.castSucc ∧ guardLeft w.succ < b := by
    intro u v huv hu hv
    obtain ⟨x, hx, hxu⟩ := hu
    obtain ⟨y, hy, hyv⟩ := hv
    have hu' : u.val < n := by have := v.isLt; change u.val < v.val at huv; omega
    let w : Fin n := ⟨u.val, hu'⟩
    have hle : w.succ ≤ v := huv
    have hl : guardLeft w.succ ≤ guardLeft v := by
      rcases lt_or_eq_of_le hle with h | h
      · exact (guard_left_lt_right hn _).le.trans (guard_separate hn h).le
      · exact le_of_eq (congrArg guardLeft h)
    exact ⟨w, hx.1.trans_le hxu.2, (hl.trans hyv.1).trans_lt hy.2⟩
  rcases lt_or_gt_of_ne hkj with h | h
  · exact cross h hk hj
  · exact cross h hj hk

theorem goods_orderedPartition_inGuards (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected) (hp : D.Proportional .cake (profile hn .cake T)) :
    (orderedPartition D hc hi (goods_positiveCount hn T D hp)).InGuards := by
  let A := orderedPartition D hc hi (goods_positiveCount hn T D hp)
  have hA := orderedPartition_represents D hc hi (goods_positiveCount hn T D hp)
  have hg : ∀ j : Fin n, ∃ k : Fin n,
      A.boundary j.castSucc < guardRight k.castSucc ∧
      guardLeft k.succ < A.boundary j.succ := by
    intro j
    let p := A.order j
    have hj := hp p
    change (profile hn .cake T p).total / (n : ℝ) ≤
      (profile hn .cake T p).measure.real (D.piece p) at hj
    rw [totals hn, A.piece_eval D hA] at hj
    exact goods_piece_crosses_gap hn T p hj
  choose f hf using hg
  have hs : StrictMono f := by
    intro i j hij
    by_contra! h
    have hsep := guard_separate hn (show (f j).castSucc < (f i).succ from Nat.lt_succ_of_le h)
    have hb : A.boundary i.succ ≤ A.boundary j.castSucc := A.strictMono.monotone hij
    exact (hsep.trans ((hf i).2.trans_le (hb.trans ((hf j).1.le)))).false
  have hid := hs.eq_id
  intro j hj
  let k : Fin n := ⟨j.val + 1, hj⟩
  have hj' := hf j
  have hk' := hf k
  rw [show f j = j from congrFun hid j] at hj'
  rw [show f k = k from congrFun hid k] at hk'
  exact ⟨hj'.2, hk'.1⟩

theorem goods_connected_hulls (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected) (hp : D.Proportional .cake (profile hn .cake T)) :
    ∃ A : OrderedPartition n, A.Represents D ∧ A.InGuards :=
  ⟨_, orderedPartition_represents D hc hi _, goods_orderedPartition_inGuards hn T D hc hi hp⟩

theorem burnt_connected_hulls (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .burntCake (profile hn .burntCake T)) :
    ∃ A : OrderedPartition n, A.Represents D ∧ A.InGuards :=
  ⟨_, orderedPartition_represents D hc hi _, burnt_orderedPartition_inGuards hn T D hc hi hp⟩

end RandomizedProportionalCake.ConnectedGeometry
