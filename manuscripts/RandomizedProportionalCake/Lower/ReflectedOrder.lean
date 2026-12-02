import RandomizedProportionalCake.Lower.HiddenOrder
import RandomizedProportionalCake.Lower.PrefixPrograms

/-! Reflect burnt-cake boundaries inside their guards to recover the hidden order. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.ReflectedOrder

open FairDivision.Cake

open FairDivision.Cake.ConnectedGeometry FairDivision.Cake.UniformInterval

open ConnectedGeometry Geometry HardMeasures MeasureTheory PrefixPrograms Set
open scoped BigOperators

variable {n : ℕ}

/-- Read the left-to-right order from the positive hulls of a connected division. -/
def orderOfDivision (D : Division n) : Information.Perm n := by
  classical
  exact if h : D.Complete ∧ D.Connected ∧ positiveCount D = n then
    (orderedPartition D h.1 h.2.1 h.2.2).order
  else Equiv.refl _

def reflectedBoundary (A : OrderedPartition n) (j : Block n) : Point :=
  if j.val = 0 ∨ j.val = n then A.boundary j else reflect j (A.boundary j)

private theorem reflected_internal (A : OrderedPartition n) (i : Fin n) (hi : i.val + 1 < n) :
    reflectedBoundary A i.succ = reflect i.succ (A.boundary i.succ) := by
  simp [reflectedBoundary, hi.ne]

private theorem reflected_interior (A : OrderedPartition n) (hA : A.InGuards)
    (i : Fin n) (hi : i.val + 1 < n) :
    reflectedBoundary A i.succ ∈ Ioo (guardLeft i.succ) (guardRight i.succ) := by
  have hx := hA i hi
  have hleft : (guardLeft i.succ).val < (A.boundary i.succ).val := hx.1
  have hright : (A.boundary i.succ).val < (guardRight i.succ).val := hx.2
  rw [reflected_internal A i hi]
  change (guardLeft i.succ).val < (reflect i.succ (A.boundary i.succ)).val ∧
    (reflect i.succ (A.boundary i.succ)).val < (guardRight i.succ).val
  rw [reflect_val _ (Ioo_subset_Icc_self hx)]
  exact ⟨by linarith only [hright], by linarith only [hleft]⟩

theorem reflectedPartition (hn : 2 ≤ n) (A : OrderedPartition n) (hA : A.InGuards) :
    ∃ B : OrderedPartition n, B.order = A.order ∧
      B.boundary = reflectedBoundary A ∧ B.InGuards := by
  have hfirst : reflectedBoundary A 0 = 0 := by simp [reflectedBoundary, A.first]
  have hlast : reflectedBoundary A (Fin.last n) = 1 := by simp [reflectedBoundary, A.last]
  have hle (i : Block n) (hi : i.val < n) : reflectedBoundary A i ≤ guardRight i := by
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro _
      rw [hfirst]
      exact bot_le
    · intro hj
      exact (reflected_interior A hA j hj).2.le
  have hmono : StrictMono (reflectedBoundary A) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    apply (hle i.castSucc i.isLt).trans_lt
    apply (guard_adjacent hn i).trans_le
    by_cases hi : i.val + 1 < n
    · exact (reflected_interior A hA i hi).1.le
    · have he : i.succ = Fin.last n := Fin.ext (by simp; omega)
      rw [he, hlast]
      exact le_top
  exact ⟨⟨A.order, reflectedBoundary A, hmono, hfirst, hlast⟩, rfl, rfl,
    reflected_interior A hA⟩

private theorem sum_lt_const (i : Fin n) (m : ℝ) :
    (∑ j : Fin n, if j < i then m else 0) = (i.val : ℝ) * m := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.filter_gt_eq_Iio, Fin.card_Iio, nsmul_eq_mul]

private theorem massBefore_cake (i : Fin n) :
    massBefore .cake i = ((i.val : ℝ) + 1) * goodsMass n := by
  change goodsMass n + (∑ j : Fin n, if j < i then goodsMass n else 0) = _
  rw [sum_lt_const]
  ring

private theorem massBefore_burnt (i : Fin n) (hi : i.val + 1 < n) :
    massBefore .burntCake i = (i.val : ℝ) * burntMass n := by
  have he (j : Fin n) :
      (if j < i then blockMass .burntCake j.succ else 0) = if j < i then burntMass n else 0 := by
    by_cases hj : j < i
    · have hlt : j.val + 1 < n := by change j.val < i.val at hj; omega
      simp [blockMass, hj, hlt]
    · simp [hj]
  have hzero : blockMass .burntCake (0 : Block n) = 0 := by simp [blockMass]
  rw [massBefore, hzero, zero_add]
  simp only [he, sum_lt_const]

private theorem full_prefix (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n) :
    prefixValue (profile hn kind T p) 1 = 1 := by
  have h : Icc (0 : Point) 1 = univ := eq_univ_of_forall fun x => x.property
  unfold prefixValue CakeMeasure.eval
  rw [h]
  exact totals hn kind T p

private theorem reflected_prefix_identity (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (A : OrderedPartition n) (hA : A.InGuards) (k : Block n) :
    ((n : ℝ) - 1) * prefixValue (profile hn .burntCake T p) (A.boundary k) +
      ((n : ℝ) + 1) * prefixValue (profile hn .cake T p) (reflectedBoundary A k) =
      2 * (k.val : ℝ) := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [reflectedBoundary, A.first, prefixValue, CakeMeasure.eval, Measure.real]
  by_cases hi : i.val + 1 < n
  · have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hburnt : 0 < blockMass .burntCake i.succ := by
      simpa [blockMass, hi, burntMass] using (one_div_pos.mpr hm)
    have hgoods : 0 < blockMass .cake i.succ := one_div_pos.mpr hp
    have hx : A.boundary i.succ ∈ guard i.succ := Ioo_subset_Icc_self (hA i hi)
    have hy : reflect i.succ (A.boundary i.succ) ∈ guard i.succ :=
      (reflect_mem_involutive _ hx).1
    have hlocal : localPrefix .burntCake i (T i p) (A.boundary i.succ) =
        ((n : ℝ) + 1) / ((n : ℝ) - 1) *
          (goodsMass n - localPrefix .cake i (T i p) (reflect i.succ (A.boundary i.succ))) := rfl
    rw [reflected_internal A i hi, prefix_on_guard hn .burntCake T p _ i hx hburnt,
      prefix_on_guard hn .cake T p _ i hy hgoods, massBefore_cake, massBefore_burnt i hi,
      hlocal]
    simp only [burntMass, goodsMass, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hm.ne', hp.ne']
    ring
  · have he : i.succ = Fin.last n := Fin.ext (by simp; omega)
    have hlast : reflectedBoundary A (Fin.last n) = 1 := by simp [reflectedBoundary, A.last]
    rw [he, hlast, A.last, full_prefix, full_prefix]
    simp only [Fin.val_last, mul_one]
    ring

theorem reflected_piece_identity (hn : 2 ≤ n) (T : Table n) (A B : OrderedPartition n)
    (hA : A.InGuards) (hB : B.boundary = reflectedBoundary A) (p : Agent n) (j : Fin n) :
    ((n : ℝ) - 1) * (profile hn .burntCake T p).eval
        (A.boundary j.castSucc) (A.boundary j.succ) +
      ((n : ℝ) + 1) * (profile hn .cake T p).eval
        (B.boundary j.castSucc) (B.boundary j.succ) = 2 := by
  rw [prefix_sub _ (A.strictMono (Fin.castSucc_lt_succ (i := j))).le,
    prefix_sub _ (B.strictMono (Fin.castSucc_lt_succ (i := j))).le, hB]
  have hl := reflected_prefix_identity hn T p A hA j.castSucc
  have hr := reflected_prefix_identity hn T p A hA j.succ
  simp only [Fin.val_castSucc] at hl
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hr
  linarith only [hl, hr]

theorem reflectBurntDivision_correct (hn : 2 ≤ n) (T : Table n) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .burntCake (profile hn .burntCake T)) :
    ∃ B : OrderedPartition n, B.order = orderOfDivision D ∧ B.InGuards ∧
      B.toDivision.Complete ∧ B.toDivision.Connected ∧
      B.toDivision.Proportional .cake (profile hn .cake T) := by
  let h := burnt_positiveCount hn T D hc hi hp
  let A := orderedPartition D hc hi h
  have hA : A.InGuards := burnt_orderedPartition_inGuards hn T D hc hi hp
  obtain ⟨B, ho, hb, hg⟩ := reflectedPartition hn A hA
  have horder : orderOfDivision D = A.order := by
    simp only [orderOfDivision, dite_eq_left (show D.Complete ∧ D.Connected ∧ positiveCount D = n
      from ⟨hc, hi, h⟩)]
    rfl
  obtain ⟨hBC, hBI, hBR⟩ := B.toDivision_correct
  refine ⟨B, ho.trans horder.symm, hg, hBC, hBI, ?_⟩
  intro p
  obtain ⟨j, rfl⟩ := B.order.surjective p
  have he : B.order j = A.order j := congrFun (congrArg Equiv.toFun ho) j
  have hburnt := hp (A.order j)
  change _ ≤ (profile hn .burntCake T (A.order j)).total / (n : ℝ) at hburnt
  rw [A.piece_eval D (orderedPartition_represents D hc hi h), totals hn] at hburnt
  change (profile hn .cake T (B.order j)).total / (n : ℝ) ≤ _
  rw [B.piece_eval _ hBR, totals hn, he]
  have hidentity := reflected_piece_identity hn T A B hA hb (A.order j) j
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0 : ℝ) < n := by linarith
  have hm : 0 ≤ (n : ℝ) - 1 := by linarith
  have hp : 0 < (n : ℝ) + 1 := by linarith
  have hmass : ((n : ℝ) - 1) * (1 / (n : ℝ)) + ((n : ℝ) + 1) * (1 / (n : ℝ)) = 2 := by
    field_simp [h₀.ne']
    ring
  apply (mul_le_mul_iff_of_pos_left hp).mp
  linarith only [hidentity, hmass, mul_le_mul_of_nonneg_left hburnt hm]

theorem hardDivision_order_eq_hidden (hn : 2 ≤ n) (kind : Kind) (input : Information.HardInput n)
    (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional kind (profile hn kind input.2.val)) :
    orderOfDivision D = input.1.symm := by
  cases kind with
  | cake =>
    rw [orderOfDivision, dite_eq_left ⟨hc, hi, goods_positiveCount hn input.2.val D hp⟩]
    exact HiddenOrder.hardGoods_division_order hn input D hc hi hp
  | burntCake =>
    obtain ⟨B, ho, hg, _, _, hprop⟩ := reflectBurntDivision_correct hn input.2.val D hc hi hp
    exact ho.symm.trans (HiddenOrder.hardGoods_order_eq_hidden hn input B hg hprop)

end RandomizedProportionalCake.ReflectedOrder
