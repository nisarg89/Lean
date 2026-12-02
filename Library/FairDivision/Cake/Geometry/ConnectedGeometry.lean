import FairDivision.Cake.Model
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite

/-! Ordered interval representations of connected cake divisions. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.ConnectedGeometry

open Set MeasureTheory

variable {n : ℕ}

def hullLeft (D : Division n) (p : Agent n) : Point := sInf (D.piece p)
def hullRight (D : Division n) (p : Agent n) : Point := sSup (D.piece p)

abbrev PositiveAgent (D : Division n) := { p : Agent n // hullLeft D p < hullRight D p }

noncomputable instance (D : Division n) : Fintype (PositiveAgent D) := by
  classical
  exact Subtype.fintype _

def positiveCount (D : Division n) : ℕ := Fintype.card (PositiveAgent D)

theorem piece_subset_hull (D : Division n) (p : Agent n) :
    D.piece p ⊆ Icc (hullLeft D p) (hullRight D p) :=
  fun _ hx => ⟨sInf_le hx, le_sSup hx⟩

theorem hull_interior_subset (D : Division n) (hi : D.Connected) (p : Agent n) :
    Ioo (hullLeft D p) (hullRight D p) ⊆ D.piece p := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := sInf_lt_iff.mp hx.1
  obtain ⟨b, hb, hxb⟩ := lt_sSup_iff.mp hx.2
  rcases hi p with h | ⟨I, h⟩
  · simp [h] at ha
  rw [h] at ha hb ⊢
  rcases I with ⟨l, r, e, f⟩
  change ((if e then l ≤ x else l < x) ∧ (if f then x ≤ r else x < r))
  constructor
  · cases e
    · exact (show l < a from ha.1).trans hax
    · exact (show l ≤ a from ha.1).trans hax.le
  · cases f
    · exact hxb.trans (show b < r from hb.2)
    · exact hxb.le.trans (show b ≤ r from hb.2)

theorem piece_real_eq_hull (D : Division n) (hi : D.Connected) (μ : CakeMeasure)
    (p : Agent n) : μ.measure.real (D.piece p) = μ.eval (hullLeft D p) (hullRight D p) := by
  have he : Ioo (hullLeft D p) (hullRight D p) =ᵐ[μ.measure]
      Icc (hullLeft D p) (hullRight D p) := Ioo_ae_eq_Icc
  apply measureReal_congr
  filter_upwards [he] with x hx
  exact propext ⟨fun h => piece_subset_hull D p h, fun h => hull_interior_subset D hi p
    ((show x ∈ Ioo (hullLeft D p) (hullRight D p) ↔
        x ∈ Icc (hullLeft D p) (hullRight D p) from iff_of_eq hx).mpr h)⟩

theorem null_of_not_positive (D : Division n) (μ : CakeMeasure) {p : Agent n}
    (hp : ¬ hullLeft D p < hullRight D p) : μ.measure (D.piece p) = 0 := by
  apply measure_mono_null (show D.piece p ⊆ {hullLeft D p} from ?_) (measure_singleton _)
  intro x hx
  have h := piece_subset_hull D p hx
  exact le_antisymm (h.2.trans (le_of_not_gt hp)) h.1

private theorem piece_cover (D : Division n) (hc : D.Complete) (x : Point) :
    ∃ p, x ∈ D.piece p := by
  obtain ⟨j, hj, _⟩ := hc x
  exact ⟨(D.2 j).1, mem_iUnion.mpr ⟨j, by simpa using hj⟩⟩

private theorem piece_owner_unique (D : Division n) (hc : D.Complete)
    {p q : Agent n} {x : Point} (hp : x ∈ D.piece p) (hq : x ∈ D.piece q) : p = q := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  obtain ⟨k, hk⟩ := mem_iUnion.mp hq
  split at hj <;> split at hk <;> try contradiction
  rename_i hj' hk'
  obtain ⟨l, _, huniq⟩ := hc x
  exact hj'.symm.trans ((congrArg (fun i => (D.2 i).1)
    ((huniq j hj).trans (huniq k hk).symm)).trans hk')

private theorem positive_hulls_separate (D : Division n) (hc : D.Complete) (hi : D.Connected)
    {p q : PositiveAgent D} (hpq : p ≠ q) :
    hullRight D p ≤ hullLeft D q ∨ hullRight D q ≤ hullLeft D p := by
  by_contra! h
  have hlt : max (hullLeft D p) (hullLeft D q) < min (hullRight D p) (hullRight D q) :=
    lt_min (max_lt p.property h.1) (max_lt h.2 q.property)
  obtain ⟨x, hx, hx'⟩ := exists_between hlt
  exact hpq (Subtype.ext (piece_owner_unique D hc
    (hull_interior_subset D hi p ⟨(le_max_left ..).trans_lt hx, hx'.trans_le (min_le_left ..)⟩)
    (hull_interior_subset D hi q ⟨(le_max_right ..).trans_lt hx, hx'.trans_le (min_le_right ..)⟩)))

private theorem hullLeft_injective (D : Division n) (hc : D.Complete) (hi : D.Connected) :
    Function.Injective (fun p : PositiveAgent D => hullLeft D p) := by
  intro p q hpq
  by_contra hne
  change hullLeft D p = hullLeft D q at hpq
  exact (positive_hulls_separate D hc hi hne).elim
    (fun h => (not_lt_of_ge (h.trans_eq hpq.symm)) p.property)
    (fun h => (not_lt_of_ge (h.trans_eq hpq)) q.property)

/-- The increasing order of the positive-length hulls is independent of entry order
and of the witnesses to connectedness. -/
def positiveOrder (D : Division n) (hc : D.Complete) (hi : D.Connected) :
    Fin (positiveCount D) ≃ PositiveAgent D :=
  letI : LinearOrder (PositiveAgent D) := LinearOrder.lift' (fun p => hullLeft D p)
    (hullLeft_injective D hc hi)
  (Fintype.orderIsoFinOfCardEq (PositiveAgent D) rfl).toEquiv

theorem positiveOrder_left_strictMono (D : Division n) (hc : D.Complete) (hi : D.Connected) :
    StrictMono (fun j => hullLeft D (positiveOrder D hc hi j)) := by
  let l : LinearOrder (PositiveAgent D) := LinearOrder.lift' (fun p => hullLeft D p)
    (hullLeft_injective D hc hi)
  let e := @Fintype.orderIsoFinOfCardEq (PositiveAgent D) l _ (positiveCount D) rfl
  intro i j hij
  exact @OrderIso.strictMono _ _ _ l.toPreorder e i j hij

private theorem positiveOrder_separate (D : Division n) (hc : D.Complete) (hi : D.Connected)
    {i j : Fin (positiveCount D)} (h : i < j) :
    hullRight D (positiveOrder D hc hi i) ≤ hullLeft D (positiveOrder D hc hi j) := by
  have hleft := positiveOrder_left_strictMono D hc hi h
  rcases positive_hulls_separate D hc hi
    (fun he => h.ne ((positiveOrder D hc hi).injective he)) with h' | h'
  · exact h'
  · exact False.elim (not_lt_of_ge ((positiveOrder D hc hi j).property.le.trans h') hleft)

theorem exists_positive_between (D : Division n) (hc : D.Complete) {a b : Point}
    (hab : a < b) :
    ∃ p : PositiveAgent D, ∃ x ∈ Ioo a b, x ∈ Ioo (hullLeft D p) (hullRight D p) := by
  classical
  let bad := range (hullLeft D) ∪ range (hullRight D)
  have hbad : bad.Finite := (finite_range _).union (finite_range _)
  obtain ⟨x, hx, hnot⟩ := not_subset.mp (show ¬ Ioo a b ⊆ bad from
    fun h => (Ioo_infinite hab) (hbad.subset h))
  obtain ⟨p, hp⟩ := piece_cover D hc x
  have ⟨hl, hr⟩ := piece_subset_hull D p hp
  have hl' : hullLeft D p < x := hl.lt_of_ne fun he => hnot (Or.inl ⟨p, he⟩)
  have hr' : x < hullRight D p := hr.lt_of_ne fun he => hnot (Or.inr ⟨p, he.symm⟩)
  exact ⟨⟨p, hl'.trans hr'⟩, x, hx, hl', hr'⟩

theorem positiveCount_pos (D : Division n) (hc : D.Complete) : 0 < positiveCount D := by
  obtain ⟨p, _⟩ := exists_positive_between D hc (show (0 : Point) < 1 by norm_num)
  exact Fintype.card_pos_iff.mpr ⟨p⟩

theorem positiveCount_le (D : Division n) : positiveCount D ≤ n := by
  simpa [positiveCount] using Fintype.card_le_of_injective
    (fun p : PositiveAgent D => p.val) Subtype.val_injective

/-- Boundaries are the sorted left hull endpoints, followed by the cake's right endpoint. -/
def positiveBoundary (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (j : Fin (positiveCount D + 1)) : Point :=
  if hj : j.val < positiveCount D then hullLeft D (positiveOrder D hc hi ⟨j.val, hj⟩) else 1

theorem positiveBoundary_left (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (j : Fin (positiveCount D)) : positiveBoundary D hc hi j.castSucc =
      hullLeft D (positiveOrder D hc hi j) := by
  simp [positiveBoundary, j.isLt]

theorem positiveBoundary_last (D : Division n) (hc : D.Complete) (hi : D.Connected) :
    positiveBoundary D hc hi (Fin.last _) = 1 := by simp [positiveBoundary]

theorem positiveBoundary_first (D : Division n) (hc : D.Complete) (hi : D.Connected) :
    positiveBoundary D hc hi 0 = 0 := by
  let z : Fin (positiveCount D) := ⟨0, positiveCount_pos D hc⟩
  change positiveBoundary D hc hi z.castSucc = 0
  rw [positiveBoundary_left]
  apply le_antisymm _ (show (0 : Point) ≤ _ from bot_le)
  by_contra! h
  obtain ⟨p, x, hx, hxp⟩ := exists_positive_between D hc h
  obtain ⟨k, rfl⟩ := (positiveOrder D hc hi).surjective p
  exact (not_lt_of_ge ((positiveOrder_left_strictMono D hc hi).monotone
    (show z ≤ k from Nat.zero_le _))) (hxp.1.trans hx.2)

theorem positiveBoundary_right (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (j : Fin (positiveCount D)) : positiveBoundary D hc hi j.succ =
      hullRight D (positiveOrder D hc hi j) := by
  let r := hullRight D (positiveOrder D hc hi j)
  have hr : ∀ k : Fin (positiveCount D),
      k ≤ j → hullRight D (positiveOrder D hc hi k) ≤ r := by
    intro k hk
    rcases lt_or_eq_of_le hk with h | rfl
    · exact (positiveOrder_separate D hc hi h).trans (positiveOrder D hc hi j).property.le
    · exact le_rfl
  by_cases hj : j.val + 1 < positiveCount D
  · let i : Fin (positiveCount D) := ⟨j.val + 1, hj⟩
    change positiveBoundary D hc hi i.castSucc = r
    rw [positiveBoundary_left]
    apply le_antisymm _ (positiveOrder_separate D hc hi (show j < i from Nat.lt_succ_self _))
    by_contra! h
    obtain ⟨p, x, hx, hxp⟩ := exists_positive_between D hc h
    obtain ⟨k, rfl⟩ := (positiveOrder D hc hi).surjective p
    rcases le_or_gt k j with hk | hk
    · exact (not_lt_of_ge (hr k hk)) (hx.1.trans hxp.2)
    · exact (not_lt_of_ge ((positiveOrder_left_strictMono D hc hi).monotone
        (show i ≤ k from hk))) (hxp.1.trans hx.2)
  · have he : j.succ = Fin.last (positiveCount D) := Fin.ext (by simp; omega)
    rw [he, positiveBoundary_last]
    apply le_antisymm _ (show r ≤ (1 : Point) from le_top)
    by_contra! h
    obtain ⟨p, x, hx, hxp⟩ := exists_positive_between D hc h
    obtain ⟨k, rfl⟩ := (positiveOrder D hc hi).surjective p
    have hk : k ≤ j := show k.val ≤ j.val by have := k.isLt; omega
    exact (not_lt_of_ge (hr k hk)) (hx.1.trans hxp.2)

theorem positiveBoundary_strictMono (D : Division n) (hc : D.Complete) (hi : D.Connected) :
    StrictMono (positiveBoundary D hc hi) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  rw [positiveBoundary_left, positiveBoundary_right]
  exact (positiveOrder D hc hi j).property

theorem positiveBoundary_represents (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (j : Fin (positiveCount D)) :
    Ioo (positiveBoundary D hc hi j.castSucc) (positiveBoundary D hc hi j.succ) ⊆
      D.piece (positiveOrder D hc hi j) ∧
    D.piece (positiveOrder D hc hi j) ⊆
      Icc (positiveBoundary D hc hi j.castSucc) (positiveBoundary D hc hi j.succ) := by
  rw [positiveBoundary_left, positiveBoundary_right]
  exact ⟨hull_interior_subset D hi _, piece_subset_hull D _⟩

structure OrderedPartition (n : ℕ) where
  order : Equiv.Perm (Fin n)
  boundary : Fin (n + 1) → Point
  strictMono : StrictMono boundary
  first : boundary 0 = 0
  last : boundary (Fin.last n) = 1

def OrderedPartition.Represents (A : OrderedPartition n) (D : Division n) : Prop :=
  ∀ j : Fin n,
    Ioo (A.boundary j.castSucc) (A.boundary j.succ) ⊆ D.piece (A.order j) ∧
    D.piece (A.order j) ⊆ Icc (A.boundary j.castSucc) (A.boundary j.succ)

def orderedPartition (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (h : positiveCount D = n) : OrderedPartition n := by
  let e : PositiveAgent D ≃ Agent n := Equiv.ofBijective Subtype.val
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Subtype.val_injective, h.trans (Fintype.card_fin n).symm⟩)
  refine ⟨((finCongr h.symm).trans (positiveOrder D hc hi)).trans e,
    (positiveBoundary D hc hi) ∘ Fin.cast (congrArg Nat.succ h.symm),
    (positiveBoundary_strictMono D hc hi).comp (Fin.cast_strictMono _),
    positiveBoundary_first D hc hi, ?_⟩
  change positiveBoundary D hc hi (Fin.cast _ (Fin.last n)) = 1
  rw [show Fin.cast (congrArg Nat.succ h.symm) (Fin.last n) =
    Fin.last (positiveCount D) from Fin.ext h.symm, positiveBoundary_last]

theorem orderedPartition_represents (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (h : positiveCount D = n) : (orderedPartition D hc hi h).Represents D := by
  intro j
  exact positiveBoundary_represents D hc hi (Fin.cast h.symm j)

theorem OrderedPartition.piece_eval (A : OrderedPartition n) (D : Division n)
    (hAD : A.Represents D) (μ : CakeMeasure) (j : Fin n) :
    μ.measure.real (D.piece (A.order j)) =
      μ.eval (A.boundary j.castSucc) (A.boundary j.succ) := by
  apply le_antisymm (measureReal_mono (hAD j).2)
  exact le_trans (le_of_eq (measureReal_congr (Ioo_ae_eq_Icc (μ := μ.measure))).symm)
    (measureReal_mono (hAD j).1)

theorem orderedPartition_order_strictMono (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (h : positiveCount D = n) :
    StrictMono (fun j => hullLeft D ((orderedPartition D hc hi h).order j)) :=
  (positiveOrder_left_strictMono D hc hi).comp (Fin.cast_strictMono h.symm)

private def OrderedPartition.interval (A : OrderedPartition n) (j : Fin n) : Interval :=
  (A.boundary j.castSucc, A.boundary j.succ, true, j.val + 1 == n)

def OrderedPartition.toDivision (A : OrderedPartition n) : Division n :=
  ⟨n, fun j => (A.order j, A.interval j)⟩

private theorem OrderedPartition.piece_toDivision (A : OrderedPartition n) (j : Fin n) :
    A.toDivision.piece (A.order j) = (A.interval j).points := by
  ext x
  simp only [Division.piece, mem_iUnion, OrderedPartition.toDivision]
  constructor
  · rintro ⟨k, hk⟩
    by_cases he : A.order k = A.order j
    · have h := A.order.injective he
      subst k
      simpa using hk
    · simp [he] at hk
  · exact fun hx => ⟨j, by simpa using hx⟩

private theorem OrderedPartition.interval_bounds (A : OrderedPartition n) (j : Fin n) :
    Ioo (A.boundary j.castSucc) (A.boundary j.succ) ⊆ (A.interval j).points ∧
    (A.interval j).points ⊆ Icc (A.boundary j.castSucc) (A.boundary j.succ) := by
  constructor
  · intro x hx
    by_cases h : j.val + 1 = n
    · simpa [Interval.points, OrderedPartition.interval, h] using And.intro hx.1.le hx.2.le
    · simpa [Interval.points, OrderedPartition.interval, h] using And.intro hx.1.le hx.2
  · intro x hx
    by_cases h : j.val + 1 = n
    · simpa [Interval.points, OrderedPartition.interval, h] using hx
    · have hx' : A.boundary j.castSucc ≤ x ∧ x < A.boundary j.succ := by
        simpa [Interval.points, OrderedPartition.interval, h] using hx
      exact ⟨hx'.1, hx'.2.le⟩

private theorem OrderedPartition.toDivision_complete (A : OrderedPartition n) :
    A.toDivision.Complete := by
  classical
  intro x
  have hn : 0 < n := by
    by_contra! h
    have he : (Fin.last n : Fin (n + 1)) = 0 := Fin.ext (by rw [Fin.val_zero]; simp; omega)
    exact (show (0 : Point) ≠ 1 by norm_num) (A.first.symm.trans (he ▸ A.last))
  let s := Finset.univ.filter (fun j : Fin n => A.boundary j.castSucc ≤ x)
  have hs : s.Nonempty := by
    let z : Fin n := ⟨0, hn⟩
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change A.boundary 0 ≤ x
    rw [A.first]
    exact bot_le
  let j := s.max' hs
  have jl : A.boundary j.castSucc ≤ x := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have jr : ∀ k : Fin n, A.boundary k.castSucc ≤ x → k ≤ j := fun k hk =>
    s.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  refine ⟨j, ?_, ?_⟩
  · change x ∈ (A.interval j).points
    by_cases h : j.val + 1 = n
    · have hlast : j.succ = Fin.last n := Fin.ext h
      simpa [Interval.points, OrderedPartition.interval, h] using
        And.intro jl (show x ≤ A.boundary j.succ by rw [hlast, A.last]; exact le_top)
    · let k : Fin n := ⟨j.val + 1, by have := j.isLt; omega⟩
      have hx : x < A.boundary j.succ := lt_of_not_ge fun hh =>
        (show ¬ k ≤ j from Nat.not_succ_le_self _) (jr k hh)
      simpa [Interval.points, OrderedPartition.interval, h] using And.intro jl hx
  · intro k hk
    change x ∈ (A.interval k).points at hk
    have hle := jr k ((A.interval_bounds k).2 hk).1
    apply le_antisymm hle
    by_contra hnot
    have hlt : k.val < j.val := lt_of_not_ge hnot
    have hlast : k.val + 1 ≠ n := by have := j.isLt; omega
    simp [Interval.points, OrderedPartition.interval, hlast] at hk
    exact hk.2.not_ge ((A.strictMono.monotone (show k.succ ≤ j.castSucc from hlt)).trans jl)

theorem OrderedPartition.toDivision_correct (A : OrderedPartition n) :
    A.toDivision.Complete ∧ A.toDivision.Connected ∧ A.Represents A.toDivision := by
  refine ⟨A.toDivision_complete, ?_, ?_⟩
  · intro p
    obtain ⟨j, rfl⟩ := A.order.surjective p
    exact Or.inr ⟨A.interval j, A.piece_toDivision j⟩
  · intro j
    rw [A.piece_toDivision j]
    exact A.interval_bounds j

end FairDivision.Cake.ConnectedGeometry
