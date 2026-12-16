import SantaClaus.Algorithm.Round

/-! An augmentation takes exactly one previously unmatched good per
additional big recipient. Return an old small recipient to the uncovered
set when at least two of her goods were taken. -/
noncomputable section
namespace SantaClaus.Release
open Augment
open scoped Classical

def lost {I : Inst} (B A : Alloc I) (i : Fin I.n) : Finset (Fin I.m) :=
  Finset.univ.filter fun g => B g = some i ∧ A g ≠ none

def drop {I : Inst} (B A : Alloc I) : Finset (Fin I.n) :=
  Finset.univ.filter fun i => 2 ≤ (lost B A i).card

def rest {I : Inst} (B A : Alloc I) : Alloc I :=
  fun g => if A g ≠ none then none else
    (B g).bind fun i => if i ∈ drop B A then none else some i

variable {s : ExchangeInput} {B A : Alloc s.I} {t : ℕ}

def augmented (B : Alloc s.I) (ha : Success s A) : ExchangeInput where
  I := s.I
  h := s.h
  hn := s.hn
  depth := s.depth
  M := A
  R := (Owners A ∪ Owners (rest B A))ᶜ
  single := ha.single
  big := ha.big
  unmatched := by
    intro i hi g hg
    exact Finset.mem_compl.mp hi (Finset.mem_union.mpr (.inl ((Augment.mem _ _).mpr ⟨g,hg⟩)))

theorem rest_iff {I : Inst} {B A : Alloc I} (i : Fin I.n) (g : Fin I.m) :
    rest B A g = some i ↔ B g = some i ∧ A g = none ∧ i ∉ drop B A := by
  by_cases ha : A g = none
  · cases hb : B g with
    | none => simp [rest,ha,hb]
    | some j =>
      by_cases hi : j = i
      · subst j
        by_cases hd : i ∈ drop B A <;> simp [rest,ha,hb,hd]
      · by_cases hd : j ∈ drop B A <;> simp [rest,ha,hb,hd,hi]
  · simp [rest,ha]

theorem mass {I : Inst} (M : Alloc I)
    (hu : ∀ i g k, M g = some i → M k = some i → g = k) :
    (Owners M).card = ∑ g, if M g = none then 0 else 1 := by
  have hr (i : Fin I.n) : (∑ g, if M g = some i then (1 : ℕ) else 0) =
      if i ∈ Owners M then 1 else 0 := by
    by_cases hi : i ∈ Owners M
    · obtain ⟨g,hg⟩ := (Augment.mem _ _).mp hi
      rw [Finset.sum_eq_single g,ite_eq_left hg,ite_eq_left hi]
      · exact fun k _ hk => ite_eq_right fun he => hk (hu i k g he hg)
      · simp
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun g _ => ite_eq_right fun he =>
        hi ((Augment.mem _ _).mpr ⟨g,he⟩)
  calc
    _ = ∑ i, ∑ g, if M g = some i then (1 : ℕ) else 0 := by simp [hr]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => by cases he : M g <;> simp

theorem losses (h : Round s B t) (ha : Success s A) :
    2 * (drop B A).card ≤ (s.R.card + 1) / 2 := by
  have hr : 2 * (drop B A).card ≤ ∑ i, (lost B A i).card := by
    calc
      _ = ∑ _i ∈ drop B A, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ drop B A, (lost B A i).card :=
        Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hl : (Owners s.M).card + (∑ i, (lost B A i).card) ≤ (Owners A).card := by
    have he (i : Fin s.I.n) : (lost B A i).card =
        ∑ g, if B g = some i ∧ A g ≠ none then 1 else 0 := by simp [lost]
    simp only [mass s.M s.single,mass A ha.single,he]
    rw [Finset.sum_comm (f := fun i g => if B g = some i ∧ A g ≠ none then 1 else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases hg : A g = none
    · have hm : s.M g = none := not_ne_iff.mp fun hm => ha.goods g hm hg
      simp [hg,hm]
    · cases hb : B g with
      | none => simp [hg]; split <;> omega
      | some i => simp [hg,h.outside i g hb]
  have := ha.count
  omega

theorem retain (h : Round s B t) (A : Alloc s.I) (i : Fin s.I.n)
    (hi : i ∈ Owners B) (hd : i ∉ drop B A) :
    roundFloor s.I.n s.h (t+1) ≤ util s.I (rest B A) i := by
  obtain ⟨ht,hv⟩ := h.value i hi
  have hb : util s.I B i =
      util s.I (rest B A) i + ∑ g ∈ lost B A i, s.I.v i g := by
    rw [util,util,lost,Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hx : A g = none <;> simp [rest_iff,hx,hd]
  let δ := 1 / (lossSC s.I.n s.h : ℚ)
  have hc : (lost B A i).card ≤ 1 := by
    by_contra! hc
    exact hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
  have hl : ∑ g ∈ lost B A i, s.I.v i g ≤ δ := by
    calc
      _ ≤ ∑ _g ∈ lost B A i, δ :=
        Finset.sum_le_sum fun g hg => (h.small i g (Finset.mem_filter.mp hg).2.1).le
      _ = ((lost B A i).card : ℚ) * δ := by simp
      _ ≤ δ := mul_le_of_le_one_left (by unfold δ; positivity) (by exact_mod_cast hc)
  exact (roundFloor_augment ht hv).trans (sub_le_iff_le_add.mpr
    (hb.le.trans (add_le_add_right hl _)))

theorem update (h : Round s B t) (ha : Success s A) :
    Round (augmented B ha) (rest B A) (t+1) := by
  refine ⟨?_,?_,?_,rfl,?_⟩
  · exact fun i g hg => ((rest_iff i g).mp hg).2.1
  · exact fun i g hg => h.small i g ((rest_iff i g).mp hg).1
  · apply Finset.disjoint_left.mpr
    intro i ha' hb
    obtain ⟨g,hg⟩ := (Augment.mem _ _).mp hb
    exact h.clear ((Augment.mem _ _).mpr ⟨g,((rest_iff _ _).mp hg).1⟩) (ha.starts ha')
  · intro i hi
    obtain ⟨g,hg⟩ := (Augment.mem _ _).mp hi
    obtain ⟨hb,_,hi'⟩ := (rest_iff i g).mp hg
    exact ⟨Nat.zero_lt_succ _,retain h A i ((Augment.mem _ _).mpr ⟨g,hb⟩) hi'⟩

theorem progress (h : Round s B t) (ha : Success s A)
    (ht : t+1 ≤ 4 * roundsLog s.I.n) : 4 * (augmented B ha).R.card ≤ 3 * s.R.card := by
  have hs : Owners B ⊆ Owners (rest B A) ∪ drop B A := by
    intro i hi
    by_cases hd : i ∈ drop B A
    · exact Finset.mem_union.mpr (.inr hd)
    have hpos : 0 < util s.I (rest B A) i := by
      have hh : 1 / (lossSC s.I.n s.h : ℚ) < roundFloor s.I.n s.h (t+1) :=
        roundFloor_gt (Nat.zero_lt_succ _) ht
      exact (lt_of_le_of_lt (by positivity) hh).trans_le (retain h A i hi hd)
    by_contra he
    have hz : util s.I (rest B A) i = 0 := Finset.sum_eq_zero fun g _ =>
      ite_eq_right fun hg => he (Finset.mem_union.mpr (.inl ((Augment.mem _ _).mpr ⟨g,hg⟩)))
    exact hpos.ne' hz
  have hl := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hc := (update h ha).count
  change (Owners A).card + (Owners (rest B A)).card + (augmented B ha).R.card = s.I.n at hc
  apply progress_augment (losses h ha)
  have h₁ := h.count
  have h₂ := ha.count
  omega

end SantaClaus.Release
