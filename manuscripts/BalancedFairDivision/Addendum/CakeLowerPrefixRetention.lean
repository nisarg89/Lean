import BalancedFairDivision.Addendum.CakePrefixGeometry
import BalancedFairDivision.Addendum.CakeQueryLowerRealizeFour
import Mathlib.MeasureTheory.Measure.Real

/-!
# Length and retention before selecting a copy

The a.e. output contract is converted to ordered interval slots. Absolute continuity
ensures the valuation of an output is unaffected by this change of representative.
The length argument uses `sum_length_eq_one` and `share_length_lower_bound`; the
prefix argument uses `meets_outside_of_length` and `exists_supported_retention`.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerPrefixRetention

open MeasureTheory Set CakeQueryModel CakeQueryLowerHeadline
open BalancedFairDivision.Addendum.CakePrefixGeometry
open scoped BigOperators

abbrev Slot := Fin 16 × Bool

/-- Ordered representatives of the two interval components, padding with degenerate slots. -/
structure OrderedSlots (d : Division 16) where
  left : Slot → ℝ
  right : Slot → ℝ
  left_nonneg : ∀ s, 0 ≤ left s
  right_le_one : ∀ s, right s ≤ 1
  endpoints : ∀ s, left s ≤ right s
  ordered : ∀ i, right (i, false) ≤ left (i, true)
  represents : ∀ i, d i =ᵐ[volume] share left right i

private def OrderedPair (l r : Bool → ℝ) : Prop :=
  (∀ b, 0 ≤ l b) ∧ (∀ b, r b ≤ 1) ∧ (∀ b, l b ≤ r b) ∧ r false ≤ l true

private theorem pack_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ l r : Bool → ℝ, OrderedPair l r ∧
      Icc a b = Icc (l false) (r false) ∪ Icc (l true) (r true) := by
  refine ⟨fun s => if s then b else a, fun _ => b, ⟨?_, fun _ => hb, ?_, le_rfl⟩, ?_⟩
  · intro s
    cases s
    · exact ha
    · exact ha.trans hab
  · intro s
    cases s
    · exact hab
    · exact le_rfl
  · change Icc a b = Icc a b ∪ Icc b b
    exact (union_eq_left.mpr (Icc_subset_Icc hab le_rfl)).symm

private theorem pack_pair {a b c e : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hce : c ≤ e) (he : e ≤ 1) (hac : a ≤ c) :
    ∃ l r : Bool → ℝ, OrderedPair l r ∧
      Icc a b ∪ Icc c e = Icc (l false) (r false) ∪ Icc (l true) (r true) := by
  by_cases hbc : b ≤ c
  · refine ⟨fun s => if s then c else a, fun s => if s then e else b,
      ⟨?_, ?_, ?_, hbc⟩, rfl⟩
    · intro s
      cases s <;> assumption
    · intro s
      cases s <;> assumption
    · intro s
      cases s <;> assumption
  · rw [Icc_union_Icc' (le_of_not_ge hbc) (hac.trans hce), min_eq_left hac]
    exact pack_one ha (hab.trans (le_max_left _ _)) (max_le hb he)

private theorem pack_piece {S : Set ℝ} (hS : IsTwoIntervalUnion S) :
    ∃ l r : Bool → ℝ, OrderedPair l r ∧
      S =ᵐ[volume] Icc (l false) (r false) ∪ Icc (l true) (r true) := by
  classical
  obtain ⟨I, hcard, hbds, hrep⟩ := hS
  have bounds (p : ℝ × ℝ) (hp : p ∈ I) : 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by
    obtain ⟨hle, hsub⟩ := hbds p hp
    exact ⟨(hsub ⟨le_rfl, hle⟩).1, hle, (hsub ⟨hle, le_rfl⟩).2⟩
  have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with hz | ho | ht
  · have hS0 : S =ᵐ[volume] (∅ : Set ℝ) := by
      simpa [Finset.card_eq_zero.mp hz] using hrep
    refine ⟨fun _ => 0, fun _ => 0, ⟨fun _ => le_rfl, fun _ => zero_le_one,
      fun _ => le_rfl, le_rfl⟩, hS0.trans ?_⟩
    symm
    simp
  · obtain ⟨p, hI⟩ := Finset.card_eq_one.mp ho
    have hp : p ∈ I := by simp [hI]
    obtain ⟨ha, hab, hb⟩ := bounds p hp
    have hS1 : S =ᵐ[volume] Icc p.1 p.2 := by
      have heq : (⋃ q ∈ I, Icc q.1 q.2) = Icc p.1 p.2 := by
        ext x
        simp only [hI, mem_iUnion, exists_prop, Finset.mem_singleton, exists_eq_left]
      rwa [heq] at hrep
    obtain ⟨l, r, hpair, heq⟩ := pack_one ha hab hb
    exact ⟨l, r, hpair, by simpa only [← heq] using hS1⟩
  · obtain ⟨p, q, _, hI⟩ := Finset.card_eq_two.mp ht
    have hp : p ∈ I := by simp [hI]
    have hq : q ∈ I := by simp [hI]
    obtain ⟨ha, hab, hb⟩ := bounds p hp
    obtain ⟨hc, hce, he⟩ := bounds q hq
    have hS2 : S =ᵐ[volume] Icc p.1 p.2 ∪ Icc q.1 q.2 := by
      have eqUnion : (⋃ t ∈ I, Icc t.1 t.2) = Icc p.1 p.2 ∪ Icc q.1 q.2 := by
        ext x
        constructor
        · intro hx
          obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
          rw [hI, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Or.inl hxt
          · exact Or.inr hxt
        · rintro (hx | hx)
          · exact mem_iUnion₂.mpr ⟨p, hp, hx⟩
          · exact mem_iUnion₂.mpr ⟨q, hq, hx⟩
      rwa [eqUnion] at hrep
    rcases le_total p.1 q.1 with hpq | hqp
    · obtain ⟨l, r, hpair, heq⟩ := pack_pair ha hab hb hc hce he hpq
      exact ⟨l, r, hpair, by simpa only [← heq] using hS2⟩
    · rw [union_comm] at hS2
      obtain ⟨l, r, hpair, heq⟩ := pack_pair hc hce he ha hab hb hqp
      exact ⟨l, r, hpair, by simpa only [← heq] using hS2⟩

theorem exists_orderedSlots {d : Division 16} (htwo : ∀ i, IsTwoIntervalUnion (d i)) :
    Nonempty (OrderedSlots d) := by
  choose l r hpair hrep using fun i => pack_piece (htwo i)
  exact ⟨⟨fun s => l s.1 s.2, fun s => r s.1 s.2,
    fun s => (hpair s.1).1 s.2, fun s => (hpair s.1).2.1 s.2,
    fun s => (hpair s.1).2.2.1 s.2, fun i => (hpair i).2.2.2, hrep⟩⟩

theorem OrderedSlots.disjoint {d : Division 16} (slots : OrderedSlots d) (hd : IsComplete d) :
    Pairwise fun s t => Disjoint (Ioo (slots.left s) (slots.right s))
      (Ioo (slots.left t) (slots.right t)) := by
  have sub (s : Slot) : Ioo (slots.left s) (slots.right s) ⊆ share slots.left slots.right s.1 := by
    obtain ⟨i, b⟩ := s
    intro x hx
    cases b
    · exact Or.inl (Ioo_subset_Icc_self hx)
    · exact Or.inr (Ioo_subset_Icc_self hx)
  intro s t hst
  apply Set.disjoint_left.mpr
  intro x hx ht
  by_cases hij : s.1 = t.1
  · obtain ⟨i, b⟩ := s
    obtain ⟨j, c⟩ := t
    change i = j at hij
    subst j
    cases b <;> cases c
    · exact hst rfl
    · exact (not_lt_of_ge (hx.2.le.trans (slots.ordered i))) ht.1
    · exact (not_lt_of_ge (ht.2.le.trans (slots.ordered i))) hx.1
    · exact hst rfl
  · have hzero : volume (share slots.left slots.right s.1 ∩
        share slots.left slots.right t.1) = 0 := by
      rw [← measure_congr (ae_eq_set_inter (slots.represents s.1) (slots.represents t.1))]
      exact hd.2 hij
    have hsub : Ioo x (min (slots.right s) (slots.right t)) ⊆
        share slots.left slots.right s.1 ∩ share slots.left slots.right t.1 := by
      intro y hy
      exact ⟨sub s ⟨hx.1.trans hy.1, hy.2.trans_le (min_le_left _ _)⟩,
        sub t ⟨ht.1.trans hy.1, hy.2.trans_le (min_le_right _ _)⟩⟩
    have hp : 0 < volume (Ioo x (min (slots.right s) (slots.right t))) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
      exact lt_min hx.2 ht.2
    exact hp.ne' (measure_mono_null hsub hzero)

/-- The balanced lower bound for the original output sets. -/
theorem length_ge {d : Division 16} {ε : ℝ} (hd : IsComplete d)
    (htwo : ∀ i, IsTwoIntervalUnion (d i)) (hbal : IsBalanced ε d) (i : Fin 16) :
    1 / 16 - ε ≤ volume.real (d i) := by
  have hsum := CakeQueryLowerRealizeFour.sum_length_eq_one hd htwo
  refine share_length_lower_bound (fun j => volume.real (d j)) ε hsum.ge ?_ i
  intro j k
  have h := hbal k j
  linarith

/-- Envy-freeness and a.e. completeness imply proportionality for the supported profile. -/
theorem own_value_ge {profile : Profile (Fin 16)} {d : Division 16}
    (hd : IsComplete d) (hef : IsEnvyFree profile d)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ)) (i : Fin 16) :
    1 / 16 ≤ (profile i).measure.real (d i) := by
  let μ := (profile i).measure
  have hfull : μ.real (⋃ j, d j) = 1 := by
    rw [measureReal_congr ((hac i).ae_eq hd.1)]
    simp [μ, Measure.real, (profile i).full]
  have hsum : 1 ≤ ∑ j, μ.real (d j) := by
    rw [← hfull]
    exact measureReal_iUnion_fintype_le (μ := μ) d
  have hupper : ∑ j, μ.real (d j) ≤ ∑ _j : Fin 16, μ.real (d i) :=
    Finset.sum_le_sum fun j _ => hef i j
  have h := hsum.trans hupper
  simp at h
  change 1 / 16 ≤ μ.real (d i)
  linarith

/-- The value of a slot clipped to the valued prefix. -/
noncomputable def prefixValue {d : Division 16} (profile : Profile (Fin 16))
    (slots : OrderedSlots d) (extent : ℝ) (s : Slot) : ℝ :=
  (profile s.1).measure.real (Icc (slots.left s) (slots.right s) ∩ Icc 0 extent)

private theorem exists_positive_slot {profile : Profile (Fin 16)} {d : Division 16}
    (slots : OrderedSlots d) (hd : IsComplete d) (hef : IsEnvyFree profile d)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ)) {extent : ℝ}
    (hprefix : ∀ i, (profile i).measure (Icc 0 extent) = 1) (i : Fin 16) :
    ∃ b : Bool, 0 < prefixValue profile slots extent (i, b) := by
  let μ := (profile i).measure
  have hconull : μ (Icc (0 : ℝ) extent)ᶜ = 0 := by
    change (profile i).measure (Icc (0 : ℝ) extent)ᶜ = 0
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hprefix i, measure_univ, tsub_self]
  have own : 0 < μ.real (share slots.left slots.right i) := by
    rw [← measureReal_congr ((hac i).ae_eq (slots.represents i))]
    exact lt_of_lt_of_le (by norm_num) (own_value_ge hd hef hac i)
  have hunion : 0 < μ.real ((Icc (slots.left (i, false)) (slots.right (i, false)) ∩ Icc 0 extent) ∪
      (Icc (slots.left (i, true)) (slots.right (i, true)) ∩ Icc 0 extent)) := by
    rw [← union_inter_distrib_right]
    change 0 < (μ (share slots.left slots.right i ∩ Icc 0 extent)).toReal
    rw [measure_inter_conull hconull]
    exact own
  have hsum : 0 < prefixValue profile slots extent (i, false) +
      prefixValue profile slots extent (i, true) := hunion.trans_le (measureReal_union_le _ _)
  by_cases hfalse : 0 < prefixValue profile slots extent (i, false)
  · exact ⟨false, hfalse⟩
  · exact ⟨true, by linarith⟩

/-- Each agent has a positive-value retained slot, and at most one other slot meets the
prefix in positive length. Each agent also has a slot meeting the outside in positive length. -/
theorem OrderedSlots.retention {profile : Profile (Fin 16)} {d : Division 16} {ε extent : ℝ}
    (slots : OrderedSlots d) (ha : Acceptable ε profile d) (hε : ε < 1 / 16)
    (hextent : extent = (1 / 16 - ε) / 2)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ))
    (hprefix : ∀ i, (profile i).measure (Icc 0 extent) = 1) :
    (∀ i, 1 / 16 - ε ≤ shareLength slots.left slots.right i) ∧
    (∀ i, ∃ b : Bool, Meets (slots.left (i, b)) (slots.right (i, b)) extent 1) ∧
    ∃ retained : Fin 16 → Bool, (∀ i, 0 < prefixValue profile slots extent (i, retained i)) ∧
      (prefixExtras slots.left slots.right extent retained).Subsingleton := by
  obtain ⟨hd, htwo, hbal, hef⟩ := ha
  have hlength (i : Fin 16) : 1 / 16 - ε ≤ shareLength slots.left slots.right i := by
    have hreal : volume.real (d i) = shareLength slots.left slots.right i := by
      rw [measureReal_congr (slots.represents i), Measure.real,
        volume_share_eq slots.left slots.right slots.endpoints i (slots.ordered i),
        ENNReal.toReal_ofReal]
      exact add_nonneg (sub_nonneg.mpr (slots.endpoints (i, false)))
        (sub_nonneg.mpr (slots.endpoints (i, true)))
    rw [← hreal]
    exact length_ge hd htwo hbal i
  have hout (i : Fin 16) : ∃ b : Bool,
      Meets (slots.left (i, b)) (slots.right (i, b)) extent 1 :=
    meets_outside_of_length slots.left slots.right (by linarith) i
      slots.left_nonneg slots.right_le_one slots.endpoints (slots.ordered i)
      ((show extent < 1 / 16 - ε by linarith).trans_le (hlength i))
  have houtEnd (i : Fin 16) : ∃ b : Bool, extent < slots.right (i, b) := by
    obtain ⟨b, x, hx, hxo⟩ := hout i
    exact ⟨b, hxo.1.trans hx.2⟩
  refine ⟨hlength, hout, exists_supported_retention slots.left slots.right extent
    (fun s => 0 < prefixValue profile slots extent s) (slots.disjoint hd) houtEnd
    (exists_positive_slot slots hd hef hac hprefix) ?_⟩
  intro s hs
  apply (meets_iff_volume_inter_pos _ _ _ _).2
  by_contra hn
  have hzero : volume (Icc (slots.left s) (slots.right s) ∩ Icc 0 extent) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt hn)
  have hz := hac s.1 hzero
  change 0 < ((profile s.1).measure
    (Icc (slots.left s) (slots.right s) ∩ Icc 0 extent)).toReal at hs
  rw [hz, ENNReal.toReal_zero] at hs
  exact (lt_irrefl _ hs)

/-- The retention bridge starting from the headline's a.e. output contract. -/
theorem exists_retention {profile : Profile (Fin 16)} {d : Division 16} {ε extent : ℝ}
    (ha : Acceptable ε profile d) (hε : ε < 1 / 16)
    (hextent : extent = (1 / 16 - ε) / 2)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ))
    (hprefix : ∀ i, (profile i).measure (Icc 0 extent) = 1) :
    ∃ slots : OrderedSlots d,
      (∀ i, 1 / 16 - ε ≤ shareLength slots.left slots.right i) ∧
      (∀ i, ∃ b : Bool, Meets (slots.left (i, b)) (slots.right (i, b)) extent 1) ∧
      ∃ retained : Fin 16 → Bool, (∀ i, 0 < prefixValue profile slots extent (i, retained i)) ∧
        (prefixExtras slots.left slots.right extent retained).Subsingleton := by
  obtain ⟨slots⟩ := exists_orderedSlots ha.2.1
  exact ⟨slots, slots.retention ha hε hextent hac hprefix⟩


end FairDivision.BF.Addendum.CakeLowerPrefixRetention
