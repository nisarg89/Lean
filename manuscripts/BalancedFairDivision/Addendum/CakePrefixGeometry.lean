import BalancedFairDivision.Addendum.CakeGeometry

/-! Geometry for selecting an unaffected copy in the cake query lower bound. -/

open Set MeasureTheory
open scoped BigOperators

namespace BalancedFairDivision.Addendum.CakePrefixGeometry

def share {Agent : Type*} (left right : Agent × Bool → ℝ) (agent : Agent) : Set ℝ :=
  Icc (left (agent, false)) (right (agent, false)) ∪
    Icc (left (agent, true)) (right (agent, true))

def shareLength {Agent : Type*} (left right : Agent × Bool → ℝ) (agent : Agent) : ℝ :=
  (right (agent, false) - left (agent, false)) + (right (agent, true) - left (agent, true))

theorem volume_share_eq {Agent : Type*} (left right : Agent × Bool → ℝ)
    (hendpoints : ∀ slot, left slot ≤ right slot) (agent : Agent)
    (horder : right (agent, false) ≤ left (agent, true)) :
    volume (share left right agent) = ENNReal.ofReal (shareLength left right agent) := by
  have hlength := ENNReal.ofReal_add (sub_nonneg.mpr (hendpoints (agent, false)))
    (sub_nonneg.mpr (hendpoints (agent, true)))
  have hdisjoint : Disjoint (Ioc (left (agent, false)) (right (agent, false)))
      (Ioc (left (agent, true)) (right (agent, true))) :=
    Set.disjoint_left.mpr fun _ hfirst hsecond => not_lt_of_ge (hfirst.2.trans horder) hsecond.1
  unfold share shareLength
  apply le_antisymm
  · rw [hlength]
    simpa only [Real.volume_Icc] using measure_union_le
      (μ := (volume : Measure ℝ)) (Icc (left (agent, false)) (right (agent, false)))
      (Icc (left (agent, true)) (right (agent, true)))
  · calc
      _ = volume (Ioc (left (agent, false)) (right (agent, false)) ∪
          Ioc (left (agent, true)) (right (agent, true))) := by
        rw [measure_union hdisjoint measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc, hlength]
      _ ≤ _ := measure_mono (union_subset_union Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem share_length_lower_bound (length : Fin 16 → ℝ) (ε : ℝ)
    (hcover : 1 ≤ ∑ agent, length agent)
    (hbalance : ∀ agent other, length other ≤ length agent + ε)
    (agent : Fin 16) : 1 / 16 - ε ≤ length agent := by
  have hsum : (∑ other, length other) ≤ ∑ _other : Fin 16, (length agent + ε) :=
    Finset.sum_le_sum fun other _ => hbalance agent other
  simp at hsum
  linarith

theorem share_length_lower_bound_of_cover (left right : Fin 16 × Bool → ℝ) (ε : ℝ)
    (hendpoints : ∀ slot, left slot ≤ right slot)
    (horder : ∀ agent, right (agent, false) ≤ left (agent, true))
    (hcover : Icc (0 : ℝ) 1 ⊆ ⋃ agent, share left right agent)
    (hbalance : ∀ agent other, shareLength left right other ≤ shareLength left right agent + ε)
    (agent : Fin 16) : 1 / 16 - ε ≤ shareLength left right agent := by
  have hnonneg (other : Fin 16) : 0 ≤ shareLength left right other :=
    add_nonneg (sub_nonneg.mpr (hendpoints (other, false)))
      (sub_nonneg.mpr (hendpoints (other, true)))
  have hvolume : volume (Icc (0 : ℝ) 1) ≤ ∑ other, ENNReal.ofReal (shareLength left right other) :=
    calc
      _ ≤ volume (⋃ other, share left right other) := measure_mono hcover
      _ ≤ ∑ other, volume (share left right other) := measure_iUnion_fintype_le volume _
      _ = _ := Finset.sum_congr rfl fun other _ =>
        volume_share_eq left right hendpoints other (horder other)
  rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_sum_of_nonneg (fun other _ => hnonneg other)]
    at hvolume
  exact share_length_lower_bound (shareLength left right) ε
    ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun other _ => hnonneg other)).mp hvolume)
    hbalance agent

/-- The interiors are used so that neighboring pieces may share endpoints. -/
def Meets (left right lower upper : ℝ) : Prop :=
  (Ioo left right ∩ Ioo lower upper).Nonempty

theorem meets_iff_volume_inter_pos (left right lower upper : ℝ) :
    Meets left right lower upper ↔ 0 < volume (Icc left right ∩ Icc lower upper) := by
  simp only [Meets, Ioo_inter_Ioo, nonempty_Ioo, Icc_inter_Icc, Real.volume_Icc,
    ENNReal.ofReal_pos, sub_pos]

theorem meets_outside_of_length {Agent : Type*} (left right : Agent × Bool → ℝ)
    {cut : ℝ} (hcut : 0 ≤ cut) (agent : Agent)
    (hleft : ∀ slot, 0 ≤ left slot) (hright : ∀ slot, right slot ≤ 1)
    (hendpoints : ∀ slot, left slot ≤ right slot)
    (horder : right (agent, false) ≤ left (agent, true))
    (hlength : cut < shareLength left right agent) :
    ∃ slot : Bool, Meets (left (agent, slot)) (right (agent, slot)) cut 1 := by
  by_contra hnone
  have hmiss (slot : Bool) : left (agent, slot) = right (agent, slot) ∨ right (agent, slot) ≤ cut := by
    by_cases hproper : left (agent, slot) < right (agent, slot)
    · by_cases hcutRight : cut < right (agent, slot)
      · obtain ⟨point, habove, hbelow⟩ := exists_between (max_lt_iff.mpr ⟨hproper, hcutRight⟩)
        exact False.elim (hnone ⟨slot, point,
          ⟨(le_max_left _ _).trans_lt habove, hbelow⟩,
          ⟨(le_max_right _ _).trans_lt habove, hbelow.trans_le (hright _)⟩⟩)
      · exact Or.inr (le_of_not_gt hcutRight)
    · exact Or.inl (le_antisymm (hendpoints _) (le_of_not_gt hproper))
  have hfirstLeft := hleft (agent, false)
  have hsecondLeft := hleft (agent, true)
  unfold shareLength at hlength
  rcases hmiss false with hfirst | hfirst <;> rcases hmiss true with hsecond | hsecond <;> linarith

theorem meets_outside_of_balanced_cover (left right : Fin 16 × Bool → ℝ) (ε cut : ℝ)
    (hcut : 0 ≤ cut) (hshort : cut < 1 / 16 - ε)
    (hleft : ∀ slot, 0 ≤ left slot) (hright : ∀ slot, right slot ≤ 1)
    (hendpoints : ∀ slot, left slot ≤ right slot)
    (horder : ∀ agent, right (agent, false) ≤ left (agent, true))
    (hcover : Icc (0 : ℝ) 1 ⊆ ⋃ agent, share left right agent)
    (hbalance : ∀ agent other, shareLength left right other ≤ shareLength left right agent + ε)
    (agent : Fin 16) : ∃ slot : Bool, Meets (left (agent, slot)) (right (agent, slot)) cut 1 :=
  meets_outside_of_length left right hcut agent hleft hright hendpoints (horder agent)
    (hshort.trans_le (share_length_lower_bound_of_cover left right ε hendpoints horder hcover
      hbalance agent))

theorem unique_two_positive_prefixes {Agent : Type*}
    (left right : Agent × Bool → ℝ) (cut : ℝ)
    (hdisjoint : Pairwise fun slot other =>
      Disjoint (Ioo (left slot) (right slot)) (Ioo (left other) (right other)))
    (hout : ∀ agent, ∃ slot : Bool, cut < right (agent, slot))
    {agent other : Agent}
    (hagent : ∀ slot : Bool, Meets (left (agent, slot)) (right (agent, slot)) 0 cut)
    (hother : ∀ slot : Bool, Meets (left (other, slot)) (right (other, slot)) 0 cut) :
    agent = other := by
  by_contra hne
  obtain ⟨first, hfirst⟩ := hout agent
  obtain ⟨second, hsecond⟩ := hout other
  obtain ⟨point, hpoint, hprefix⟩ := hagent first
  obtain ⟨point', hpoint', hprefix'⟩ := hother second
  have hslots : (agent, first) ≠ (other, second) := fun heq => hne (congrArg Prod.fst heq)
  exact Set.disjoint_left.mp (hdisjoint hslots)
    ⟨hpoint.1.trans hprefix.2, hfirst⟩ ⟨hpoint'.1.trans hprefix'.2, hsecond⟩

def prefixExtras {Agent : Type*} (left right : Agent × Bool → ℝ) (cut : ℝ)
    (retained : Agent → Bool) : Set (Agent × Bool) :=
  {slot | slot.2 ≠ retained slot.1 ∧ Meets (left slot) (right slot) 0 cut}

private theorem bool_eq_either (slot first second : Bool) (hne : first ≠ second) :
    slot = first ∨ slot = second := by
  cases slot <;> cases first <;> cases second <;> simp_all

theorem prefixExtras_subsingleton {Agent : Type*}
    (left right : Agent × Bool → ℝ) (cut : ℝ) (retained : Agent → Bool)
    (hdisjoint : Pairwise fun slot other =>
      Disjoint (Ioo (left slot) (right slot)) (Ioo (left other) (right other)))
    (hout : ∀ agent, ∃ slot : Bool, cut < right (agent, slot))
    (hretained : ∀ agent, Meets (left (agent, retained agent)) (right (agent, retained agent))
      0 cut) : (prefixExtras left right cut retained).Subsingleton := by
  have hboth {agent : Agent} {slot : Bool} (hextra : (agent, slot) ∈
      prefixExtras left right cut retained) (choice : Bool) :
      Meets (left (agent, choice)) (right (agent, choice)) 0 cut := by
    rcases bool_eq_either choice slot (retained agent) hextra.1 with heq | heq
    · simpa only [heq] using hextra.2
    · simpa only [heq] using hretained agent
  rintro ⟨agent, slot⟩ hslot ⟨other, choice⟩ hchoice
  have heq := unique_two_positive_prefixes left right cut hdisjoint hout
    (hboth hslot) (hboth hchoice)
  subst other
  rcases bool_eq_either choice slot (retained agent) hslot.1 with heq | heq
  · rw [heq]
  · exact (hchoice.1 heq).elim

theorem exists_supported_retention {Agent : Type*}
    (left right : Agent × Bool → ℝ) (cut : ℝ) (supported : Agent × Bool → Prop)
    (hdisjoint : Pairwise fun slot other =>
      Disjoint (Ioo (left slot) (right slot)) (Ioo (left other) (right other)))
    (hout : ∀ agent, ∃ slot : Bool, cut < right (agent, slot))
    (hsupport : ∀ agent, ∃ slot : Bool, supported (agent, slot))
    (hpositive : ∀ slot, supported slot → Meets (left slot) (right slot) 0 cut) :
    ∃ retained : Agent → Bool, (∀ agent, supported (agent, retained agent)) ∧
      (prefixExtras left right cut retained).Subsingleton := by
  choose retained hretained using hsupport
  exact ⟨retained, hretained, prefixExtras_subsingleton left right cut retained hdisjoint hout
    fun agent => hpositive _ (hretained agent)⟩

theorem eq_protected_slot_of_meets_on_both_sides {Slot : Type*}
    (left right : Slot → ℝ)
    (hdisjoint : Pairwise fun slot other =>
      Disjoint (Ioo (left slot) (right slot)) (Ioo (left other) (right other)))
    {slot owner : Slot} {beforeLower beforeUpper blockLower blockUpper afterLower afterUpper : ℝ}
    (hbefore : beforeUpper ≤ blockLower) (hafter : blockUpper ≤ afterLower)
    (howner : Meets (left owner) (right owner) blockLower blockUpper)
    (hleft : Meets (left slot) (right slot) beforeLower beforeUpper)
    (hright : Meets (left slot) (right slot) afterLower afterUpper) : slot = owner := by
  by_contra hne
  obtain ⟨point, hpoint, hblock⟩ := howner
  obtain ⟨before, hbeforeSlot, hbeforeRegion⟩ := hleft
  obtain ⟨after, hafterSlot, hafterRegion⟩ := hright
  exact Set.disjoint_left.mp (hdisjoint hne)
    ⟨by linarith [hbeforeSlot.1, hbeforeRegion.2, hblock.1],
      by linarith [hafterSlot.2, hafterRegion.1, hblock.2]⟩ hpoint

/-- The two exterior regions contain the respective copies' significant blocks. -/
theorem exists_copy_without_extra {Slot : Type*} (left right : Slot → ℝ)
    (hdisjoint : Pairwise fun slot other =>
      Disjoint (Ioo (left slot) (right slot)) (Ioo (left other) (right other)))
    (extras : Set Slot) (hextras : extras.Subsingleton)
    {ownerLeft ownerRight : Slot} (howners : ownerLeft ≠ ownerRight)
    {leftELower leftEUpper rightELower rightEUpper cut : ℝ}
    (horder : leftEUpper ≤ rightELower)
    (hleftE : Meets (left ownerLeft) (right ownerLeft) leftELower leftEUpper)
    (hrightE : Meets (left ownerRight) (right ownerRight) rightELower rightEUpper) :
    (∀ slot ∈ extras, ¬ Meets (left slot) (right slot) 0 leftELower) ∨
    (∀ slot ∈ extras, ¬ Meets (left slot) (right slot) rightEUpper cut) := by
  by_cases hextra : ∃ slot ∈ extras, Meets (left slot) (right slot) 0 leftELower
  · obtain ⟨extra, hextra, hleft⟩ := hextra
    right
    intro slot hslot hright
    have heq := hextras hslot hextra
    subst slot
    have hleftWidth : leftELower ≤ leftEUpper := by
      obtain ⟨_, _, hblock⟩ := hleftE
      exact (hblock.1.trans hblock.2).le
    have hrightWidth : rightELower ≤ rightEUpper := by
      obtain ⟨_, _, hblock⟩ := hrightE
      exact (hblock.1.trans hblock.2).le
    have hfirst := eq_protected_slot_of_meets_on_both_sides left right hdisjoint
      le_rfl (horder.trans hrightWidth) hleftE hleft hright
    have hsecond := eq_protected_slot_of_meets_on_both_sides left right hdisjoint
      (hleftWidth.trans horder) le_rfl hrightE hleft hright
    exact howners (hfirst.symm.trans hsecond)
  · exact Or.inl fun slot hslot hleft => hextra ⟨slot, hslot, hleft⟩

end BalancedFairDivision.Addendum.CakePrefixGeometry
