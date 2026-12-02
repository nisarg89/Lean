import BalancedFairDivision.Addendum.CakeLowerPrefixRetention
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Extraction of the positive retained slots of a clean H block, in physical order. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerHClipping

open Set MeasureTheory CakeQueryModel CakeQueryLowerHeadline CakeLowerPrefixRetention
open BalancedFairDivision.Addendum.CakePrefixGeometry

def clipLeft {d : Division 16} (slots : OrderedSlots d) (a : ℝ) (s : Slot) : ℝ :=
  max a (slots.left s)

def clipRight {d : Division 16} (slots : OrderedSlots d) (b : ℝ) (s : Slot) : ℝ :=
  min b (slots.right s)

def Positive {d : Division 16} (slots : OrderedSlots d) (a b : ℝ) (s : Slot) : Prop :=
  clipLeft slots a s < clipRight slots b s

theorem positive_iff_meets {d : Division 16} (slots : OrderedSlots d) (a b : ℝ) (s : Slot) :
    Positive slots a b s ↔ Meets (slots.left s) (slots.right s) a b := by
  rw [Positive, Meets, inter_comm, Ioo_inter_Ioo, nonempty_Ioo]
  rfl

private theorem cover_ae {d : Division 16} (slots : OrderedSlots d) (complete : IsComplete d) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc (0 : ℝ) 1 → ∃ s, x ∈ Icc (slots.left s) (slots.right s) := by
  have reps : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i, x ∈ d i ↔ x ∈ share slots.left slots.right i :=
    ae_all_iff.2 (fun i => (slots.represents i).mono fun _ h => iff_of_eq h)
  filter_upwards [complete.1, reps] with x hx hrep hmem
  have hd : x ∈ ⋃ i, d i := (iff_of_eq hx).2 hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hd
  rcases (hrep i).1 hi with hf | ht
  · exact ⟨(i, false), hf⟩
  · exact ⟨(i, true), ht⟩

/-- Complete a.e. coverage by the real division upgrades to pointwise coverage of a
    positive-length block by the positive clips; discarded degenerate clips do not matter. -/
theorem cover_by_positive_clips {d : Division 16} (slots : OrderedSlots d) (complete : IsComplete d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∀ x ∈ Icc a b, ∃ s, Positive slots a b s ∧ x ∈ Icc (clipLeft slots a s) (clipRight slots b s) := by
  let U : Set ℝ := ⋃ s : {s : Slot // Positive slots a b s},
    Icc (clipLeft slots a s.val) (clipRight slots b s.val)
  have closedU : IsClosed U := isClosed_iUnion_of_finite fun _ => isClosed_Icc
  have deg : ∀ᵐ x ∂(volume : Measure ℝ), ∀ s : Slot,
      x ∈ Icc (clipLeft slots a s) (clipRight slots b s) → Positive slots a b s := by
    apply ae_all_iff.2
    intro s
    by_cases hs : Positive slots a b s
    · exact Filter.Eventually.of_forall fun _ _ => hs
    · have hz : volume (Icc (clipLeft slots a s) (clipRight slots b s)) = 0 := by
        rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
        exact sub_nonpos.mpr (le_of_not_gt hs)
      exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ hx hmem => (hx hmem).elim
  have aeCover : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b → x ∈ U := by
    filter_upwards [cover_ae slots complete, deg] with x hx hdeg hmem
    obtain ⟨s, hs⟩ := hx ⟨ha.trans hmem.1, hmem.2.trans hb⟩
    have hit : x ∈ Icc (clipLeft slots a s) (clipRight slots b s) :=
      ⟨max_le hmem.1 hs.1, le_min hmem.2 hs.2⟩
    exact mem_iUnion.mpr ⟨⟨s, hdeg s hit⟩, hit⟩
  have opensub : Ioo a b ⊆ U := by
    intro x hx
    by_contra hn
    have hnz : 0 < volume (Ioo a b ∩ Uᶜ) :=
      (isOpen_Ioo.inter closedU.isOpen_compl).measure_pos volume ⟨x, hx, hn⟩
    have hz : volume (Ioo a b ∩ Uᶜ) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (aeCover.mono fun _ hy hm => hm.2 (hy (Ioo_subset_Icc_self hm.1)))
    exact hnz.ne' hz
  have sub : Icc a b ⊆ U := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal opensub closedU
  intro x hx
  obtain ⟨s, hs⟩ := mem_iUnion.mp (sub hx)
  exact ⟨s.val, s.property, hs⟩

/-- A positive clip belongs to the retained slot if the block lies in an unaffected copy. -/
theorem positive_clip_is_retained {d : Division 16} (slots : OrderedSlots d)
    (retained : Fin 16 → Bool) {extent a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ extent)
    (clean : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) a b) {s : Slot}
    (hs : Positive slots a b s) : s.2 = retained s.1 := by
  by_contra hn
  obtain ⟨x, hx, hH⟩ := (positive_iff_meets slots a b s).1 hs
  have extra : s ∈ prefixExtras slots.left slots.right extent retained :=
    ⟨hn, x, hx, ha.trans_lt hH.1, hH.2.trans_le hb⟩
  exact clean s extra ⟨x, hx, hH⟩

private theorem clips_disjoint {d : Division 16} (slots : OrderedSlots d) (complete : IsComplete d)
    (a b : ℝ) : Pairwise fun s t => Disjoint
      (Ioo (clipLeft slots a s) (clipRight slots b s))
      (Ioo (clipLeft slots a t) (clipRight slots b t)) := by
  have sub (s : Slot) : Ioo (clipLeft slots a s) (clipRight slots b s) ⊆
      Ioo (slots.left s) (slots.right s) :=
    Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  exact fun s t hst => (slots.disjoint complete hst).mono (sub s) (sub t)

private theorem clip_right_le_left {d : Division 16} (slots : OrderedSlots d) (complete : IsComplete d)
    {a b : ℝ} {s t : Slot} (hst : s ≠ t) (_hs : Positive slots a b s) (ht : Positive slots a b t)
    (hleft : clipLeft slots a s ≤ clipLeft slots a t) :
    clipRight slots b s ≤ clipLeft slots a t := by
  by_contra! hgap
  obtain ⟨x, hx, hright⟩ := exists_between (lt_min hgap ht)
  exact Set.disjoint_left.mp (clips_disjoint slots complete a b hst)
    ⟨hleft.trans_lt hx, hright.trans_le (min_le_left _ _)⟩
    ⟨hx, hright.trans_le (min_le_right _ _)⟩

/-- A physical-order list of exactly the positive clips. In the right copy,
    the H-to-E order is the reverse of this list. -/
structure ClipChain {d : Division 16} (slots : OrderedSlots d) (retained : Fin 16 → Bool)
    (a b : ℝ) (n : ℕ) where
  slot : Fin n ↪ Slot
  positive : ∀ i, Positive slots a b (slot i)
  enumerates : ∀ s, Positive slots a b s → ∃ i, slot i = s
  is_retained : ∀ i, (slot i).2 = retained (slot i).1
  owners : Function.Injective fun i => (slot i).1
  covers : ∀ x ∈ Icc a b, ∃ i, x ∈ Icc (clipLeft slots a (slot i)) (clipRight slots b (slot i))
  order : ∀ i j, i < j → clipRight slots b (slot i) ≤ clipLeft slots a (slot j)
  starts : ∀ i, i.val = 0 → clipLeft slots a (slot i) = a
  ends : ∀ i, i.val + 1 = n → clipRight slots b (slot i) = b
  adjacent : ∀ i j, i.val + 1 = j.val → clipRight slots b (slot i) = clipLeft slots a (slot j)

/-- Extract and sort the positive clipped retained slots of a clean H block. -/
theorem exists_clipChain {d : Division 16} (slots : OrderedSlots d) (complete : IsComplete d)
    (retained : Fin 16 → Bool) {extent a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hprefix : b ≤ extent) (clean : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) a b) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (ClipChain slots retained a b n) := by
  classical
  let S : Finset ℝ := (Finset.univ.filter (Positive slots a b)).image (clipLeft slots a)
  have key_mem (s : Slot) (hs : Positive slots a b s) : clipLeft slots a s ∈ S :=
    Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  have key_inj {s t : Slot} (hs : Positive slots a b s) (ht : Positive slots a b t)
      (he : clipLeft slots a s = clipLeft slots a t) : s = t := by
    by_contra hst
    exact (not_lt_of_ge (clip_right_le_left slots complete hst hs ht he.le)) (he ▸ hs)
  have preimage (u : S) : ∃ s, Positive slots a b s ∧ clipLeft slots a s = u.val := by
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp u.property
    exact ⟨s, (Finset.mem_filter.mp hs).2, he⟩
  let e := S.orderIsoOfFin rfl
  let p (i : Fin S.card) : Slot := Classical.choose (preimage (e i))
  have prop (i : Fin S.card) := Classical.choose_spec (preimage (e i))
  have pkey (i : Fin S.card) : clipLeft slots a (p i) = (e i).val := (prop i).2
  have pos (i : Fin S.card) : Positive slots a b (p i) := (prop i).1
  have pinj : Function.Injective p := by
    intro i j hp
    apply e.injective
    apply Subtype.ext
    rw [← pkey i, ← pkey j, hp]
  have penum (s : Slot) (hs : Positive slots a b s) : ∃ i, p i = s := by
    let u : S := ⟨clipLeft slots a s, key_mem s hs⟩
    refine ⟨e.symm u, key_inj (pos _) hs ?_⟩
    rw [pkey, e.apply_symm_apply]
  have pret (i : Fin S.card) : (p i).2 = retained (p i).1 :=
    positive_clip_is_retained slots retained ha hprefix clean (pos i)
  have pown : Function.Injective fun i => (p i).1 := by
    intro i j h
    exact pinj (Prod.ext h ((pret i).trans ((congrArg retained h).trans (pret j).symm)))
  have pcov (x : ℝ) (hx : x ∈ Icc a b) : ∃ i, x ∈ Icc (clipLeft slots a (p i)) (clipRight slots b (p i)) := by
    obtain ⟨s, hs, hxs⟩ := cover_by_positive_clips slots complete ha hb hab x hx
    obtain ⟨i, hi⟩ := penum s hs
    exact ⟨i, hi ▸ hxs⟩
  have pord (i j : Fin S.card) (hij : i < j) : clipRight slots b (p i) ≤ clipLeft slots a (p j) := by
    apply clip_right_le_left slots complete (fun h => hij.ne (pinj h)) (pos i) (pos j)
    rw [pkey i, pkey j]
    exact (e.monotone hij.le : e i ≤ e j)
  obtain ⟨first, hfirst⟩ := pcov a ⟨le_rfl, hab.le⟩
  obtain ⟨last, hlast⟩ := pcov b ⟨hab.le, le_rfl⟩
  refine ⟨S.card, Nat.zero_lt_of_lt first.isLt,
    ⟨⟨⟨p, pinj⟩, pos, penum, pret, pown, pcov, pord, ?_, ?_, ?_⟩⟩⟩
  · intro i hi
    change clipLeft slots a (p i) = a
    have eq : i = first := by
      by_contra hne
      have hi_lt : i < first := by
        change i.val < first.val
        have hv : i.val ≠ first.val := fun h => hne (Fin.ext h)
        omega
      have hbound := pord i first hi_lt
      exact (not_lt_of_ge (hbound.trans hfirst.1)) ((le_max_left _ _).trans_lt (pos i))
    rw [eq]
    exact le_antisymm hfirst.1 (le_max_left _ _)
  · intro i hi
    change clipRight slots b (p i) = b
    have eq : i = last := by
      by_contra hne
      have hlast_lt : last < i := by
        change last.val < i.val
        have hv : last.val ≠ i.val := fun h => hne (Fin.ext h.symm)
        have hv' := last.isLt
        omega
      have hbound := pord last i hlast_lt
      have hiEnd : clipRight slots b (p i) ≤ b := min_le_left _ _
      exact (not_lt_of_ge hiEnd) ((hlast.2.trans hbound).trans_lt (pos i))
    rw [eq]
    exact le_antisymm (min_le_left _ _) hlast.2
  · intro i j hij
    change clipRight slots b (p i) = clipLeft slots a (p j)
    have hij' : i < j := by change i.val < j.val; omega
    refine le_antisymm (pord i j hij') (le_of_not_gt fun hgap => ?_)
    obtain ⟨x, hix, hxj⟩ := exists_between hgap
    have ax : a ≤ x := (le_max_left _ _).trans ((pos i).le.trans hix.le)
    have xb : x ≤ b := hxj.le.trans ((pos j).le.trans (min_le_left _ _))
    obtain ⟨k, hk⟩ := pcov x ⟨ax, xb⟩
    have cases : k ≤ i ∨ j ≤ k := by
      change k.val ≤ i.val ∨ j.val ≤ k.val
      omega
    rcases cases with hki | hjk
    · rcases hki.lt_or_eq with hlt | rfl
      · exact (not_lt_of_ge (hk.2.trans ((pord k i hlt).trans (pos i).le))) hix
      · exact (not_lt_of_ge hk.2) hix
    · rcases hjk.lt_or_eq with hlt | rfl
      · exact (not_lt_of_ge (((pos j).le.trans (pord j k hlt)).trans hk.1)) hxj
      · exact (not_lt_of_ge hk.1) hxj

/-- A non-retained component contributes no H value to any absolutely continuous valuation. -/
theorem value_inter_eq_retained_clip {profile : Profile (Fin 16)} {d : Division 16}
    (slots : OrderedSlots d) (retained : Fin 16 → Bool) {extent a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ extent)
    (clean : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) a b)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ)) (observer owner : Fin 16) :
    (profile observer).measure.real (d owner ∩ Icc a b) =
      (profile observer).measure.real (Icc (clipLeft slots a (owner, retained owner))
        (clipRight slots b (owner, retained owner))) := by
  let other : Slot := (owner, !(retained owner))
  have hother : ¬ Positive slots a b other := by
    intro hp
    have he := positive_clip_is_retained slots retained ha hb clean hp
    change Bool.not (retained owner) = retained owner at he
    cases h : retained owner <;> simp [h] at he
  have hz : volume (Icc (clipLeft slots a other) (clipRight slots b other)) = 0 := by
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr (le_of_not_gt hother)
  have aeEq : (d owner ∩ Icc a b) =ᵐ[volume]
      Icc (clipLeft slots a (owner, retained owner)) (clipRight slots b (owner, retained owner)) := by
    filter_upwards [slots.represents owner, measure_eq_zero_iff_ae_notMem.mp hz] with x hx ho
    apply propext
    have hclip (c : Bool) : x ∈ Icc (clipLeft slots a (owner, c)) (clipRight slots b (owner, c)) ↔
        x ∈ Icc (slots.left (owner, c)) (slots.right (owner, c)) ∧ x ∈ Icc a b := by
      simp only [clipLeft, clipRight, mem_Icc, max_le_iff, le_min_iff]
      tauto
    change (x ∈ d owner ∧ x ∈ Icc a b) ↔ _
    rw [hx, hclip]
    change ((x ∈ Icc (slots.left (owner, false)) (slots.right (owner, false)) ∨
      x ∈ Icc (slots.left (owner, true)) (slots.right (owner, true))) ∧ x ∈ Icc a b) ↔ _
    cases hr : retained owner
    · have hn := mt (hclip true).2 (by simpa only [other, hr, Bool.not_false] using ho)
      simp only [hr] at *
      tauto
    · have hn := mt (hclip false).2 (by simpa only [other, hr, Bool.not_true] using ho)
      simp only [hr] at *
      tauto
  exact measureReal_congr ((hac observer).ae_eq aeEq)

/-- A positive retained share of a supported absolutely continuous valuation meets its support. -/
theorem meets_of_retained_supported {profile : Profile (Fin 16)} {d : Division 16}
    (slots : OrderedSlots d) (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ))
    {extent a b : ℝ} {i : Fin 16} {s : Bool} (hvalue : 0 < prefixValue profile slots extent (i, s))
    (hsupport : (profile i).measure (Icc a b) = 1) :
    Meets (slots.left (i, s)) (slots.right (i, s)) a b := by
  let μ := (profile i).measure
  let piece := Icc (slots.left (i, s)) (slots.right (i, s))
  have hnull : μ (Icc a b)ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hsupport, measure_univ, tsub_self]
  have hpos : 0 < μ.real ((piece ∩ Icc 0 extent) ∩ Icc a b) := by
    change 0 < (μ ((piece ∩ Icc 0 extent) ∩ Icc a b)).toReal
    rw [measure_inter_conull hnull]
    exact hvalue
  apply (meets_iff_volume_inter_pos _ _ _ _).2
  by_contra hn
  have hz : volume (piece ∩ Icc a b) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
  have hz' : μ ((piece ∩ Icc 0 extent) ∩ Icc a b) = 0 :=
    measure_mono_null (inter_subset_inter_left _ inter_subset_left) (hac i hz)
  change 0 < (μ ((piece ∩ Icc 0 extent) ∩ Icc a b)).toReal at hpos
  rw [hz', ENNReal.toReal_zero] at hpos
  exact (lt_irrefl _ hpos)

/-- Choose a clean copy and obtain its full H chain, starting from the headline's
    a.e. division. The two E agents' supports are supplied by the fixed-copy layout. -/
theorem exists_clean_H_chain {profile : Profile (Fin 16)} {d : Division 16} {ε extent : ℝ}
    (slots : OrderedSlots d) (accepted : Acceptable ε profile d) (hε : ε < 1 / 16)
    (hextent : extent = (1 / 16 - ε) / 2)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ))
    (hprefix : ∀ i, (profile i).measure (Icc 0 extent) = 1)
    (a b : Fin 2 → ℝ) (ha : ∀ c, 0 ≤ a c) (hab : ∀ c, a c < b c)
    (hb : ∀ c, b c ≤ extent) (extent_le : extent ≤ 1)
    {eL₀ eL₁ eR₀ eR₁ : ℝ} (left_of_E : b 0 ≤ eL₀) (right_of_E : eR₁ ≤ a 1)
    (ordered_E : eL₁ ≤ eR₀) {leftE rightE : Fin 16} (distinct_E : leftE ≠ rightE)
    (support_L : (profile leftE).measure (Icc eL₀ eL₁) = 1)
    (support_R : (profile rightE).measure (Icc eR₀ eR₁) = 1) :
    ∃ (retained : Fin 16 → Bool) (copy : Fin 2) (n : ℕ), 0 < n ∧
      (∀ i, 0 < prefixValue profile slots extent (i, retained i)) ∧
      (∀ s ∈ prefixExtras slots.left slots.right extent retained,
        ¬ Meets (slots.left s) (slots.right s) (if copy = 0 then 0 else eR₁)
          (if copy = 0 then eL₀ else extent)) ∧
      (∀ s ∈ prefixExtras slots.left slots.right extent retained,
        ¬ Meets (slots.left s) (slots.right s) (a copy) (b copy)) ∧
      Nonempty (ClipChain slots retained (a copy) (b copy) n) := by
  obtain ⟨_, _, retained, hret, hextra⟩ := slots.retention accepted hε hextent hac hprefix
  have hL := meets_of_retained_supported slots hac (hret leftE) support_L
  have hR := meets_of_retained_supported slots hac (hret rightE) support_R
  have chosen := exists_copy_without_extra slots.left slots.right (slots.disjoint accepted.1)
    (cut := extent)
    (prefixExtras slots.left slots.right extent retained) hextra
    (fun h => distinct_E (congrArg Prod.fst h)) ordered_E hL hR
  have hchoice : ∃ c : Fin 2, (∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) (if c = 0 then 0 else eR₁)
        (if c = 0 then eL₀ else extent)) ∧
      (∀ s ∈ prefixExtras slots.left slots.right extent retained,
        ¬ Meets (slots.left s) (slots.right s) (a c) (b c)) := by
    rcases chosen with hleft | hright
    · refine ⟨0, by simpa using hleft, ?_⟩
      rintro s hs ⟨x, hx, hregion⟩
      exact hleft s hs ⟨x, hx, (ha 0).trans_lt hregion.1, hregion.2.trans_le left_of_E⟩
    · refine ⟨1, by simpa using hright, ?_⟩
      rintro s hs ⟨x, hx, hregion⟩
      exact hright s hs ⟨x, hx, right_of_E.trans_lt hregion.1, hregion.2.trans_le (hb 1)⟩
  obtain ⟨c, cleanSide, clean⟩ := hchoice
  obtain ⟨n, hn, chain⟩ := exists_clipChain slots accepted.1 retained (ha c)
    ((hb c).trans extent_le) (hab c) (hb c) clean
  exact ⟨retained, c, n, hn, hret, cleanSide, clean, chain⟩

/-- Every interior chain boundary is a true physical endpoint of both touching slots. -/
theorem ClipChain.adjacent_endpoints {d : Division 16} {slots : OrderedSlots d}
    {retained : Fin 16 → Bool} {a b : ℝ} {n : ℕ} (chain : ClipChain slots retained a b n)
    {i j : Fin n} (hij : i.val + 1 = j.val) :
    clipRight slots b (chain.slot i) = slots.right (chain.slot i) ∧
    clipRight slots b (chain.slot i) = slots.left (chain.slot j) := by
  have hadj := chain.adjacent i j hij
  have ha : a < clipLeft slots a (chain.slot j) := by
    rw [← hadj]
    exact (le_max_left _ _).trans_lt (chain.positive i)
  have hb : clipRight slots b (chain.slot i) < b := by
    rw [hadj]
    exact (chain.positive j).trans_le (min_le_left _ _)
  constructor
  · exact min_eq_right (le_of_not_gt fun h => hb.ne (min_eq_left h.le))
  · rw [hadj]
    exact max_eq_right (le_of_not_gt fun h => ha.ne' (max_eq_left h.le))

/-- A retained holder entering H from a support beyond a protected block is that
    block's holder. This covers both physical orientations. -/
theorem ClipChain.owner_eq_guard_of_support_across {d : Division 16} {profile : Profile (Fin 16)}
    {slots : OrderedSlots d} {retained : Fin 16 → Bool} {a b extent : ℝ} {n : ℕ}
    (chain : ClipChain slots retained a b n) (complete : IsComplete d)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ))
    (hret : ∀ i, 0 < prefixValue profile slots extent (i, retained i))
    (i : Fin n) (guard : Fin 16) {g₀ g₁ s₀ s₁ : ℝ}
    (hg : (profile guard).measure (Icc g₀ g₁) = 1)
    (hs : (profile (chain.slot i).1).measure (Icc s₀ s₁) = 1)
    (hsep : (b ≤ g₀ ∧ g₁ ≤ s₀) ∨ (s₁ ≤ g₀ ∧ g₁ ≤ a)) : (chain.slot i).1 = guard := by
  have guardMeets := meets_of_retained_supported slots hac (hret guard) hg
  have supportMeets := meets_of_retained_supported slots hac (hret (chain.slot i).1) hs
  have hslot : ((chain.slot i).1, retained (chain.slot i).1) = chain.slot i := by
    exact Prod.ext rfl (chain.is_retained i).symm
  rw [hslot] at supportMeets
  have hH := (positive_iff_meets slots a b (chain.slot i)).1 (chain.positive i)
  apply congrArg Prod.fst (show chain.slot i = (guard, retained guard) from ?_)
  rcases hsep with ⟨hbefore, hafter⟩ | ⟨hbefore, hafter⟩
  · exact eq_protected_slot_of_meets_on_both_sides slots.left slots.right (slots.disjoint complete)
      hbefore hafter guardMeets hH supportMeets
  · exact eq_protected_slot_of_meets_on_both_sides slots.left slots.right (slots.disjoint complete)
      hbefore hafter guardMeets supportMeets hH

/-- A positive retained clip from disjoint support to the right or left touches
    the corresponding end of H. In the copy orientation, this makes F a suffix. -/
theorem ClipChain.support_outside_is_terminal {d : Division 16} {profile : Profile (Fin 16)}
    {slots : OrderedSlots d} {retained : Fin 16 → Bool} {a b extent : ℝ} {n : ℕ}
    (chain : ClipChain slots retained a b n)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ))
    (hret : ∀ i, 0 < prefixValue profile slots extent (i, retained i))
    (i : Fin n) {s₀ s₁ : ℝ} (hs : (profile (chain.slot i).1).measure (Icc s₀ s₁) = 1) :
    (b ≤ s₀ → i.val + 1 = n) ∧ (s₁ ≤ a → i.val = 0) := by
  have hm := meets_of_retained_supported slots hac (hret (chain.slot i).1) hs
  rw [show ((chain.slot i).1, retained (chain.slot i).1) = chain.slot i from
    Prod.ext rfl (chain.is_retained i).symm] at hm
  obtain ⟨x, hx, hsupport⟩ := hm
  constructor
  · intro hright
    have hbound : clipRight slots b (chain.slot i) = b :=
      min_eq_left (hright.trans (hsupport.1.trans hx.2).le)
    by_contra hlast
    have hnext : i.val + 1 < n := by have hi := i.isLt; omega
    let j : Fin n := ⟨i.val + 1, hnext⟩
    have hij : i < j := Nat.lt_succ_self _
    have hr := chain.order i j hij
    rw [hbound] at hr
    exact (not_lt_of_ge (min_le_left b (slots.right (chain.slot j))))
      (hr.trans_lt (chain.positive j))
  · intro hleft
    have hbound : clipLeft slots a (chain.slot i) = a :=
      max_eq_left ((hx.1.trans hsupport.2).le.trans hleft)
    by_contra hfirst
    let j : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hji : j < i := Nat.pos_of_ne_zero hfirst
    have hl := chain.order j i hji
    rw [hbound] at hl
    exact (not_lt_of_ge hl) ((le_max_left _ _).trans_lt (chain.positive j))

/-- The support table interface for excluding one non-H agent via a protected block. -/
structure Blocked {profile : Profile (Fin 16)} (owner : Fin 16) (a b : ℝ) where
  guard : Fin 16
  different : owner ≠ guard
  g₀ : ℝ
  g₁ : ℝ
  s₀ : ℝ
  s₁ : ℝ
  guard_support : (profile guard).measure (Icc g₀ g₁) = 1
  own_support : (profile owner).measure (Icc s₀ s₁) = 1
  separated : (b ≤ g₀ ∧ g₁ ≤ s₀) ∨ (s₁ ≤ g₀ ∧ g₁ ≤ a)

/-- The three H-only rows occur, and all H clips belong to a row or to F. The
    concrete support table uses F to block local B/E agents and E to block the other copy. -/
theorem ClipChain.roles {d : Division 16} {profile : Profile (Fin 16)}
    {slots : OrderedSlots d} {retained : Fin 16 → Bool} {a b extent : ℝ} {n : ℕ}
    (chain : ClipChain slots retained a b n) (complete : IsComplete d)
    (hac : ∀ i, (profile i).measure ≪ (volume : Measure ℝ))
    (hret : ∀ i, 0 < prefixValue profile slots extent (i, retained i))
    (row : Fin 4 ↪ Fin 16) (fAgent : Fin 16)
    (honly : ∀ r, r ≠ 1 → (profile (row r)).measure (Icc a b) = 1)
    (hblocked : ∀ owner, owner ∉ Set.range row → owner ≠ fAgent →
      Nonempty (Blocked (profile := profile) owner a b)) :
    (∀ r, r ≠ 1 → ∃ i, (chain.slot i).1 = row r) ∧
    (∀ i, (chain.slot i).1 ∈ Set.range row ∨ (chain.slot i).1 = fAgent) := by
  constructor
  · intro r hr
    have hm := meets_of_retained_supported slots hac (hret (row r)) (honly r hr)
    obtain ⟨i, hi⟩ := chain.enumerates _ ((positive_iff_meets slots a b _).2 hm)
    exact ⟨i, congrArg Prod.fst hi⟩
  · intro i
    by_contra! h
    obtain ⟨blocked⟩ := hblocked (chain.slot i).1 h.1 h.2
    exact blocked.different (chain.owner_eq_guard_of_support_across complete hac hret i
      blocked.guard blocked.guard_support blocked.own_support blocked.separated)


end FairDivision.BF.Addendum.CakeLowerHClipping
