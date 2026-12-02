import BalancedFairDivision.Addendum.CakeLowerPrefixSupport
import BalancedFairDivision.Addendum.CakeLowerHNormalize
import Batteries.Tactic.OpenPrivate

/-! The B subdivision in the clean copy when the mixed row takes H. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerHBranchComparisons

open Set MeasureTheory CakeQueryModel CakeQueryLowerHeadline CakeLowerHClipping CakeLowerHNormalize
open CakeLowerPrefixSupport CakeLowerReplyBridge CakeRigidMeasureLedger CakeRigidBlocks
open FairDivision.Cake.CumulativeLimits (Normalized)
open CakeLowerPrefixRetention (OrderedSlots prefixValue)
open BalancedFairDivision.Addendum.CakePrefixGeometry (Meets prefixExtras eq_protected_slot_of_meets_on_both_sides)

open private HBlock.orientedSlice HBlock.slice from BalancedFairDivision.Addendum.CakeRigidMeasureLedger

/-- The fixed E holder and the two fixed B holders in the selected copy. -/
def eAgent (copy : Fin 2) : Fin 16 := agentEquiv (copy, .inr 1)
def uniformAgent (copy : Fin 2) (i : Fin 2) : Fin 16 :=
  agentEquiv (copy, .inr ⟨i.val + 2, by omega⟩)

private theorem uniform_inj (copy : Fin 2) : Function.Injective (uniformAgent copy) := by
  intro i j h
  have h' := Sum.inr.inj (congrArg Prod.snd (agentEquiv.injective h))
  exact Fin.ext (by have := congrArg Fin.val h'; simp only at this; omega)

section Prefix

variable {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1)
variable (f : LocalCdfs) (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
variable (fn : ∀ row, Normalized (f row))

set_option quotPrecheck false in
local notation "P" => profile16 (FixedCopies.profile (FixedCopies.prefix positive full) f fc fm fn)

local notation "H" c => blockAt positive full c 0
local notation "F" c => blockAt positive full c 1
local notation "B" c => blockAt positive full c 2
local notation "E" c => blockAt positive full c 3

private theorem auxB_full (copy : Fin 2) (u : Fin 2) :
    (P (uniformAgent copy u)).measure (Icc (B copy).left (B copy).right) = 1 := by
  fin_cases u <;> exact profile16_auxiliary_full positive full f fc fm fn copy _

/-- In a clean B chain, only the local F, E, and uniform B holders can occur,
    with the mixed row allowed only if it has no positive retained H clip. -/
theorem b_clip_roles {d : Division 16} {slots : OrderedSlots d} {retained : Fin 16 → Bool}
    {n : ℕ} (copy : Fin 2) (chain : ClipChain slots retained (B copy).left (B copy).right n)
    (complete : IsComplete d) (hac : ∀ i, (P i).measure ≪ (volume : Measure ℝ))
    (hret : ∀ i, 0 < prefixValue P slots extent (i, retained i)) (i : Fin n) :
    (∃ u, (chain.slot i).1 = uniformAgent copy u) ∨
      (chain.slot i).1 = fAgent copy ∨ (chain.slot i).1 = eAgent copy ∨
      ((chain.slot i).1 = rowEmbedding copy 1 ∧
        ¬ Positive slots (H copy).left (H copy).right (rowEmbedding copy 1, retained (rowEmbedding copy 1))) := by
  let a := (chain.slot i).1
  generalize hlabel : agentEquiv.symm a = pair
  obtain ⟨other, label⟩ := pair
  have ha : a = agentEquiv (other, label) := by
    rw [← hlabel]
    simp
  by_cases hc : other = copy
  · subst other
    cases label with
    | inr aux =>
      fin_cases aux
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inl ⟨0, ha⟩
      · exact Or.inl ⟨1, ha⟩
    | inl r =>
      have hf : (P (fAgent copy)).measure (Icc (F copy).left (F copy).right) = 1 :=
        profile16_auxiliary_full positive full f fc fm fn copy 0
      have hsep : ((B copy).right ≤ (F copy).left ∧ (F copy).right ≤ (H copy).left) ∨
          ((H copy).right ≤ (F copy).left ∧ (F copy).right ≤ (B copy).left) := by
        fin_cases copy
        · right; constructor <;> norm_num [blockAt_left, blockAt_right]
        · left; constructor <;> norm_num [blockAt_left, blockAt_right]
      have haF : a ≠ fAgent copy := by
        rw [ha]
        intro h
        have hlabel : (Sum.inl r : Fin 4 ⊕ Fin 4) = Sum.inr 0 :=
          congrArg Prod.snd (agentEquiv.injective h)
        simp at hlabel
      by_cases hr : r = 1
      · subst r
        refine Or.inr (Or.inr (Or.inr ⟨ha, ?_⟩))
        intro ph
        have hkey : (rowEmbedding copy 1, retained (rowEmbedding copy 1)) = chain.slot i :=
          Prod.ext ha.symm ((congrArg retained ha.symm).trans (chain.is_retained i).symm)
        rw [hkey] at ph
        have hH := (positive_iff_meets slots (H copy).left (H copy).right _).1 ph
        have hB := (positive_iff_meets slots (B copy).left (B copy).right _).1 (chain.positive i)
        have hF := meets_of_retained_supported slots hac (hret _) hf
        apply haF
        apply congrArg Prod.fst (show chain.slot i = (fAgent copy, retained (fAgent copy)) from ?_)
        rcases hsep with h | h
        · exact eq_protected_slot_of_meets_on_both_sides slots.left slots.right (slots.disjoint complete)
            h.1 h.2 hF hB hH
        · exact eq_protected_slot_of_meets_on_both_sides slots.left slots.right (slots.disjoint complete)
            h.1 h.2 hF hH hB
      · exfalso
        have hown : (P a).measure (Icc (H copy).left (H copy).right) = 1 := by
          rw [ha]
          exact profile16_h_only_full positive full f fc fm fn copy r hr
        exact haF (chain.owner_eq_guard_of_support_across complete hac hret i _ hf hown hsep)
  · exfalso
    have he : (P (eAgent copy)).measure (Icc (E copy).left (E copy).right) = 1 :=
      profile16_auxiliary_full positive full f fc fm fn copy 1
    have haE : a ≠ eAgent copy := by
      rw [ha]
      exact fun h => hc (congrArg Prod.fst (agentEquiv.injective h))
    have hother : (P a).measure (copySupport extent other) = 1 := by
      rw [ha, profile16_at]
      exact profile_copy_full positive full f fc fm fn (other, label)
    fin_cases copy <;> fin_cases other <;> try contradiction
    · exact haE (chain.owner_eq_guard_of_support_across complete hac hret i _ he
        (by simpa [copySupport] using hother) (Or.inl ⟨by norm_num [blockAt_left, blockAt_right],
          by norm_num [blockAt_right]; linarith⟩))
    · exact haE (chain.owner_eq_guard_of_support_across complete hac hret i _ he
        (by simpa [copySupport] using hother) (Or.inr ⟨by norm_num [blockAt_left]; linarith,
          by norm_num [blockAt_left, blockAt_right]⟩))

/-- The exact physical clip of the named owner, in normalized B coordinates. -/
def ClipImage {d : Division 16} (slots : OrderedSlots d) (retained : Fin 16 → Bool)
    (copy : Fin 2) (block : HBlock) (owner : Fin 16) (l r : ℝ) : Prop :=
  physical copy block.left block.right '' Icc l r =
    Icc (clipLeft slots block.left (owner, retained owner))
      (clipRight slots block.right (owner, retained owner))

/-- The two uniform holders are consecutive and have equal length; the F and E
    intervals may be padded by degenerate pieces when the corresponding clips are absent. -/
structure Subdivision {d : Division 16} (slots : OrderedSlots d) (retained : Fin 16 → Bool)
    (copy : Fin 2) (block : HBlock) where
  first : Fin 2
  start : ℝ
  step : ℝ
  start_nonneg : 0 ≤ start
  step_pos : 0 < step
  end_le : start + 2 * step ≤ 1
  prefix_piece : start = 0 ∨ ClipImage slots retained copy block (fAgent copy) 0 start
  first_uniform : ClipImage slots retained copy block (uniformAgent copy first) start (start + step)
  second_uniform : ClipImage slots retained copy block (uniformAgent copy first.rev)
    (start + step) (start + 2 * step)
  suffix_piece : start + 2 * step = 1 ∨
    ClipImage slots retained copy block (eAgent copy) (start + 2 * step) 1

/-- A B-clean copy has no positive extra B clip, even though its E block need not be clean. -/
theorem clean_B_of_clean_side {d : Division 16} (slots : OrderedSlots d)
    (retained : Fin 16 → Bool) (copy : Fin 2)
    (cleanSide : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s)
        (if copy = 0 then 0 else (E 1).right)
        (if copy = 0 then (E 0).left else extent)) :
    ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) (B copy).left (B copy).right := by
  rintro s hs ⟨x, hx, hb⟩
  apply cleanSide s hs
  refine ⟨x, hx, ?_⟩
  fin_cases copy
  · exact ⟨(B 0).inside_left.trans_lt hb.1,
      hb.2.trans_le (by norm_num [blockAt_right, blockAt_left])⟩
  · refine ⟨?_, hb.2.trans_le ?_⟩
    · exact (show (E 1).right ≤ (B 1).left by norm_num [blockAt_right, blockAt_left]).trans_lt hb.1
    · norm_num [blockAt_right]; linarith

private theorem uniform_share {d : Division 16} {slots : OrderedSlots d}
    {retained : Fin 16 → Bool} (copy : Fin 2)
    (hac : ∀ i, (P i).measure ≪ (volume : Measure ℝ))
    (clean : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) (B copy).left (B copy).right)
    (hB : (B copy).right ≤ extent)
    (uniform : ∀ (u : Fin 2) (l r : ℝ), 0 ≤ l → l ≤ r → r ≤ 1 →
      (P (uniformAgent copy u)).measure.real (physical copy (B copy).left (B copy).right '' Icc l r) = r - l)
    (u : Fin 2) (a : Fin 16) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (image : ClipImage slots retained copy (B copy) a l r) :
    (P (uniformAgent copy u)).measure.real (d a) = r - l := by
  let μ := (P (uniformAgent copy u)).measure
  have hn : μ (Icc (B copy).left (B copy).right)ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), auxB_full positive full f fc fm fn,
      measure_univ, tsub_self]
  calc
    μ.real (d a) = μ.real (d a ∩ Icc (B copy).left (B copy).right) := by
      simp only [measureReal_def, measure_inter_conull hn]
    _ = _ := by
      rw [value_inter_eq_retained_clip slots retained (B copy).inside_left hB clean hac,
        ← image]
      exact uniform u l r hl hlr hr

/-- Actual clean B geometry yields the four `blockPieces` intervals. The only
    value input here is the exact uniform-B normalized interval formula. -/
private theorem exists_b_subdivision_of_uniform {d : Division 16} (slots : OrderedSlots d)
    (retained : Fin 16 → Bool) (copy : Fin 2) (complete : IsComplete d) (envy : IsEnvyFree P d)
    (hac : ∀ i, (P i).measure ≪ (volume : Measure ℝ))
    (hret : ∀ i, 0 < prefixValue P slots extent (i, retained i))
    (clean : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) (B copy).left (B copy).right)
    (mixedH : Positive slots (H copy).left (H copy).right
      (rowEmbedding copy 1, retained (rowEmbedding copy 1)))
    (uniform : ∀ (u : Fin 2) (l r : ℝ), 0 ≤ l → l ≤ r → r ≤ 1 →
      (P (uniformAgent copy u)).measure.real (physical copy (B copy).left (B copy).right '' Icc l r) = r - l) :
    Nonempty (Subdivision slots retained copy (B copy)) := by
  let b := B copy
  let phys := physical copy b.left b.right
  have hB : b.right ≤ extent := by
    exact (copySupport_subset_prefix positive copy
      (blockAt_subset_copy positive full copy 2
      (show b.right ∈ Icc b.left b.right from ⟨b.ordered.le, le_rfl⟩))).2
  obtain ⟨n, _, ⟨chain⟩⟩ := exists_clipChain slots complete retained b.inside_left
    (hB.trans full) b.ordered hB clean
  obtain ⟨data, hd⟩ := orient copy b chain
  have all (i : Fin n) : (∃ u, data.owner i = uniformAgent copy u) ∨
      data.owner i = fAgent copy ∨ data.owner i = eAgent copy := by
    rw [hd]
    rcases b_clip_roles positive full f fc fm fn copy chain complete hac hret (ix copy i) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (h.2 mixedH).elim
  have occurs (u : Fin 2) : ∃ i, data.owner i = uniformAgent copy u := by
    have hm := meets_of_retained_supported slots hac (hret _)
      (auxB_full positive full f fc fm fn copy u)
    obtain ⟨i, hi⟩ := chain.enumerates _ ((positive_iff_meets slots b.left b.right _).2 hm)
    exact ⟨ix copy i, by rw [hd, show ix copy (ix copy i) = i by by_cases hc : copy = 0 <;> simp [ix, hc], hi]⟩
  have first (i : Fin n) (hi : data.owner i = fAgent copy) : i.val = 0 := by
    have h := chain.support_outside_is_terminal hac hret (ix copy i)
      (show (P (chain.slot (ix copy i)).1).measure (Icc (F copy).left (F copy).right) = 1 by
        rw [← hd, hi]; exact profile16_auxiliary_full positive full f fc fm fn copy 0)
    fin_cases copy
    · simpa [ix] using h.2 (by norm_num [b, blockAt_right, blockAt_left])
    · have h' := h.1 (by norm_num [b, blockAt_right, blockAt_left])
      have hb := i.isLt
      simp only [ix, Fin.val_rev, Fin.mk_one, one_ne_zero, ite_false] at h'
      omega
  have last (i : Fin n) (hi : data.owner i = eAgent copy) : i.val + 1 = n := by
    have h := chain.support_outside_is_terminal hac hret (ix copy i)
      (show (P (chain.slot (ix copy i)).1).measure (Icc (E copy).left (E copy).right) = 1 by
        rw [← hd, hi]; exact profile16_auxiliary_full positive full f fc fm fn copy 1)
    fin_cases copy
    · simpa [ix] using h.1 (by norm_num [b, blockAt_right, blockAt_left])
    · have h' := h.2 (by norm_num [b, blockAt_right, blockAt_left])
      have hb := i.isLt
      simp only [ix, Fin.val_rev, Fin.mk_one, one_ne_zero, ite_false] at h'
      omega
  obtain ⟨i₀, hi₀⟩ := occurs 0
  obtain ⟨i₁, hi₁⟩ := occurs 1
  have hne : i₀ ≠ i₁ := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (uniform_inj copy (hi₀.symm.trans (h ▸ hi₁)))
  obtain ⟨u, i, j, hij, hi, hj⟩ : ∃ (u : Fin 2) (i j : Fin n), i < j ∧
      data.owner i = uniformAgent copy u ∧ data.owner j = uniformAgent copy u.rev := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨0, i₀, i₁, h, hi₀, hi₁⟩
    · exact ⟨1, i₁, i₀, h, hi₁, hi₀⟩
  have uni (k : Fin n) (hk : ∃ v, data.owner k = uniformAgent copy v) : k = i ∨ k = j := by
    obtain ⟨v, hv⟩ := hk
    have hv' : v = u ∨ v = u.rev := by fin_cases v <;> fin_cases u <;> decide
    rcases hv' with rfl | rfl
    · exact Or.inl (data.owner.injective (hv.trans hi.symm))
    · exact Or.inr (data.owner.injective (hv.trans hj.symm))
  have hidx : i.val + 1 = j.val := by
    have hlt : i.val < j.val := hij
    by_contra hn
    let k : Fin n := ⟨i.val + 1, by have := j.isLt; omega⟩
    have hk : k.val = i.val + 1 := rfl
    rcases all k with h | hf | he
    · rcases uni k h with heq | heq <;> simp_all
    · have := first k hf
      omega
    · have := last k he
      have := j.isLt
      omega
  have img (k : Fin n) : ClipImage slots retained copy b (data.owner k) (data.lo k) (data.hi k) := by
    have hk := data.image_eq k
    have ep : phys 0 ⊓ phys 1 = b.left ∧ phys 0 ⊔ phys 1 = b.right := by
      by_cases hc : copy = 0 <;> simp [phys, physical, hc, b.ordered.le]
    change phys '' Icc (data.lo k) (data.hi k) =
      Icc (clipLeft slots (phys 0 ⊓ phys 1) _) (clipRight slots (phys 0 ⊔ phys 1) _) at hk
    rw [ep.1, ep.2] at hk
    exact hk
  have val (v : Fin 2) (k : Fin n) : (P (uniformAgent copy v)).measure.real (d (data.owner k)) =
      data.hi k - data.lo k :=
    uniform_share positive full f fc fm fn copy hac clean hB uniform v _
      (data.lo_nonneg k) (data.positive k).le (data.hi_le k) (img k)
  have len : data.hi i - data.lo i = data.hi j - data.lo j := by
    have h₁ := envy (uniformAgent copy u) (data.owner j)
    have h₂ := envy (uniformAgent copy u.rev) (data.owner i)
    have hown₁ := val u i
    have hown₂ := val u.rev j
    rw [hi] at hown₁
    rw [hj] at hown₂
    rw [val u j, hown₁] at h₁
    rw [val u.rev i, hown₂] at h₂
    exact le_antisymm h₂ h₁
  have hadj := data.adjacent i j hidx
  let a := data.lo i
  let step := data.hi i - data.lo i
  have hm : a + step = data.hi i := by dsimp [a, step]; ring
  have he : a + 2 * step = data.hi j := by dsimp [a, step]; linarith
  refine ⟨⟨u, a, step, data.lo_nonneg i, sub_pos.mpr (data.positive i), he ▸ ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact data.hi_le j
  · by_cases hz : i.val = 0
    · exact Or.inl (data.starts i hz)
    · let k : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hk : k.val = i.val - 1 := rfl
      have hki : k.val + 1 = i.val := by omega
      have hkowner : data.owner k = fAgent copy := by
        rcases all k with hu | hf | hE
        · rcases uni k hu with eq | eq
          · have := congrArg Fin.val eq; omega
          · have := congrArg Fin.val eq; omega
        · exact hf
        · have := last k hE; have := i.isLt; omega
      refine Or.inr ?_
      change ClipImage slots retained copy b (fAgent copy) 0 (data.lo i)
      rw [← hkowner, ← data.starts k (first k hkowner), ← data.adjacent k i hki]
      exact img k
  · rw [hm, ← hi]
    exact img i
  · rw [hm, hadj, he, ← hj]
    exact img j
  · rw [he]
    by_cases hz : j.val + 1 = n
    · exact Or.inl (data.ends j hz)
    · let k : Fin n := ⟨j.val + 1, by have := j.isLt; omega⟩
      have hk : k.val = j.val + 1 := rfl
      have hkowner : data.owner k = eAgent copy := by
        rcases all k with hu | hf | he
        · rcases uni k hu with eq | eq
          · have := congrArg Fin.val eq; omega
          · have := congrArg Fin.val eq; omega
        · have := first k hf; omega
        · exact he
      exact Or.inr (by rw [← hkowner, data.adjacent j k hk, ← data.ends k (last k hkowner)]; exact img k)


private theorem physical_Icc (copy : Fin 2) (b : HBlock) {l r : ℝ} (h : l ≤ r) :
    let phys := physical copy b.left b.right
    phys '' Icc l r = if copy = 0 then Icc (phys l) (phys r) else Icc (phys r) (phys l) := by
  have hw := sub_nonneg.mpr b.ordered.le
  dsimp only
  by_cases hc : copy = 0
  · have hfun : physical copy b.left b.right = fun x => b.left + (b.right - b.left) * x := by
      funext x; simp [physical, hc]
    rw [hfun, ite_eq_left hc]
    refine ContinuousOn.image_Icc_of_monotoneOn (f := fun x => b.left + (b.right - b.left) * x) h (by fun_prop) ?_
    intro x _ y _ hxy
    linarith only [mul_le_mul_of_nonneg_left hxy hw]
  · have hfun : physical copy b.left b.right = fun x => b.right - (b.right - b.left) * x := by
      funext x; simp [physical, hc]
    rw [hfun, ite_eq_right hc]
    refine ContinuousOn.image_Icc_of_antitoneOn (f := fun x => b.right - (b.right - b.left) * x) h (by fun_prop) ?_
    intro x _ y _ hxy
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hxy hw) _

private theorem uniform_normalized (copy : Fin 2) (u : Fin 2) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (P (uniformAgent copy u)).measure.real (physical copy (B copy).left (B copy).right '' Icc l r) = r - l := by
  let b := B copy
  have hw : 0 < b.right - b.left := sub_pos.mpr b.ordered
  have hwl := mul_nonneg hw.le hl
  have hwr := mul_le_mul_of_nonneg_left hr hw.le
  have hwl_r := mul_le_mul_of_nonneg_left hlr hw.le
  have hv (x y : ℝ) : (P (uniformAgent copy u)).measure.real (Icc x y) =
      max 0 (min y b.right - max x b.left) / (b.right - b.left) := by
    fin_cases u <;> exact auxiliary_interval_value positive full f fc fm fn copy _ x y
  rw [physical_Icc copy b hlr]
  by_cases hc : copy = 0
  · simp only [physical, ite_eq_left hc]
    have hx : b.left ≤ b.left + (b.right - b.left) * l := by linarith
    have hy : b.left + (b.right - b.left) * r ≤ b.right := by linarith
    have hxy : 0 ≤ (b.left + (b.right - b.left) * r) - (b.left + (b.right - b.left) * l) := by linarith
    rw [hv, min_eq_left hy, max_eq_left hx, max_eq_right hxy]
    apply (div_eq_iff hw.ne').2
    ring
  · simp only [physical, ite_eq_right hc]
    have hx : b.left ≤ b.right - (b.right - b.left) * r := by linarith
    have hy : b.right - (b.right - b.left) * l ≤ b.right := by linarith
    have hxy : 0 ≤ (b.right - (b.right - b.left) * l) - (b.right - (b.right - b.left) * r) := by linarith
    rw [hv, min_eq_left hy, max_eq_left hx, max_eq_right hxy]
    apply (div_eq_iff hw.ne').2
    ring

/-- The actual rigid prefix profile has two consecutive equal-length uniform B pieces
    in the H branch, with only a possible F prefix and E suffix. -/
theorem exists_b_subdivision {d : Division 16} (slots : OrderedSlots d)
    (retained : Fin 16 → Bool) (copy : Fin 2) (complete : IsComplete d) (envy : IsEnvyFree P d)
    (hac : ∀ i, (P i).measure ≪ (volume : Measure ℝ))
    (hret : ∀ i, 0 < prefixValue P slots extent (i, retained i))
    (clean : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s) (B copy).left (B copy).right)
    (mixedH : Positive slots (H copy).left (H copy).right
      (rowEmbedding copy 1, retained (rowEmbedding copy 1))) :
    Nonempty (Subdivision slots retained copy (B copy)) :=
  exists_b_subdivision_of_uniform positive full f fc fm fn slots retained copy complete envy
    hac hret clean mixedH (uniform_normalized positive full f fc fm fn copy)

private noncomputable def bands (k : Fin 3) : ℝ × ℝ :=
  ![(4 / 100, 6 / 100), (44 / 100, 46 / 100), (94 / 100, 96 / 100)] k

private theorem band_image (copy : Fin 2) (k : Fin 3) :
    physical copy (B copy).left (B copy).right '' Icc (bands k).1 (bands k).2 =
      Icc (bandAt positive full copy k).left (bandAt positive full copy k).right := by
  rw [physical_Icc copy (B copy) (by fin_cases k <;> norm_num [bands])]
  fin_cases copy <;> fin_cases k <;>
    simp [physical, bandAt, bands, HBlock.orientedSlice, HBlock.slice] <;> congr 1 <;> ring

open CakeLowerLocalH (TakesH unnormalized)

/-- The H-branch B comparison data, with the H ownership and value identities
    supplied by the separate normalization of H. -/
theorem takesH_of_clean {d : Division 16} (slots : OrderedSlots d)
    (retained : Fin 16 → Bool) (copy : Fin 2) (complete : IsComplete d) (envy : IsEnvyFree P d)
    (hac : ∀ i, (P i).measure ≪ (volume : Measure ℝ))
    (hret : ∀ i, 0 < prefixValue P slots extent (i, retained i))
    (cleanSide : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s)
        (if copy = 0 then 0 else (E 1).right) (if copy = 0 then (E 0).left else extent))
    (mixedH : Positive slots (H copy).left (H copy).right
      (rowEmbedding copy 1, retained (rowEmbedding copy 1)))
    (owner : Fin 4 ↪ Fin 16) (actual : Fin 4 → Fin 4 → ℝ) (dest : Equiv.Perm (Fin 4))
    (owns : ∀ a, owner (dest a) = rowEmbedding copy a)
    (own_value : ∀ a, unnormalized P d (rowEmbedding copy) a (rowEmbedding copy a) = actual a (dest a)) :
    Nonempty (TakesH (rowEmbedding copy) owner actual (unnormalized P d (rowEmbedding copy))) := by
  have clean := clean_B_of_clean_side positive full slots retained copy cleanSide
  obtain ⟨sub⟩ := exists_b_subdivision positive full f fc fm fn slots retained copy complete envy
    hac hret clean mixedH
  let b := B copy
  let phys := physical copy b.left b.right
  let μ := (P (rowEmbedding copy 1)).measure
  let scale := 1 + 3 * bandMass
  have hscale : 0 ≤ scale := by norm_num [scale, bandMass]
  let val (p : Set ℝ) := scale * μ.real (phys '' p)
  have hB : b.right ≤ extent := (copySupport_subset_prefix positive copy
    (blockAt_subset_copy positive full copy 2
    (show b.right ∈ Icc b.left b.right from ⟨b.ordered.le, le_rfl⟩))).2
  have holder (a : Fin 16) {l r : ℝ} (image : ClipImage slots retained copy b a l r) :
      val (Icc l r) ≤ unnormalized P d (rowEmbedding copy) 1 a := by
    change scale * μ.real (phys '' Icc l r) ≤ scale * μ.real (d a)
    apply mul_le_mul_of_nonneg_left _ hscale
    rw [show phys '' Icc l r = _ from image,
      ← value_inter_eq_retained_clip slots retained b.inside_left hB clean hac (rowEmbedding copy 1) a]
    exact measureReal_mono inter_subset_left
  have padded (a : Fin 16) (x : ℝ) : val (Icc x x) ≤ unnormalized P d (rowEmbedding copy) 1 a := by
    change scale * μ.real (phys '' Icc x x) ≤ scale * μ.real (d a)
    rw [Icc_self, image_singleton]
    have hnull : μ {phys x} = 0 := hac _ (measure_singleton (phys x))
    rw [measureReal_def, hnull, ENNReal.toReal_zero, mul_zero]
    exact mul_nonneg hscale ENNReal.toReal_nonneg
  have fullBand (p : Set ℝ) (k : Fin 3) (hp : Icc (bands k).1 (bands k).2 ⊆ p) :
      bandMass ≤ val p := by
    have hv := mixed_band_value_ge positive full f fc fm fn copy k
    change bandMass / scale ≤ μ.real (Icc (bandAt positive full copy k).left (bandAt positive full copy k).right) at hv
    rw [← band_image positive full copy k] at hv
    calc
      bandMass = scale * (bandMass / scale) := by
        have hs : scale ≠ 0 := by norm_num [scale, bandMass]
        field_simp
      _ ≤ val p := mul_le_mul_of_nonneg_left (hv.trans (measureReal_mono (image_mono hp))) hscale
  refine ⟨⟨dest, owns, own_value, sub.start, sub.step, sub.step_pos.le, val, ?_, ?_⟩⟩
  · intro p hp
    rcases hp with hp | hp | hp
    · exact fullBand p 0 (by norm_num [bands] at hp ⊢; exact hp)
    · exact fullBand p 1 (by norm_num [bands] at hp ⊢; exact hp)
    · exact fullBand p 2 (by norm_num [bands] at hp ⊢; exact hp)
  · intro p hp
    simp only [blockPieces, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨fAgent copy, ?_⟩
      rcases sub.prefix_piece with eq | h
      · simpa only [eq] using padded (fAgent copy) 0
      · exact holder _ h
    · exact ⟨uniformAgent copy sub.first, holder _ sub.first_uniform⟩
    · exact ⟨uniformAgent copy sub.first.rev, holder _ sub.second_uniform⟩
    · refine ⟨eAgent copy, ?_⟩
      rcases sub.suffix_piece with eq | h
      · simpa only [eq] using padded (eAgent copy) 1
      · exact holder _ h

/-- In the H branch, the mixed row's own output share has no value from B. -/
theorem mixed_no_B {d : Division 16} (slots : OrderedSlots d) (retained : Fin 16 → Bool)
    (copy : Fin 2) (complete : IsComplete d)
    (hac : ∀ i, (P i).measure ≪ (volume : Measure ℝ))
    (hret : ∀ i, 0 < prefixValue P slots extent (i, retained i))
    (cleanSide : ∀ s ∈ prefixExtras slots.left slots.right extent retained,
      ¬ Meets (slots.left s) (slots.right s)
        (if copy = 0 then 0 else (E 1).right) (if copy = 0 then (E 0).left else extent))
    (mixedH : Positive slots (H copy).left (H copy).right
      (rowEmbedding copy 1, retained (rowEmbedding copy 1))) :
    (P (rowEmbedding copy 1)).measure (d (rowEmbedding copy 1) ∩ Icc (B copy).left (B copy).right) = 0 := by
  let a := rowEmbedding copy 1
  let b := B copy
  have hB : b.right ≤ extent := (copySupport_subset_prefix positive copy
    (blockAt_subset_copy positive full copy 2
    (show b.right ∈ Icc b.left b.right from ⟨b.ordered.le, le_rfl⟩))).2
  have clean := clean_B_of_clean_side positive full slots retained copy cleanSide
  obtain ⟨n, _, ⟨chain⟩⟩ := exists_clipChain slots complete retained b.inside_left
    (hB.trans full) b.ordered hB clean
  have noClip : ¬ Positive slots b.left b.right (a, retained a) := by
    intro hpos
    obtain ⟨i, hi⟩ := chain.enumerates _ hpos
    have h := b_clip_roles positive full f fc fm fn copy chain complete hac hret i
    rw [hi] at h
    have noAux (u : Fin 4) : a ≠ agentEquiv (copy, .inr u) := by
      intro he
      have he' : (Sum.inl 1 : Fin 4 ⊕ Fin 4) = Sum.inr u := congrArg Prod.snd (agentEquiv.injective he)
      simp at he'
    rcases h with ⟨u, h⟩ | h | h | h
    · exact noAux _ h
    · exact noAux _ h
    · exact noAux _ h
    · exact h.2 mixedH
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [value_inter_eq_retained_clip slots retained b.inside_left hB clean hac a a]
  have hz : volume (Icc (clipLeft slots b.left (a, retained a))
      (clipRight slots b.right (a, retained a))) = 0 := by
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr (le_of_not_gt noClip)
  rw [measureReal_def, hac a hz, ENNReal.toReal_zero]

end Prefix


end FairDivision.BF.Addendum.CakeLowerHBranchComparisons
