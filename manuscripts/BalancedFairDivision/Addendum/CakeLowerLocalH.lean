import BalancedFairDivision.Addendum.CakePrefixGeometry
import BalancedFairDivision.Addendum.CakeRigidBlocks
import BalancedFairDivision.Addendum.CakeForcedCuts
import BalancedFairDivision.Addendum.CakePerturbation
import BalancedFairDivision.Addendum.CakeQueryLowerHeadlineStatement

/-! The four pieces used for rigidity are clipped segments in H, not whole shares. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerLocalH

open Set MeasureTheory CakeQueryModel CakeQueryLowerHeadline CakeForcedCuts CakeRigidBlocks
open BalancedFairDivision.Addendum.CakePrefixGeometry (Meets share)

abbrev Slot := Fin 16 × Bool

/-- The orientation-independent F barrier, in physical left-to-right order. -/
theorem eq_F_slot_of_meets_H_and_B (left right : Slot → ℝ)
    (disjoint : Pairwise fun s t => Disjoint (Ioo (left s) (right s)) (Ioo (left t) (right t)))
    {s f : Slot} {lo₁ hi₁ loF hiF lo₂ hi₂ : ℝ}
    (before : hi₁ ≤ loF) (after : hiF ≤ lo₂)
    (meetsF : Meets (left f) (right f) loF hiF)
    (meetsFirst : Meets (left s) (right s) lo₁ hi₁)
    (meetsSecond : Meets (left s) (right s) lo₂ hi₂) : s = f :=
  BalancedFairDivision.Addendum.CakePrefixGeometry.eq_protected_slot_of_meets_on_both_sides
    left right disjoint before after meetsF meetsFirst meetsSecond

/-- The extracted H prefix, with distinct owners and actual output slots. The fourth
    segment can be empty in the branch where agent 2 takes cake in B. -/
structure LocalPartition (division : Division 16) (left right : Slot → ℝ)
    (physical : ℝ → ℝ) where
  represents : ∀ a, division a =ᵐ[volume] share left right a
  disjoint : Pairwise fun s t => Disjoint (Ioo (left s) (right s)) (Ioo (left t) (right t))
  retained : Fin 16 → Bool
  owner : Fin 4 ↪ Fin 16
  cut : Fin 5 → ℝ
  ordered : Monotone cut
  zero : cut 0 = 0
  end_le : cut 4 ≤ 1
  contains : ∀ p : Fin 4, cut p.castSucc < cut p.succ → ∀ z ∈ Icc (cut p.castSucc) (cut p.succ),
    physical z ∈ Icc (left (owner p, retained (owner p))) (right (owner p, retained (owner p)))

/-- Consecutive positive H segments assigned to different slots meet at an output endpoint. -/
theorem first_cut_is_endpoint {division : Division 16} {left right : Slot → ℝ}
    {physical : ℝ → ℝ} (part : LocalPartition division left right physical)
    (first : part.cut 0 < part.cut 1) (second : part.cut 1 < part.cut 2) :
    ∃ s : Slot, physical (part.cut 1) = left s ∨ physical (part.cut 1) = right s := by
  let s : Slot := (part.owner 0, part.retained (part.owner 0))
  let t : Slot := (part.owner 1, part.retained (part.owner 1))
  have hst : s ≠ t := fun h => (by decide : (0 : Fin 4) ≠ 1)
    (part.owner.injective (congrArg Prod.fst h))
  have hs : physical (part.cut 1) ∈ Icc (left s) (right s) :=
    part.contains 0 first _ ⟨first.le, le_rfl⟩
  have ht : physical (part.cut 1) ∈ Icc (left t) (right t) :=
    part.contains 1 second _ ⟨le_rfl, second.le⟩
  by_contra h
  have left_ne (u : Slot) : physical (part.cut 1) ≠ left u := fun he => h ⟨u, Or.inl he⟩
  have right_ne (u : Slot) : physical (part.cut 1) ≠ right u := fun he => h ⟨u, Or.inr he⟩
  exact Set.disjoint_left.mp (part.disjoint hst)
    ⟨lt_of_le_of_ne hs.1 (left_ne s).symm, lt_of_le_of_ne hs.2 (right_ne s)⟩
    ⟨lt_of_le_of_ne ht.1 (left_ne t).symm, lt_of_le_of_ne ht.2 (right_ne t)⟩

def pieceValue (cumulative : Fin 4 → ℝ → ℝ) (cut : Fin 5 → ℝ) (a p : Fin 4) : ℝ :=
  cumulative a (cut p.succ) - cumulative a (cut p.castSucc)

noncomputable def unnormalized (profile : Profile (Fin 16)) (division : Division 16)
    (row : Fin 4 ↪ Fin 16) (a : Fin 4) (owner : Fin 16) : ℝ :=
  (if a = 1 then 1 + 3 * bandMass else 1) * (profile (row a)).measure.real (division owner)

private theorem unnormalized_envy {profile : Profile (Fin 16)} {division : Division 16}
    (envy : IsEnvyFree profile division) (row : Fin 4 ↪ Fin 16) (a : Fin 4) (b : Fin 16) :
    unnormalized profile division row a b ≤ unnormalized profile division row a (row a) := by
  unfold unnormalized
  apply mul_le_mul_of_nonneg_left (envy (row a) b)
  split <;> norm_num [bandMass]

/-- In the H branch the B block has two adjacent equal-length uniform agents' intervals,
    possibly with an F prefix and an E suffix. -/
structure TakesH (row owner : Fin 4 ↪ Fin 16) (actual : Fin 4 → Fin 4 → ℝ)
    (raw : Fin 4 → Fin 16 → ℝ) where
  dest : Equiv.Perm (Fin 4)
  owns : ∀ a, owner (dest a) = row a
  own_value : ∀ a, raw a (row a) = actual a (dest a)
  start : ℝ
  step : ℝ
  step_nonneg : 0 ≤ step
  bValue : Set ℝ → ℝ
  full_band : ∀ p, (Icc 0.04 0.06 ⊆ p ∨ Icc 0.44 0.46 ⊆ p ∨ Icc 0.94 0.96 ⊆ p) →
    bandMass ≤ bValue p
  b_holders : ∀ p ∈ blockPieces start step, ∃ b, bValue p ≤ raw 1 b

/-- In the B branch the fourth H segment is the F suffix. Agent 2 takes a single
    interval in B, with all of her own value from the three bands there. -/
structure TakesB (row owner : Fin 4 ↪ Fin 16) (cut : Fin 5 → ℝ)
    (actual : Fin 4 → Fin 4 → ℝ) (raw : Fin 4 → Fin 16 → ℝ) where
  dest : Equiv.Perm (Fin 4)
  suffix_owner : Fin 16
  suffix : owner 3 = suffix_owner
  dest_two : dest 1 = 3
  owns : ∀ a, a ≠ 1 → owner (dest a) = row a
  own_value : ∀ a, a ≠ 1 → raw a (row a) = actual a (dest a)
  end_eq : cut 4 = 1
  bLeft : ℝ
  bRight : ℝ
  firstLength : ℝ
  secondLength : ℝ
  first_ge : bRight - bLeft ≤ firstLength
  second_ge : bRight - bLeft ≤ secondLength
  budget : bRight - bLeft + firstLength + secondLength ≤ 1
  firstValue : ℝ
  middleValue : ℝ
  lastValue : ℝ
  own_two : raw 1 (row 1) = firstValue + middleValue + lastValue
  first_cap : firstValue ≤ bandMass
  middle_cap : middleValue ≤ bandMass
  last_cap : lastValue ≤ bandMass
  first_miss : ¬ (Icc bLeft bRight ∩ Icc 0.04 0.06).Nonempty → firstValue ≤ 0
  middle_miss : ¬ (Icc bLeft bRight ∩ Icc 0.44 0.46).Nonempty → middleValue ≤ 0
  last_miss : ¬ (Icc bLeft bRight ∩ Icc 0.94 0.96).Nonempty → lastValue ≤ 0

/-- The local extraction interface for the selected copy of a sixteen-agent output. -/
structure LocalExtraction (profile : Profile (Fin 16)) (division : Division 16)
    (left right : Slot → ℝ) (physical : ℝ → ℝ) (cumulative : Fin 4 → ℝ → ℝ) where
  part : LocalPartition division left right physical
  row : Fin 4 ↪ Fin 16
  lower : ∀ a p, pieceValue cumulative part.cut a p ≤
    unnormalized profile division row a (part.owner p)
  branch : Nonempty (TakesH row part.owner (pieceValue cumulative part.cut)
    (unnormalized profile division row)) ∨ Nonempty (TakesB row part.owner part.cut
      (pieceValue cumulative part.cut) (unnormalized profile division row))

private theorem base_le_favorite {base : Fin 4 → Fin 4 → ℝ}
    (hm : CakePerturbation.FavoriteMasses bandMass base) {a p q : Fin 4}
    (hf : Favorite a q) : base a p ≤ base a q := by
  have hp : base a p ≤ base a a := by
    by_cases he : p = a
    · rw [he]
    by_cases he' : p = a + 1
    · rw [he', ← hm.1 a]
    exact (hm.2.2.2 a p he he').le
  rcases hf with rfl | rfl
  · exact hp
  · rwa [← hm.1 a]

/-- Envy-freeness of the original division forces the selected local H cuts. -/
theorem local_cuts_eq_hidden {profile : Profile (Fin 16)} {division : Division 16}
    {left right : Slot → ℝ} {physical : ℝ → ℝ} {cumulative : Fin 4 → ℝ → ℝ}
    (localH : LocalExtraction profile division left right physical cumulative)
    (envy : IsEnvyFree profile division) (hidden : Fin 5 → ℝ)
    (hidden0 : hidden 0 = 0) (hidden4 : hidden 4 = 1)
    (favorites : CakePerturbation.FavoriteMasses bandMass (pieceValue cumulative hidden))
    (cumulative_error : ∀ a k, |cumulative a (localH.part.cut k) - cumulative a (hidden k) -
      (localH.part.cut k - hidden k)| ≤ (1 / 100) * |localH.part.cut k - hidden k|) :
    localH.part.cut = hidden := by
  let d : Fin 5 → ℝ := fun k => localH.part.cut k - hidden k
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun k : Fin 5 => |d k|)
    Finset.univ_nonempty
  let D := |d k|
  have hmax : ∃ j, |d j| = D := ⟨k, rfl⟩
  have hbound : ∀ j, |localH.part.cut j - hidden j| ≤ D := fun j => hk j (Finset.mem_univ j)
  have hzero : d 0 = 0 := by simp [d, localH.part.zero, hidden0]
  have herr (a p : Fin 4) : |pieceValue cumulative localH.part.cut a p -
      pieceValue cumulative hidden a p - increment d p| ≤ 2 * ((1 / 100) * D) := by
    simpa only [pieceValue, d, mul_assoc] using
      (piece_error_of_cumulative (cumulative a) hidden localH.part.cut
        (by norm_num : 0 ≤ (1 / 100 : ℝ)) hbound (cumulative_error a) p)
  have eqZero : d = 0 := by
    rcases localH.branch with hH | hB
    · obtain ⟨branch⟩ := hH
      have end_le : d 4 ≤ 0 := by
        change localH.part.cut 4 - hidden 4 ≤ 0
        rw [hidden4]
        exact sub_nonpos.mpr localH.part.end_le
      have compare (a p : Fin 4) : pieceValue cumulative localH.part.cut a p ≤
          pieceValue cumulative localH.part.cut a (branch.dest a) :=
        (localH.lower a p).trans ((unnormalized_envy envy localH.row a _).trans_eq
          (branch.own_value a))
      have threshold : bandMass ≤ pieceValue cumulative localH.part.cut 1 (branch.dest 1) :=
        bandMass_le_agent2_value_in_H branch.step_nonneg branch.bValue branch.full_band
          (fun p hp => by
            obtain ⟨b, hb⟩ := branch.b_holders p hp
            exact hb.trans ((unnormalized_envy envy localH.row 1 b).trans_eq (branch.own_value 1)))
      apply forced_cuts_in_H branch.dest d (pieceValue cumulative hidden)
        (pieceValue cumulative localH.part.cut) (eta := 1 / 100) (t := bandMass)
        (by norm_num) (by norm_num) hmax hzero end_le herr
      · exact fun _ _ hf => base_le_favorite favorites hf
      · exact fun a p _ => compare a p
      · have hf : Favorite 1 1 := Or.inl rfl
        exact (base_le_favorite favorites hf).trans_eq favorites.2.1
      · exact threshold
    · obtain ⟨branch⟩ := hB
      have end_eq : d 4 = 0 := by simp [d, branch.end_eq, hidden4]
      have own_le : unnormalized profile division localH.row 1 (localH.row 1) ≤ bandMass := by
        rw [branch.own_two]
        exact agent2_value_in_B_le_bandMass branch.first_ge branch.second_ge branch.budget
          branch.first_cap branch.middle_cap branch.last_cap
          branch.first_miss branch.middle_miss branch.last_miss
      apply forced_cuts_in_B branch.dest d (pieceValue cumulative hidden)
        (pieceValue cumulative localH.part.cut) (eta := 1 / 100) (t := bandMass)
        (by norm_num) (by norm_num) hmax hzero end_eq herr
      · exact fun _ _ _ hf => base_le_favorite favorites hf
      · intro a ha p _
        exact (localH.lower a p).trans ((unnormalized_envy envy localH.row a _).trans_eq
          (branch.own_value a ha))
      · intro p hp
        rcases hp with rfl | rfl
        · exact favorites.2.1
        · exact favorites.2.2.1
      · intro p _
        exact (localH.lower 1 p).trans ((unnormalized_envy envy localH.row 1 _).trans own_le)
  funext j
  exact sub_eq_zero.mp (congrFun eqZero j)

/-- One displaced hidden cut in the extracted copy suffices to reject the output. -/
theorem not_acceptable_of_local_extraction {ε : ℝ} {profile : Profile (Fin 16)}
    {division : Division 16} {left right : Slot → ℝ} {physical : ℝ → ℝ}
    {cumulative : Fin 4 → ℝ → ℝ} {hidden : Fin 5 → ℝ}
    (extract : Acceptable ε profile division →
      Nonempty (LocalExtraction profile division left right physical cumulative))
    (hidden0 : hidden 0 = 0) (hidden4 : hidden 4 = 1) (ordered : StrictMono hidden)
    (favorites : CakePerturbation.FavoriteMasses bandMass (pieceValue cumulative hidden))
    (density : ∀ a x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      |cumulative a x - cumulative a y - (x - y)| ≤ (1 / 100) * |x - y|)
    (avoids : ∀ s, physical (hidden 1) ≠ left s ∧ physical (hidden 1) ≠ right s) :
    ¬ Acceptable ε profile division := by
  intro accepted
  obtain ⟨localH⟩ := extract accepted
  have in_unit (cut : Fin 5 → ℝ) (hmono : Monotone cut) (h0 : cut 0 = 0)
      (h4 : cut 4 ≤ 1) (k : Fin 5) : cut k ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, (hmono (Fin.le_last k)).trans h4⟩
    rw [← h0]
    exact hmono (Fin.zero_le k)
  have hc := local_cuts_eq_hidden localH accepted.2.2.2 hidden hidden0 hidden4 favorites
    (fun a k => density a (localH.part.cut k) (hidden k)
      (in_unit _ localH.part.ordered localH.part.zero localH.part.end_le k)
      (in_unit _ ordered.monotone hidden0 hidden4.le k))
  obtain ⟨s, hs⟩ := first_cut_is_endpoint localH.part
    (by rw [hc]; exact ordered (by decide : (0 : Fin 5) < 1))
    (by rw [hc]; exact ordered (by decide : (1 : Fin 5) < 2))
  rw [hc] at hs
  exact hs.elim (avoids s).1 (avoids s).2

/-- The protocol must avoid the output endpoints in both copies, since the extracted copy
    need not be known before choosing the displaced profile. -/
theorem not_acceptable_of_two_copy_extraction {ε : ℝ} {profile : Profile (Fin 16)}
    {division : Division 16} {left right : Slot → ℝ} {physical : Fin 2 → ℝ → ℝ}
    {cumulative : Fin 2 → Fin 4 → ℝ → ℝ} {hidden : Fin 2 → Fin 5 → ℝ}
    (extract : Acceptable ε profile division → ∃ copy : Fin 2,
      Nonempty (LocalExtraction profile division left right (physical copy) (cumulative copy)))
    (hidden0 : ∀ copy, hidden copy 0 = 0) (hidden4 : ∀ copy, hidden copy 4 = 1)
    (ordered : ∀ copy, StrictMono (hidden copy))
    (favorites : ∀ copy, CakePerturbation.FavoriteMasses bandMass
      (pieceValue (cumulative copy) (hidden copy)))
    (density : ∀ copy a x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      |cumulative copy a x - cumulative copy a y - (x - y)| ≤ (1 / 100) * |x - y|)
    (avoids : ∀ copy s, physical copy (hidden copy 1) ≠ left s ∧
      physical copy (hidden copy 1) ≠ right s) : ¬ Acceptable ε profile division := by
  intro accepted
  obtain ⟨copy, localH⟩ := extract accepted
  exact not_acceptable_of_local_extraction (fun _ => localH) (hidden0 copy) (hidden4 copy)
    (ordered copy) (favorites copy) (density copy) (avoids copy) accepted


end FairDivision.BF.Addendum.CakeLowerLocalH
