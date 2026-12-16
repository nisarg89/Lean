import SantaClaus.Algorithm.BatchResult

/-! The best support point fills enough optional big slots while keeping
every previously covered agent and all new small recipients covered. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Augment

variable {s : ExchangeInput} {a : ExchangeBatch s} {A B : Alloc s.I}
    {t : ℕ} {h : Round s B t} {ho : 1 ≤ opt s.I}

theorem outside_small (h : Round s B t) (i : Agent s) (hi : i ∈ s.R \ a.X) :
    i ∉ a.smallSet B := by
  obtain ⟨hr,hx⟩ := Finset.mem_sdiff.mp hi
  intro hb
  rcases Finset.mem_union.mp hb with h'|h'
  · exact hx h'
  · exact h.clear h' (Finset.mem_union.mpr (Or.inr hr))

theorem Pick.mandatory (p : Pick a h ho A) (ht : t < 4 * roundsLog s.I.n)
    (i : Agent s) (hi : i ∈ a.smallSet B ∪ Owners s.M) : i ∈ Owners A := by
  by_cases hs : i ∈ a.smallSet B
  · have hp := lt_of_lt_of_le
      (roundFloor_gt (h := s.h) (Nat.succ_pos t) ht) (p.small i hs)
    by_contra hn
    have hz : util s.I A i = 0 := Finset.sum_eq_zero fun g _ =>
      ite_eq_right fun hg => hn ((Augment.mem _ _).mpr ⟨g,hg⟩)
    exact (batch_cap_pos s).not_ge ((hz ▸ hp).le)
  · have hm := (Finset.mem_union.mp hi).resolve_left hs
    exact (Augment.mem _ _).mpr (slotCount_one.mp ((p.big_slots i hs).2 hm)).exists

theorem Pick.applied (p : Pick a h ho A) :
    optionalCount s.I (s.R \ a.X) A ≤ ((s.R \ a.X) ∩ Owners A).card := by
  let O := s.R \ a.X
  have he : optionalCount s.I O A = ∑ i ∈ O, slotCount s.I A i := by
    rw [optionalCount,← Finset.sum_filter]
    simp
  have ht : ∑ i ∈ O, (if i ∈ Owners A then 1 else 0 : ℕ) = (O ∩ Owners A).card := by
    rw [Finset.sum_boole]
    congr 1
  change optionalCount s.I O A ≤ (O ∩ Owners A).card
  rw [he,←ht]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hm : i ∈ Owners A
  · rw [ite_eq_left hm]
    exact (p.big_slots i (outside_small h i hi)).1
  · have hn : ∀ g, A g ≠ some i := fun g hg => hm ((Augment.mem _ _).mpr ⟨g,hg⟩)
    simp [slotCount,hn]

theorem Pick.start_fill (p : Pick a h ho A) :
    ((a.P.map Prod.fst).toFinset \ a.X).card ≤ 2 * optionalCount s.I (s.R \ a.X) A := by
  let S := (a.P.map Prod.fst).toFinset \ a.X
  let O := s.R \ a.X
  have hs : S ⊆ O := by
    intro i hi
    obtain ⟨hp,hx⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨a.main_start (List.mem_toFinset.mp hp),hx⟩
  have h₁ (i : Agent s) (hi : i ∈ S) : 1/2 ≤ ∑ g, a.fraction B t i g := by
    have hx := outside_small h i (hs hi)
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hi
    simp only [a.for_big hx,a.raw_row _ _ hn,ite_eq_left (List.mem_toFinset.mp hp)]
    split <;> norm_num
  have h₂ : (S.card : ℚ) * (1/2) ≤ ∑ i ∈ O, ∑ g, a.fraction B t i g := by
    have hh := Finset.sum_le_sum h₁
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg hs
      fun i _ _ => Finset.sum_nonneg fun g _ => (a.fraction_valid h).1 i g)
  obtain ⟨q,hq,⟨z,_⟩,hb⟩ := p
  have hm : (S.card : ℚ) * (1/2) ≤ (optionalCount s.I O A : ℚ) :=
    h₂.trans (hq.best O (z,A) hb)
  have hc : (S.card : ℚ) ≤ 2 * (optionalCount s.I O A : ℚ) := by linarith
  exact_mod_cast hc

theorem Pick.progress (p : Pick a h ho A) (ht : t < 4 * roundsLog s.I.n) :
    4 * ((Owners (retainRows (a.smallSet B)ᶜ A) ∪
      Owners (retainRows (a.smallSet B) A))ᶜ).card ≤ 3 * s.R.card := by
  have he : Owners (retainRows (a.smallSet B)ᶜ A) ∪
      Owners (retainRows (a.smallSet B) A) = Owners A := by
    rw [retained_owners,retained_owners,← Finset.union_inter_distrib_right]
    ext i
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_compl]
    tauto
  rw [he]
  let S := (a.P.map Prod.fst).toFinset
  have hs : S ⊆ s.R := fun _ hi => a.main_start (List.mem_toFinset.mp hi)
  have hc : S.card = (s.R.card+1)/2 := by
    unfold S
    rw [List.toFinset_card_of_nodup a.initial.2.1,List.length_map]
    exact a.initial.1
  have hsw : (S ∩ a.X).card ≤ (s.R ∩ a.X).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hs)
  have hu : (Owners A)ᶜ ⊆ (s.R \ a.X) \ Owners A := by
    intro i hi
    have hn := Finset.mem_compl.mp hi
    have hm : i ∉ a.smallSet B ∪ Owners s.M := mt (p.mandatory ht i) hn
    have hr : i ∈ s.R := by
      rw [h.uncovered,Finset.mem_compl]
      simp only [ExchangeBatch.smallSet,Finset.mem_union] at hm ⊢
      tauto
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hr,fun hx =>
      hm (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx))))⟩,hn⟩
  apply progress_exchange (switched := (s.R ∩ a.X).card)
    (matched := optionalCount s.I (s.R \ a.X) A)
  · have hf := p.start_fill
    have ho := Finset.card_sdiff_add_card_inter S a.X
    change (S \ a.X).card ≤ _ at hf
    omega
  · have hf := p.applied
    have hm := Finset.card_le_card hu
    have hr := Finset.card_sdiff_add_card_inter s.R a.X
    have ha := Finset.card_sdiff_add_card_inter (s.R \ a.X) (Owners A)
    omega

end SantaClaus
