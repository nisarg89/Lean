import Voting.Basic

/-! Voter counts for ordinal objections and the monotonicity of undominated sets. -/

set_option autoImplicit false

namespace AdditamentPB.Ordinal

open Finset

abbrev Profile := MetricDistortion.Profile

variable {n m : ℕ}

/-- Voters who rank the outsider above every candidate in the set. -/
def opposition (P : Profile n m) (H : Finset (Fin m)) (c : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ h ∈ H, (P i h : ℕ) < (P i c : ℕ)

/-- A nonempty set with opposition strictly below the stated fraction. -/
def Undominated (P : Profile n m) (δ : ℝ) (H : Finset (Fin m)) : Prop :=
  H.Nonempty ∧ ∀ c ∉ H, ((opposition P H c).card : ℝ) < δ * (n : ℝ)

/-- Distance in rank from the first choice, whose rank distance is zero. -/
def rankDistance (P : Profile n m) (i : Fin n) (c : Fin m) : ℕ :=
  m - 1 - (P i c).val

theorem mem_opposition_iff (P : Profile n m) (H : Finset (Fin m)) (c : Fin m) (i : Fin n) :
    i ∈ opposition P H c ↔ ∀ h ∈ H, MetricDistortion.prefers (P i) c h := by
  simp [opposition, MetricDistortion.prefers]

theorem opposition_empty (P : Profile n m) (c : Fin m) :
    opposition P ∅ c = Finset.univ := by
  simp [opposition]

theorem opposition_anti (P : Profile n m) {G H : Finset (Fin m)} (h : G ⊆ H) (c : Fin m) :
    opposition P H c ⊆ opposition P G c := by
  intro i hi
  exact (mem_opposition_iff _ _ _ _).mpr fun g hg =>
    (mem_opposition_iff _ _ _ _).mp hi g (h hg)

theorem Undominated.mono {P : Profile n m} {δ : ℝ} {G H : Finset (Fin m)}
    (hG : Undominated P δ G) (h : G ⊆ H) : Undominated P δ H := by
  refine ⟨hG.1.mono h, fun c hc => ?_⟩
  have hGc : c ∉ G := fun hg => hc (h hg)
  have hcard := Finset.card_le_card (opposition_anti P h c)
  exact (Nat.cast_le.mpr hcard).trans_lt (hG.2 c hGc)

theorem exists_extension_card {H : Finset (Fin m)} {k : ℕ}
    (hH : H.card ≤ k) (hkm : k ≤ m) :
    ∃ G : Finset (Fin m), H ⊆ G ∧ G.card = k := by
  obtain ⟨G, hHG, _, hG⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ H)
    hH (by simpa using hkm)
  exact ⟨G, hHG, hG⟩

theorem exists_undominated_of_one_lt (P : Profile n m) (hn : 0 < n) {k : ℕ}
    (hk : 0 < k) (hkm : k ≤ m) {δ : ℝ} (hδ : 1 < δ) :
    ∃ H : Finset (Fin m), H.card = k ∧ Undominated P δ H := by
  obtain ⟨H, _, hH⟩ := exists_extension_card (H := (∅ : Finset (Fin m)))
    (by simp) hkm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨H, hH, Finset.card_pos.mp (hH ▸ hk), fun c _ => ?_⟩
  have hcard := Finset.card_le_card (Finset.subset_univ (opposition P H c))
  have hle : ((opposition P H c).card : ℝ) ≤ n := by
    exact_mod_cast (show (opposition P H c).card ≤ n by simpa using hcard)
  exact hle.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hδ) hn'])

theorem exists_rankDistance_zero (P : Profile n m) (hm : 0 < m) (i : Fin n) :
    ∃ c, rankDistance P i c = 0 := by
  let last : Fin m := ⟨m-1, by omega⟩
  refine ⟨(P i).symm last, ?_⟩
  simp [rankDistance, last]

theorem rankDistance_lt_of_prefers (P : Profile n m) {i : Fin n} {c d : Fin m}
    (h : MetricDistortion.prefers (P i) c d) :
    rankDistance P i c < rankDistance P i d := by
  have ha := (P i c).isLt
  have hb := (P i d).isLt
  change (P i d).val < (P i c).val at h
  unfold rankDistance
  omega

noncomputable section

/-- Relabel a strict score map given with smaller values denoting better candidates. -/
def rankingOfAscendingScores (score : Fin m → ℕ) (hs : Function.Injective score) :
    MetricDistortion.Ranking m :=
  let grades := Finset.univ.image score
  let hgrades : grades.card = m := by
    rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]
  let toGrades : Fin m ≃ grades :=
    Equiv.ofBijective (fun c => ⟨score c, Finset.mem_image_of_mem score (Finset.mem_univ c)⟩)
      (by
        constructor
        · intro a b hab
          exact hs (congrArg Subtype.val hab)
        · intro a
          obtain ⟨c, _, hc⟩ := Finset.mem_image.mp a.property
          exact ⟨c, Subtype.ext hc⟩)
  (toGrades.trans (grades.orderIsoOfFin hgrades).symm.toEquiv).trans Fin.revPerm

theorem rankingOfAscendingScores_prefers_iff (score : Fin m → ℕ)
    (hs : Function.Injective score) (a b : Fin m) :
    MetricDistortion.prefers (rankingOfAscendingScores score hs) a b ↔ score a < score b := by
  change Fin.rev _ < Fin.rev _ ↔ _
  rw [Fin.rev_lt_rev]
  let grades := Finset.univ.image score
  have hgrades : grades.card = m := by
    rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]
  let xa : grades := ⟨score a, Finset.mem_image_of_mem score (Finset.mem_univ a)⟩
  let xb : grades := ⟨score b, Finset.mem_image_of_mem score (Finset.mem_univ b)⟩
  change (grades.orderIsoOfFin hgrades).symm xa < (grades.orderIsoOfFin hgrades).symm xb ↔
    xa < xb
  exact (grades.orderIsoOfFin hgrades).symm.lt_iff_lt

end

end AdditamentPB.Ordinal
