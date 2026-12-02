import FairDivision.Definitions

/-! Upper cuts in finite scores and stability under replacing a boundary key. -/

set_option autoImplicit false

namespace FairDivision.Finite.RankCuts

def RankCut {I : Type*} [DecidableEq I] (S : Finset I) (score : I → ℝ)
    (A : Finset I) : Prop := A ⊆ S ∧ ∀ a ∈ A, ∀ b ∈ S \ A, score b ≤ score a

theorem rankCuts_nested_or_tie {I : Type*} [DecidableEq I] {S A B : Finset I}
    (score : I → ℝ) (hA : RankCut S score A) (hB : RankCut S score B)
    (hlevels : ∀ t : ℝ, (S.filter (fun i => score i = t)).card ≤ 2) :
    A ⊆ B ∨ B ⊆ A ∨ ∃ a b, A \ B = {a} ∧ B \ A = {b} ∧ score a = score b := by
  by_cases ab : A ⊆ B
  · exact Or.inl ab
  by_cases ba : B ⊆ A
  · exact Or.inr (Or.inl ba)
  obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr ab
  obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr ba
  have same {x y : I} (hx : x ∈ A \ B) (hy : y ∈ B \ A) : score x = score y := by
    obtain ⟨xa, xb⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨yb, ya⟩ := Finset.mem_sdiff.mp hy
    exact le_antisymm (hB.2 y yb x (Finset.mem_sdiff.mpr ⟨hA.1 xa, xb⟩))
      (hA.2 x xa y (Finset.mem_sdiff.mpr ⟨hB.1 yb, ya⟩))
  have subset : (A \ B) ∪ (B \ A) ⊆ S.filter (fun i => score i = score a) := by
    intro x hx
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨hA.1 (Finset.mem_sdiff.mp hx).1, (same hx hb).trans (same ha hb).symm⟩
    · exact ⟨hB.1 (Finset.mem_sdiff.mp hx).1, (same ha hx).symm⟩
  have disjoint : Disjoint (A \ B) (B \ A) := by
    refine Finset.disjoint_left.mpr (fun x xa xb => ?_)
    exact (Finset.mem_sdiff.mp xb).2 (Finset.mem_sdiff.mp xa).1
  have unionCard := (Finset.card_le_card subset).trans (hlevels (score a))
  rw [Finset.card_union_of_disjoint disjoint] at unionCard
  have positiveA := Finset.card_pos.mpr ⟨a, ha⟩
  have positiveB := Finset.card_pos.mpr ⟨b, hb⟩
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show (B \ A).card = 1 by omega)
  exact Or.inr (Or.inr ⟨u, v, hu, hv,
    same (hu.symm ▸ Finset.mem_singleton_self u) (hv.symm ▸ Finset.mem_singleton_self v)⟩)

def OppositeAtTie {I : Type*} (C : Finset I) (score : I → ℝ) (f e : I) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → score a = score b →
    (score f < score a ∧ score a < score e) ∨ (score e < score a ∧ score a < score f)

private theorem rankCut_inter {I : Type*} [DecidableEq I] {S C A : Finset I} {score : I → ℝ}
    (h : RankCut S score A) (hC : C ⊆ S) : RankCut C score (A ∩ C) := by
  refine ⟨Finset.inter_subset_right, ?_⟩
  intro a ha b hb
  obtain ⟨ha, _⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbC, hb⟩ := Finset.mem_sdiff.mp hb
  exact h.2 a ha b (Finset.mem_sdiff.mpr ⟨hC hbC,
    fun hbA => hb (Finset.mem_inter.mpr ⟨hbA, hbC⟩)⟩)

theorem rankCut_compl {I : Type*} [DecidableEq I] {S A : Finset I} {score : I → ℝ}
    (h : RankCut S score A) : RankCut S (fun i => -score i) (S \ A) := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [Finset.sdiff_sdiff_eq_self h.1]
  exact fun a ha b hb => neg_le_neg (h.2 b hb a ha)

private theorem cut_card_insert {I : Type*} [DecidableEq I] {C A : Finset I} {f : I}
    (hA : A ⊆ insert f C) (hf : f ∉ C) :
    A.card = (A ∩ C).card + if f ∈ A then 1 else 0 := by
  by_cases inA : f ∈ A
  · have representation : A = insert f (A ∩ C) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hx
        exact (Finset.mem_insert.mp (hA hx)).imp_right (fun hc => ⟨hx,hc⟩)
      · rintro (rfl | hx)
        · exact inA
        · exact hx.1
    have excluded : f ∉ A ∩ C := fun h => hf (Finset.mem_inter.mp h).2
    rw [ite_eq_left inA]
    have card := Finset.card_insert_of_notMem (s := A ∩ C) excluded
    rwa [← representation] at card
  · have subset : A ⊆ C := fun x hx => (Finset.mem_insert.mp (hA hx)).resolve_left
      (fun equal => inA (equal ▸ hx))
    rw [Finset.inter_eq_left.mpr subset, ite_eq_right inA, add_zero]

private theorem outside_forbidden_choice {I : Type*} [DecidableEq I]
    {C A B : Finset I} {f e a b : I} {score : I → ℝ}
    (hA : RankCut (insert f C) score A) (hB : RankCut (insert e C) score B)
    (ha : a ∈ (A ∩ C) \ (B ∩ C)) (hb : b ∈ (B ∩ C) \ (A ∩ C))
    (heq : score a = score b)
    (opposition : (score f < score a ∧ score a < score e) ∨
      (score e < score a ∧ score a < score f))
    (sameSide : f ∈ A ↔ e ∈ B) : False := by
  obtain ⟨ha, notBa⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hb, notAb⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨aInA, aInC⟩ := Finset.mem_inter.mp ha
  obtain ⟨bInB, bInC⟩ := Finset.mem_inter.mp hb
  have aNotB : a ∉ B := fun h => notBa (Finset.mem_inter.mpr ⟨h,aInC⟩)
  have bNotA : b ∉ A := fun h => notAb (Finset.mem_inter.mpr ⟨h,bInC⟩)
  by_cases outA : f ∈ A
  · have outB := sameSide.mp outA
    have fHigh := hA.2 f outA b
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem bInC,bNotA⟩)
    have eHigh := hB.2 e outB a
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem aInC,aNotB⟩)
    rcases opposition with h | h
    · exact h.1.not_ge (heq.trans_le fHigh)
    · exact h.1.not_ge eHigh
  · have outB := mt sameSide.mpr outA
    have fLow := hA.2 a aInA f (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,outA⟩)
    have eLow := hB.2 b bInB e (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,outB⟩)
    rcases opposition with h | h
    · exact h.2.not_ge (eLow.trans_eq heq.symm)
    · exact h.2.not_ge fLow

theorem equal_rank_replacement {I : Type*} [DecidableEq I] {C A B : Finset I}
    {f e : I} (score : I → ℝ) (hf : f ∉ C) (he : e ∉ C)
    (hA : RankCut (insert f C) score A) (hB : RankCut (insert e C) score B)
    (equalSize : A.card = B.card) (ties : ∀ t, (C.filter (fun i => score i = t)).card ≤ 2)
    (opposition : OppositeAtTie C score f e) : (A \ B).card ≤ 1 ∧ (B \ A).card ≤ 1 := by
  have cutA := rankCut_inter hA (Finset.subset_insert f C)
  have cutB := rankCut_inter hB (Finset.subset_insert e C)
  have diffSize := Finset.card_sdiff_comm equalSize
  have one {A B : Finset I} {f : I} (hA : A ⊆ insert f C)
      (inc : A ∩ C ⊆ B ∩ C) : (A \ B).card ≤ 1 := by
    suffices sub : A \ B ⊆ {f} by simpa using Finset.card_le_card sub
    intro x hx
    obtain ⟨inA, notInB⟩ := Finset.mem_sdiff.mp hx
    rw [Finset.mem_singleton]
    exact (Finset.mem_insert.mp (hA inA)).resolve_right (fun inC =>
      notInB (Finset.mem_inter.mp (inc (Finset.mem_inter.mpr ⟨inA,inC⟩))).1)
  rcases rankCuts_nested_or_tie score cutA cutB ties with ab | ba | ⟨a,b,as,bs,eq⟩
  · exact ⟨one hA.1 ab, diffSize ▸ one hA.1 ab⟩
  · exact ⟨diffSize.symm ▸ one hB.1 ba, one hB.1 ba⟩
  · have aMem : a ∈ (A ∩ C) \ (B ∩ C) := as.symm ▸ Finset.mem_singleton_self a
    have bMem : b ∈ (B ∩ C) \ (A ∩ C) := bs.symm ▸ Finset.mem_singleton_self b
    have aC := (Finset.mem_inter.mp (Finset.mem_sdiff.mp aMem).1).2
    have bC := (Finset.mem_inter.mp (Finset.mem_sdiff.mp bMem).1).2
    have ne : a ≠ b := by
      intro equal
      subst b
      exact (Finset.mem_sdiff.mp aMem).2 (Finset.mem_sdiff.mp bMem).1
    have equalDiff : ((A ∩ C) \ (B ∩ C)).card = ((B ∩ C) \ (A ∩ C)).card := by
      rw [as, bs, Finset.card_singleton, Finset.card_singleton]
    have commonSize := Finset.card_sdiff_eq_card_sdiff_iff.mp equalDiff
    have totalA := cut_card_insert hA.1 hf
    have totalB := cut_card_insert hB.1 he
    have sameSide : f ∈ A ↔ e ∈ B := by
      by_cases fA : f ∈ A <;> by_cases eB : e ∈ B <;>
        simp [fA, eB] at totalA totalB ⊢ <;> omega
    exact (outside_forbidden_choice hA hB aMem bMem eq
      (opposition a aC b bC ne eq) sameSide).elim

end FairDivision.Finite.RankCuts
