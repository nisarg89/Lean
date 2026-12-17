import FairDivision.SC.Submodular
import ArithmeticPrograms.RAM.RationalHeight

/-! Capping bundle values, telescoping ordered marginals, and the extension inequality. -/

namespace SantaClaus.SMValuation

open EF1FPO.V5RamSize (Height)

variable {m : ℕ}

private theorem ratBits_length (q : ℚ) :
    (ratBits q).length = 2 * q.num.natAbs.size + 2 * q.den.size + 5 := by
  simp [ratBits, pack, frame, natBits, Nat.size_eq_bits_len]
  omega

theorem height_of_ratBits {B : ℕ} {q : ℚ} (h : (ratBits q).length ≤ B) : Height B q := by
  rw [ratBits_length] at h
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem ratBits_le_of_height {B : ℕ} {q : ℚ} (h : Height B q) :
    (ratBits q).length ≤ 4 * B + 9 := by
  have hpow : (2 : ℕ) ^ B < 2 ^ (B + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self B)
  have hn := Nat.size_le.mpr (h.1.trans_lt hpow)
  have hd := Nat.size_le.mpr (h.2.trans_lt hpow)
  rw [ratBits_length]
  omega

def marginal (f : SMValuation m) (S : Finset (Fin m)) (g : Fin m) : ℚ :=
  f (insert g S) - f S

theorem capAt_laws (f : SMValuation m) (T : ℚ) (hT : 0 < T) :
    IsSMValuation (fun S => min 1 (f S / T)) := by
  refine ⟨?_, ?_, ?_⟩
  · change min 1 (f.v ∅ / T) = 0
    rw [f.empty, zero_div, min_eq_right zero_le_one]
  · intro S U hSU
    exact min_le_min_left _ (div_le_div_of_nonneg_right (f.monotone hSU) hT.le)
  · intro S U g hSU hg
    have hSU' := div_le_div_of_nonneg_right (f.monotone hSU) hT.le
    have hS' := div_le_div_of_nonneg_right
      (f.monotone (Finset.subset_insert g S)) hT.le
    have hU' := div_le_div_of_nonneg_right
      (f.monotone (Finset.subset_insert g U)) hT.le
    have hDR : f (insert g U) / T - f U / T ≤ f (insert g S) / T - f S / T := by
      rw [← sub_div, ← sub_div]
      exact div_le_div_of_nonneg_right (f.diminishing hSU hg) hT.le
    dsimp only
    by_cases hU : f U / T ≤ 1
    · rw [min_eq_right hU, min_eq_right (hSU'.trans hU)]
      by_cases hS : f (insert g S) / T ≤ 1
      · rw [min_eq_right hS]
        linarith [min_le_right (1 : ℚ) (f (insert g U) / T)]
      · rw [min_eq_left (le_of_not_ge hS)]
        linarith [min_le_left (1 : ℚ) (f (insert g U) / T)]
    · rw [min_eq_left (le_of_not_ge hU), min_eq_left ((le_of_not_ge hU).trans hU'), sub_self]
      exact sub_nonneg.mpr (min_le_min_left _ hS')

/-- The normalized valuation used at a positive target. -/
def capAt (f : SMValuation m) (T : ℚ) (hT : 0 < T) : SMValuation m :=
  ofLaws (fun S => min 1 (f S / T)) (capAt_laws f T hT)

/-- Goods outside the given order have weight zero. -/
def supportWeights (f : SMValuation m) (order : List (Fin m)) (g : Fin m) : ℚ :=
  if g ∈ order then f.marginal (order.take (order.idxOf g)).toFinset g else 0

theorem marginal_nonneg (f : SMValuation m) (S : Finset (Fin m)) (g : Fin m) :
    0 ≤ f.marginal S g := by
  exact sub_nonneg.mpr (f.monotone (Finset.subset_insert g S))

theorem marginal_le_singleton (f : SMValuation m) (S : Finset (Fin m)) (g : Fin m) :
    f.marginal S g ≤ f {g} := by
  by_cases hg : g ∈ S
  · rw [marginal, Finset.insert_eq_of_mem hg, sub_self]
    exact f.nonneg _
  · simpa [marginal, f.empty] using f.diminishing (Finset.empty_subset S) hg

-- uses: height_of_ratBits ratBits_le_of_height EF1FPO.V5RamSize.Height.div
theorem capAt_bits (f : SMValuation m) (T : ℚ) (hT : 0 < T) {B : ℕ}
    (hB : ∀ S, (ratBits (f S)).length ≤ B) (S : Finset (Fin m)) :
    (ratBits (f.capAt T hT S)).length ≤ 12 * (B + (ratBits T).length + 1) := by
  change (ratBits (min 1 (f S / T))).length ≤ _
  obtain h | h := le_total 1 (f S / T)
  · rw [min_eq_left h]
    have hOne : (ratBits (1 : ℚ)).length = 9 := by decide
    omega
  · rw [min_eq_right h]
    have hf := height_of_ratBits (hB S)
    have ht : Height (ratBits T).length T := height_of_ratBits le_rfl
    have hb := ratBits_le_of_height (hf.div ht)
    omega

theorem le_marginal_extension (f : SMValuation m) (S A : Finset (Fin m)) :
    f A ≤ f S + ∑ g ∈ A, f.marginal S g := by
  refine (show f A ≤ f (S ∪ A) from f.monotone Finset.subset_union_right).trans ?_
  induction A using Finset.induction_on with
  | empty => simp
  | @insert g A hg ih =>
    rw [Finset.union_insert, Finset.sum_insert hg]
    have hd : f (insert g (S ∪ A)) - f (S ∪ A) ≤ f.marginal S g := by
      by_cases ht : g ∈ S ∪ A
      · rw [Finset.insert_eq_of_mem ht, sub_self]
        exact f.marginal_nonneg S g
      · exact f.diminishing Finset.subset_union_left ht
    linarith

theorem subadditive (f : SMValuation m) (S T : Finset (Fin m)) :
    f (S ∪ T) ≤ f S + f T := by
  induction T using Finset.induction_on with
  | empty => simp [f.empty]
  | @insert g T hg ih =>
    rw [Finset.union_insert]
    by_cases ht : g ∈ S ∪ T
    · rw [Finset.insert_eq_of_mem ht]
      exact ih.trans (add_le_add (le_rfl) (f.monotone (Finset.subset_insert g T)))
    · have hd := f.diminishing (show T ⊆ S ∪ T from Finset.subset_union_right) ht
      change f (insert g (S ∪ T)) - f (S ∪ T) ≤ f (insert g T) - f T at hd
      linarith

-- uses: le_marginal_extension marginal_le_singleton
theorem deletion_loss (f : SMValuation m) (S T : Finset (Fin m)) :
    f S - f (S \ T) ≤ ∑ g ∈ S ∩ T, f {g} := by
  have partition : S \ T ∪ S ∩ T = S := by
    ext g
    by_cases hg : g ∈ T <;> simp [hg]
  have h := f.subadditive (S \ T) (S ∩ T)
  rw [partition] at h
  have h' : f (S ∩ T) ≤ ∑ g ∈ S ∩ T, f {g} := by
    simpa [marginal, f.empty] using f.le_marginal_extension ∅ (S ∩ T)
  linarith

theorem supportWeights_nonneg (f : SMValuation m) (order : List (Fin m)) (g : Fin m) :
    0 ≤ f.supportWeights order g := by
  unfold supportWeights
  split
  · exact f.marginal_nonneg _ _
  · exact le_rfl

theorem supportWeights_le_singleton (f : SMValuation m) (order : List (Fin m)) (g : Fin m) :
    f.supportWeights order g ≤ f {g} := by
  unfold supportWeights
  split
  · exact f.marginal_le_singleton _ _
  · exact f.nonneg _

private theorem shift_laws (f : SMValuation m) (a : Fin m) :
    IsSMValuation (fun S => f (insert a S) - f {a}) := by
  refine ⟨sub_self _, ?_, ?_⟩
  · intro S T hST
    exact sub_le_sub_right (f.monotone (Finset.insert_subset_insert a hST)) _
  · intro S T g hST hg
    by_cases hga : g = a
    · subst g
      simp
    · have hgt : g ∉ insert a T := by simp [hga, hg]
      have h := f.diminishing (Finset.insert_subset_insert a hST) hgt
      change f (insert g (insert a T)) - f (insert a T) ≤
        f (insert g (insert a S)) - f (insert a S) at h
      rw [Finset.insert_comm g a T, Finset.insert_comm g a S] at h
      linarith

private def shifted (f : SMValuation m) (a : Fin m) : SMValuation m :=
  ofLaws (fun S => f (insert a S) - f {a}) (shift_laws f a)

private theorem support_cons_head (f : SMValuation m) (a : Fin m) (order : List (Fin m)) :
    f.supportWeights (a :: order) a = f {a} := by
  have hzero : f ∅ = 0 := f.empty
  simp [supportWeights, marginal, hzero]

private theorem support_cons_tail (f : SMValuation m) (a g : Fin m) (order : List (Fin m))
    (hga : g ≠ a) : f.supportWeights (a :: order) g = (shifted f a).supportWeights order g := by
  by_cases hg : g ∈ order
  · simp only [supportWeights, hg, List.mem_cons, hga, false_or, ite_true,
      List.idxOf_cons_ne order (Ne.symm hga), List.take_succ_cons, List.toFinset_cons]
    let S := (order.take (order.idxOf g)).toFinset
    change f (insert g (insert a S)) - f (insert a S) =
      (f (insert a (insert g S)) - f {a}) - (f (insert a S) - f {a})
    rw [Finset.insert_comm g a S]
    ring
  · simp [supportWeights, hga, hg]

theorem sum_supportWeights_eq (f : SMValuation m) (order : List (Fin m))
    (h : order.Nodup) : ∑ g ∈ order.toFinset, f.supportWeights order g = f order.toFinset := by
  induction order generalizing f with
  | nil =>
    have hzero : f ∅ = 0 := f.empty
    simp [hzero]
  | cons a order ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp h
    have hn : a ∉ order.toFinset := by simpa using hnot
    rw [List.toFinset_cons, Finset.sum_insert hn, support_cons_head]
    have hsum : (∑ g ∈ order.toFinset, f.supportWeights (a :: order) g) =
        ∑ g ∈ order.toFinset, (shifted f a).supportWeights order g :=
      Finset.sum_congr rfl fun g hg => support_cons_tail f a g order
        (fun e => hn (e ▸ hg))
    rw [hsum, ih (shifted f a) htail]
    change f {a} + (f (insert a order.toFinset) - f {a}) = f (insert a order.toFinset)
    ring

theorem sum_supportWeights_le (f : SMValuation m) (order : List (Fin m))
    (h : order.Nodup) (S : Finset (Fin m)) : ∑ g ∈ S, f.supportWeights order g ≤ f S := by
  induction order generalizing f S with
  | nil => simpa [supportWeights] using f.nonneg S
  | cons a order ih =>
    have htail := (List.nodup_cons.mp h).2
    by_cases ha : a ∈ S
    · rw [← Finset.sum_erase_add _ _ ha, support_cons_head]
      have hsum : (∑ g ∈ S.erase a, f.supportWeights (a :: order) g) =
          ∑ g ∈ S.erase a, (shifted f a).supportWeights order g :=
        Finset.sum_congr rfl fun g hg =>
          support_cons_tail f a g order (Finset.mem_erase.mp hg).1
      rw [hsum]
      have hbound := ih (shifted f a) htail (S.erase a)
      change (∑ g ∈ S.erase a, (shifted f a).supportWeights order g) ≤
        f (insert a (S.erase a)) - f {a} at hbound
      rw [Finset.insert_erase ha] at hbound
      linarith
    · have hsum : (∑ g ∈ S, f.supportWeights (a :: order) g) =
          ∑ g ∈ S, (shifted f a).supportWeights order g :=
        Finset.sum_congr rfl fun g hg => support_cons_tail f a g order
          (fun e => ha (e ▸ hg))
      rw [hsum]
      have hbound := ih (shifted f a) htail S
      change (∑ g ∈ S, (shifted f a).supportWeights order g) ≤
        f (insert a S) - f {a} at hbound
      have hshift := f.subadditive {a} S
      rw [Finset.singleton_union] at hshift
      linarith

end SantaClaus.SMValuation
