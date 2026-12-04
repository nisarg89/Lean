import Mathlib

/-! Finite decreasing enumerations, prefix masses, and the ordered-rectangle comparisons
used in ordered harmonic entropy. The sorted-prefix declarations adapt MIT-licensed
ABCVotingLean (Dominik Peters), revision 1cdea847e12f50c9905b045649ada808263fc8ea. -/

namespace AdditamentPB

open Finset

def prefixMass {d : ℕ} (v : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ (univ : Finset (Fin d)).filter (fun i => i.val < k), v i

noncomputable def decreasingEnumeration {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Fin (Fintype.card ι) ≃ ι :=
  (Tuple.sort (fun i : Fin (Fintype.card ι) =>
    OrderDual.toDual (v ((Fintype.equivFin ι).symm i)))).trans (Fintype.equivFin ι).symm

theorem antitone_decreasingEnumeration {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Antitone (v ∘ decreasingEnumeration v) := by
  exact Tuple.monotone_sort (fun i : Fin (Fintype.card ι) =>
    (OrderDual.toDual (v ((Fintype.equivFin ι).symm i))))

theorem sum_le_prefixMass {d : ℕ} (v : Fin d → ℝ) (hv : Antitone v)
    (J : Finset (Fin d)) : ∑ i ∈ J, v i ≤ prefixMass v J.card := by
  classical
  let P : Finset (Fin d) := univ.filter (fun i => (i : ℕ) < J.card)
  have hJd : J.card ≤ d := by simpa using card_le_univ J
  have hPcard : P.card = J.card := by
    simp only [P, Fin.card_filter_val_lt, min_eq_right hJd]
  change (∑ i ∈ J, v i) ≤ ∑ i ∈ P, v i
  by_cases ht : J.card < d
  · let a : Fin d := ⟨J.card, ht⟩
    have hout : ∑ i ∈ J \ P, v i ≤ ((J \ P).card : ℝ) * v a := by
      calc
        _ ≤ ∑ _i ∈ J \ P, v a := by
          apply sum_le_sum
          intro i hi
          apply hv
          have hn := (mem_sdiff.mp hi).2
          change J.card ≤ i.val
          simpa only [P, mem_filter, mem_univ, true_and, not_lt] using hn
        _ = _ := by simp
    have hin : ((P \ J).card : ℝ) * v a ≤ ∑ i ∈ P \ J, v i := by
      calc
        _ = ∑ _i ∈ P \ J, v a := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          apply hv
          exact (mem_filter.mp (mem_sdiff.mp hi).1).2.le
    have hc : (J \ P).card = (P \ J).card := by
      have h1 := card_sdiff_add_card_inter J P
      have h2 := card_sdiff_add_card_inter P J
      rw [inter_comm P J] at h2
      omega
    have hj := sum_sdiff (f := v) (inter_subset_left : J ∩ P ⊆ J)
    have hp := sum_sdiff (f := v) (inter_subset_left : P ∩ J ⊆ P)
    simp only [sdiff_inter_self_left] at hj hp
    rw [inter_comm P J] at hp
    rw [hc] at hout
    linarith
  · have heq : P = univ := by
      ext i
      simp only [P, mem_filter, mem_univ, true_and, iff_true]
      omega
    have hJeq : J = univ := eq_univ_of_card J (by simpa using (show J.card = d by omega))
    rw [heq, hJeq]

/-- The mass in the `k` largest coordinates, counted with multiplicity. -/
noncomputable def largestMass {ι : Type*} [Fintype ι] (v : ι → ℝ) (k : ℕ) : ℝ :=
  prefixMass (v ∘ decreasingEnumeration v) k

theorem sum_le_largestMass {ι : Type*} [Fintype ι] (v : ι → ℝ) (J : Finset ι) :
    ∑ i ∈ J, v i ≤ largestMass v J.card := by
  classical
  let e := decreasingEnumeration v
  let K := J.map e.symm.toEmbedding
  have hc : K.card = J.card := card_map _
  have hsum : ∑ i ∈ K, (v ∘ e) i = ∑ i ∈ J, v i := by
    simp [K]
  have h := sum_le_prefixMass (v ∘ e) (antitone_decreasingEnumeration v) K
  rw [hsum, hc] at h
  exact h

theorem exists_subset_attaining_largestMass {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∃ J : Finset ι, J.card = k ∧ ∑ i ∈ J, v i = largestMass v k := by
  classical
  let P : Finset (Fin (Fintype.card ι)) := univ.filter (fun i => i.val < k)
  refine ⟨P.map (decreasingEnumeration v).toEmbedding, ?_, ?_⟩
  · rw [card_map]
    simp only [P, Fin.card_filter_val_lt, min_eq_right hk]
  · simp only [sum_map]
    rfl

private theorem filter_val_lt_succ {d k : ℕ} (hk : k < d) :
    (univ : Finset (Fin d)).filter (fun i => i.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter (fun i => i.val < k)) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private theorem prefixMass_succ {d k : ℕ} (v : Fin d → ℝ) (hk : k < d) :
    prefixMass v (k + 1) = prefixMass v k + v ⟨k, hk⟩ := by
  unfold prefixMass
  rw [filter_val_lt_succ hk, sum_insert (by simp), add_comm]

private theorem prefixMass_first {d : ℕ} (v : Fin (d + 1) → ℝ) :
    prefixMass v 1 = v 0 := by
  change prefixMass v (0 + 1) = _
  rw [prefixMass_succ v (by omega)]
  simp [prefixMass]

private theorem prefixMass_mono {d : ℕ} {v : Fin d → ℝ} (hv : ∀ j, 0 ≤ v j) :
    Monotone (prefixMass v) := by
  intro k l hkl
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ i, ((mem_filter.mp hi).2).trans_le hkl⟩
  · exact fun i _ _ => hv i

private theorem sum_prefix_differences {d : ℕ} (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ d) :
    (∑ i ∈ (univ : Finset (Fin d)).filter (fun i => i.val < k),
      (f i.val - f (i.val + 1))) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [filter_val_lt_succ (by omega), sum_insert (by simp), ih (by omega : k ≤ d)]
    ring

/-- An indexed ordered-rectangle comparison for removing one entry and shifting prefix heights. -/
theorem ordered_list_addition {d : ℕ} {v : Fin (d + 1) → ℝ} (hv : Antitone v)
    (hpos : ∀ j, 0 < v j) {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Ici (v 0)))
    (hgconv : ConvexOn ℝ (Set.Ici (v 0)) g) (j : Fin (d + 1)) :
    v j * g (prefixMass v (j.val + 1)) +
      ∑ h ∈ (univ : Finset (Fin (d + 1))).filter (· < j),
        v h * (g (prefixMass v (h.val + 1)) - g (prefixMass v (h.val + 1) + v j))
      ≥ v j * g (v 0) := by
  let K := (univ : Finset (Fin (d + 1))).filter (· < j)
  let f := fun k => g (prefixMass v (k + 1))
  have hstep (h : Fin (d + 1)) (hh : h ∈ K) :
      v j * (f h.val - f (h.val + 1)) ≤
        v h * (g (prefixMass v (h.val + 1)) - g (prefixMass v (h.val + 1) + v j)) := by
    have hh' : h.val < j.val := (mem_filter.mp hh).2
    let next : Fin (d + 1) := ⟨h.val + 1, by omega⟩
    let s := prefixMass v (h.val + 1)
    let β := v j / v next
    have hβ : 0 ≤ β := div_nonneg (hpos j).le (hpos next).le
    have hβle : β ≤ 1 :=
      (div_le_one (hpos next)).mpr (hv (show next ≤ j by change h.val + 1 ≤ j.val; omega))
    have hs : v 0 ≤ s := by
      rw [← prefixMass_first v]
      exact prefixMass_mono (fun i => (hpos i).le) (by omega)
    have hs' : v 0 ≤ s + v next := hs.trans (le_add_of_nonneg_right (hpos next).le)
    have hβmul : β * v next = v j := div_mul_cancel₀ _ (hpos next).ne'
    have hshift : (1 - β) • s + β • (s + v next) = s + v j := by
      simp only [smul_eq_mul]
      linear_combination hβmul
    have hcv := hgconv.2 hs hs' (sub_nonneg.mpr hβle) hβ (sub_add_cancel 1 β)
    rw [hshift] at hcv
    simp only [smul_eq_mul] at hcv
    have hsc : 0 ≤ g s - g (s + v j) :=
      sub_nonneg.mpr (hg hs (hs.trans (le_add_of_nonneg_right (hpos j).le))
        (le_add_of_nonneg_right (hpos j).le))
    have hcv' := mul_le_mul_of_nonneg_left hcv (hpos next).le
    have hpartial : v j * (g s - g (s + v next)) ≤ v next * (g s - g (s + v j)) := by
      nlinarith only [hcv', congrArg (fun x => x * g s) hβmul,
        congrArg (fun x => x * g (s + v next)) hβmul]
    have hpn : prefixMass v (h.val + 1 + 1) = s + v next := prefixMass_succ v next.isLt
    change v j * (g s - g (prefixMass v (h.val + 1 + 1))) ≤ v h * (g s - g (s + v j))
    rw [hpn]
    exact hpartial.trans (mul_le_mul_of_nonneg_right (hv (show h ≤ next by
      change h.val ≤ h.val + 1
      omega)) hsc)
  have hsum := sum_le_sum hstep
  rw [← mul_sum] at hsum
  have htel : (∑ h ∈ K, (f h.val - f (h.val + 1))) = f 0 - f j.val :=
    sum_prefix_differences f j.val j.isLt.le
  rw [htel] at hsum
  change v j * (g (prefixMass v 1) - g (prefixMass v (j.val + 1))) ≤ _ at hsum
  rw [prefixMass_first] at hsum
  linarith [mul_sub (v j) (g (v 0)) (g (prefixMass v (j.val + 1)))]

theorem prefixMass_list (xs : List ℝ) (k : ℕ) (hk : k ≤ xs.length) :
    prefixMass (fun i : Fin xs.length => xs[i]) k = (xs.take k).sum := by
  induction k with
  | zero => simp [prefixMass]
  | succ k ih =>
    have hlt : k < xs.length := by omega
    rw [prefixMass_succ _ hlt, ih hlt.le, List.take_succ_eq_append_getElem hlt,
      List.sum_append, List.sum_singleton]
    rfl

/-- List form of the ordered-rectangle comparison, using the utility-list head as the
first reserve size. -/
theorem ordered_list_addition_take {xs : List ℝ} (hn : xs ≠ [])
    (hs : xs.Pairwise (· ≥ ·)) (hpos : ∀ v ∈ xs, 0 < v) {g : ℝ → ℝ}
    (hg : AntitoneOn g (Set.Ici (xs.headD 0))) (hgconv : ConvexOn ℝ (Set.Ici (xs.headD 0)) g)
    (j : Fin xs.length) :
    xs[j] * g ((xs.take (j.val + 1)).sum) +
      ∑ h ∈ (univ : Finset (Fin xs.length)).filter (· < j),
        xs[h] * (g ((xs.take (h.val + 1)).sum) - g ((xs.take (h.val + 1)).sum + xs[j]))
      ≥ xs[j] * g (xs.headD 0) := by
  cases xs with
  | nil => exact (hn rfl).elim
  | cons x xs =>
    let v := fun i : Fin (xs.length + 1) => (x :: xs)[i]
    have hv : Antitone v := by
      intro i k hik
      rcases eq_or_lt_of_le hik with rfl | hik
      · exact le_rfl
      · exact hs.rel_getElem_of_lt i.isLt k.isLt hik
    have hvpos (i) : 0 < v i := hpos _ (List.getElem_mem i.isLt)
    have h := ordered_list_addition (v := v) hv hvpos hg hgconv j
    have hprefix (i : Fin (xs.length + 1)) :
        prefixMass v (i.val + 1) = ((x :: xs).take (i.val + 1)).sum :=
      prefixMass_list (x :: xs) (i.val + 1) i.isLt
    simp only [hprefix] at h
    exact h

end AdditamentPB
