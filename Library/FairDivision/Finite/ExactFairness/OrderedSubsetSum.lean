import FairDivision.Finite.ExactFairness.StrictMonoRank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sums over a finite ordinal subset in increasing index order
-/

set_option autoImplicit false

namespace FairDivision

/-- Reindex a sum over a finite subset by its increasing ordinal rank. -/
theorem sum_finset_by_increasing_rank {N : ℕ}
    {G : Type*} [AddCommMonoid G]
    (S : Finset (Fin N)) (u : Fin N → G) :
    (∑ x ∈ S, u x) =
      ∑ j : Fin S.card, u (S.orderEmbOfFin rfl j) := by
  classical
  have h := Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv
    (fun j : Fin S.card => u (S.orderEmbOfFin rfl j))
    (fun x : S => u x.1) (by intro j; rfl)
  calc
    (∑ x ∈ S, u x) = ∑ x : S, u x.1 := by
      rw [← Finset.sum_attach S u, Finset.attach_eq_univ]
    _ = ∑ j : Fin S.card, u (S.orderEmbOfFin rfl j) := h.symm

/-- For an antitone score sequence, any selected indices have total
score at most the equally many first indices. -/
theorem antitone_sum_subset_le_initial {N : ℕ}
    (u : Fin N → ℝ) (hu : Antitone u)
    (S : Finset (Fin N)) :
    (∑ x ∈ S, u x) ≤
      ∑ j : Fin S.card,
        u (Fin.castLE (by
          calc
            S.card ≤ (Finset.univ : Finset (Fin N)).card :=
              Finset.card_le_card (Finset.subset_univ S)
            _ = N := by simp) j) := by
  classical
  have hcN : S.card ≤ N := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_le_card (Finset.subset_univ S)
      _ = N := by simp
  rw [sum_finset_by_increasing_rank]
  apply Finset.sum_le_sum
  intro j _
  apply hu
  exact Fin.le_iff_val_le_val.mpr
    (fin_strictMono_rank_le (S.orderEmbOfFin rfl)
      (S.orderEmbOfFin rfl).strictMono j)

/-- Initial sums of a nonnegative finite sequence grow with their
prefix length. -/
theorem nonneg_initial_sum_mono {N : ℕ}
    (u : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i)
    {c k : ℕ} (hck : c ≤ k) (hkN : k ≤ N) :
    (∑ j : Fin c, u (Fin.castLE (hck.trans hkN) j)) ≤
      ∑ j : Fin k, u (Fin.castLE hkN j) := by
  classical
  let T : Finset (Fin k) :=
    (Finset.univ : Finset (Fin c)).image (Fin.castLE hck)
  have hT : (∑ j ∈ T, u (Fin.castLE hkN j)) =
      ∑ j : Fin c, u (Fin.castLE (hck.trans hkN) j) := by
    unfold T
    rw [Finset.sum_image]
    · rfl
    · exact fun a _ b _ hab => Fin.castLE_injective hck hab
  rw [← hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ T)
    (fun j _ _ => hu (Fin.castLE hkN j))

/-- Among subsets of size at most `k`, the first `k` indices have
maximum sum for nonnegative antitone scores. -/
theorem antitone_sum_subset_le_prefix {N : ℕ}
    (u : Fin N → ℝ) (hu : Antitone u) (hnonneg : ∀ i, 0 ≤ u i)
    (S : Finset (Fin N)) {k : ℕ} (hkN : k ≤ N)
    (hcard : S.card ≤ k) :
    (∑ x ∈ S, u x) ≤
      ∑ j : Fin k, u (Fin.castLE hkN j) := by
  exact (antitone_sum_subset_le_initial u hu S).trans
    (nonneg_initial_sum_mono u hnonneg hcard hkN)

end FairDivision
