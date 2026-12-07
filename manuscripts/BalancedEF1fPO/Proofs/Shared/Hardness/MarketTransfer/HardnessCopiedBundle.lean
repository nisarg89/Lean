import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedSwap

/-!
# Copied bundles as finite sets

This makes the one-item exchange estimate in the manuscript literal: after
removing one owned copy, the remaining bundle has `Q-1` items, each with
source value at most one. Adding one other copy therefore leaves source
value at most `Q`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The labeled copies owned by an agent. -/
def copiedBundle {A Q : ℕ} (B : ReplicatedAssignment A Q)
    (i : Fin A) : Finset (Fin A × Fin Q) :=
  Finset.univ.filter (fun gc => B gc = i)

/-- An exact copied quota is the cardinality of the labeled bundle. -/
theorem copiedBundle_card {A Q : ℕ}
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (i : Fin A) : (copiedBundle B i).card = Q := by
  classical
  have hcount :
      (∑ gc : Fin A × Fin Q, if B gc = i then (1 : ℕ) else 0) =
        (copiedBundle B i).card := by
    simpa [copiedBundle] using
      (Finset.sum_boole (fun gc : Fin A × Fin Q => B gc = i) Finset.univ :
        (∑ gc : Fin A × Fin Q, if B gc = i then (1 : ℕ) else 0) =
          (Finset.univ.filter (fun gc => B gc = i)).card)
  rw [← hcount, Fintype.sum_prod_type]
  exact hquota i

/-- Copied utility is the sum of singleton values over labeled items in the
bundle, rather than over type counts. -/
theorem replicatedValue_eq_copiedBundle_sum {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (i j : Fin A) :
    replicatedValue w B i j =
      ∑ gc ∈ copiedBundle B j, w i gc.1 := by
  classical
  calc
    replicatedValue w B i j =
        ∑ g : Fin A, ∑ c : Fin Q,
          if B (g, c) = j then w i g else 0 := by
      unfold replicatedValue copyCount
      apply Finset.sum_congr rfl
      intro g _
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> simp
    _ = ∑ gc : Fin A × Fin Q,
          if B gc = j then w i gc.1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ gc ∈ copiedBundle B j, w i gc.1 := by
      simp [copiedBundle, Finset.sum_filter]

/-- An exact-quota copied bundle still has source value at most `Q` after
replacing any owned item by any other item type. -/
theorem postSwap_sourceValue_le_quota {A Q : ℕ}
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (i : Fin A) (h g : Fin A × Fin Q) (hown : B h = i) :
    replicatedValue w B i i - w i h.1 + w i g.1 ≤ Q := by
  classical
  let S := copiedBundle B i
  have hh : h ∈ S := by simp [S, copiedBundle, hown]
  have hcard : (S.erase h).card + 1 = Q := by
    rw [Finset.card_erase_of_mem hh, copiedBundle_card B hquota i]
    have hQ : 0 < Q := by
      have : 0 < S.card := Finset.card_pos.mpr ⟨h, hh⟩
      simpa [S, copiedBundle_card B hquota i] using this
    omega
  have hupper : (∑ x ∈ S.erase h, w i x.1) ≤ (S.erase h).card := by
    calc
      (∑ x ∈ S.erase h, w i x.1) ≤
          ∑ x ∈ S.erase h, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro x _
            exact (hw i x.1).2
      _ = (S.erase h).card := by simp
  rw [replicatedValue_eq_copiedBundle_sum w B i i]
  have hsplit := Finset.sum_erase_add S (fun x => w i x.1) hh
  have hcardReal : ((S.erase h).card : ℝ) + 1 = Q := by
    exact_mod_cast hcard
  dsimp [S] at hsplit hupper hcardReal
  linarith [(hw i g.1).2]

/-- Replacing one owned item by another item type preserves nonnegative
source value, because every remaining singleton value is nonnegative. -/
theorem postSwap_sourceValue_nonneg {A Q : ℕ}
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q)
    (i j : Fin A) (h g : Fin A × Fin Q) (hg : B g = j) :
    0 ≤ replicatedValue w B i j - w i g.1 + w i h.1 := by
  classical
  let S := copiedBundle B j
  have hmem : g ∈ S := by simp [S, copiedBundle, hg]
  have hremain : 0 ≤ ∑ x ∈ S.erase g, w i x.1 := by
    exact Finset.sum_nonneg (fun x _ => (hw i x.1).1)
  have hsplit := Finset.sum_erase_add S (fun x => w i x.1) hmem
  rw [replicatedValue_eq_copiedBundle_sum w B i j]
  dsimp [S] at hremain hsplit
  linarith [(hw i h.1).1]

end FairDivision.FE.Hardness
