import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPIndex
import Mathlib.Tactic

/-!
# Inverse physical addresses for the correction LP

The fixed classifier decodes quota rows, local support/distance rows,
and the final distance budget by numeric range.  These inverse lemmas
identify those ranges with the typed row and variable constructors of
the exact rational solver program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

/-- The first `4n` rows are the four quota rows per index. -/
theorem rowEquiv_symm_quota {n : ℕ}
    (r : Fin (Fintype.card (Constraint n)))
    (hr : r.val < n * 4) :
    (rowEquiv n).symm r =
      .inl
        ((⟨r.val / 4,
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).2 hr⟩ : Fin n),
         (⟨r.val % 4,
            Nat.mod_lt _ (by decide : 0 < 4)⟩ : Fin 4)) := by
  let i : Fin n :=
    ⟨r.val / 4,
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).2 hr⟩
  let t : Fin 4 :=
    ⟨r.val % 4, Nat.mod_lt _ (by decide : 0 < 4)⟩
  have hforward : (rowEquiv n) (.inl (i, t)) = r := by
    apply Fin.ext
    rw [quotaRow_index]
    dsimp [i, t]
    simpa only [Nat.mul_comm] using Nat.div_add_mod r.val 4
  calc
    (rowEquiv n).symm r =
        (rowEquiv n).symm
          ((rowEquiv n) (.inl (i, t))) := by
      rw [hforward]
    _ = .inl (i, t) := by simp

/-- A local row is decoded into its source entry and one of its
three support/distance constraints. -/
theorem rowEquiv_symm_local {n : ℕ}
    (hn : 0 < n)
    (r : Fin (Fintype.card (Constraint n)))
    (hlo : n * 4 ≤ r.val)
    (hhi : r.val < n * 4 + (n * n) * 3) :
    let off := r.val - n * 4
    let entry := off / 3
    (rowEquiv n).symm r =
      .inr (.inl
        (((⟨entry / n, by
            have he : entry < n * n := by omega
            exact (Nat.div_lt_iff_lt_mul hn).2 he⟩ : Fin n),
          (⟨entry % n, Nat.mod_lt _ hn⟩ : Fin n)),
         (⟨off % 3,
            Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3))) := by
  dsimp only
  let off := r.val - n * 4
  let entry := off / 3
  have he : entry < n * n := by
    dsimp [entry, off]
    omega
  let i : Fin n :=
    ⟨entry / n, (Nat.div_lt_iff_lt_mul hn).2 he⟩
  let g : Fin n := ⟨entry % n, Nat.mod_lt _ hn⟩
  let t : Fin 3 :=
    ⟨off % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩
  have hforward :
      (rowEquiv n) (.inr (.inl ((i, g), t))) = r := by
    apply Fin.ext
    rw [localRow_index]
    dsimp [i, g, t, entry, off]
    have hentry : (r.val - n * 4) / 3 =
        ((r.val - n * 4) / 3 / n) * n +
          ((r.val - n * 4) / 3) % n := by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod _ n).symm
    have hoff : r.val - n * 4 =
        ((r.val - n * 4) / 3) * 3 +
          (r.val - n * 4) % 3 := by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod _ 3).symm
    omega
  calc
    (rowEquiv n).symm r =
        (rowEquiv n).symm
          ((rowEquiv n) (.inr (.inl ((i, g), t)))) := by
      rw [hforward]
    _ = .inr (.inl ((i, g), t)) := by simp

/-- The final row is the total distance budget. -/
theorem rowEquiv_symm_distance {n : ℕ}
    (r : Fin (Fintype.card (Constraint n)))
    (hlo : n * 4 + (n * n) * 3 ≤ r.val) :
    (rowEquiv n).symm r = .inr (.inr ()) := by
  have htop : r.val = n * 4 + (n * n) * 3 := by
    have ht : r.val < n * 4 + ((n * n) * 3 + 1) := by
      simpa only [row_card] using r.isLt
    omega
  have hforward :
      (rowEquiv n) (.inr (.inr ())) = r := by
    apply Fin.ext
    rw [distanceRow_index]
    exact htop.symm
  calc
    (rowEquiv n).symm r =
        (rowEquiv n).symm
          ((rowEquiv n) (.inr (.inr ()))) := by
      rw [hforward]
    _ = .inr (.inr ()) := by simp

/-- The first variable bank contains corrected matrix entries. -/
theorem varEquiv_symm_corrected {n : ℕ}
    (hn : 0 < n)
    (v : Fin (Fintype.card (Variable n)))
    (hv : v.val < n * n) :
    (varEquiv n).symm v =
      .inl
        ((⟨v.val / n,
            (Nat.div_lt_iff_lt_mul hn).2 hv⟩ : Fin n),
         (⟨v.val % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
  let i : Fin n :=
    ⟨v.val / n, (Nat.div_lt_iff_lt_mul hn).2 hv⟩
  let g : Fin n := ⟨v.val % n, Nat.mod_lt _ hn⟩
  have hforward : (varEquiv n) (.inl (i, g)) = v := by
    apply Fin.ext
    rw [correctedVar_index]
    dsimp [i, g]
    simpa only [Nat.mul_comm] using Nat.div_add_mod v.val n
  calc
    (varEquiv n).symm v =
        (varEquiv n).symm
          ((varEquiv n) (.inl (i, g))) := by
      rw [hforward]
    _ = .inl (i, g) := by simp

/-- The second variable bank contains absolute-distance slacks. -/
theorem varEquiv_symm_slack {n : ℕ}
    (hn : 0 < n)
    (v : Fin (Fintype.card (Variable n)))
    (hlo : n * n ≤ v.val) :
    let off := v.val - n * n
    (varEquiv n).symm v =
      .inr
        ((⟨off / n, by
            have ht : v.val < n * n + n * n := by
              simpa only [var_card] using v.isLt
            exact (Nat.div_lt_iff_lt_mul hn).2
              (by omega : off < n * n)⟩ : Fin n),
         (⟨off % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
  dsimp only
  let off := v.val - n * n
  have hoff : off < n * n := by
    have ht : v.val < n * n + n * n := by
      simpa only [var_card] using v.isLt
    dsimp [off]
    omega
  let i : Fin n :=
    ⟨off / n, (Nat.div_lt_iff_lt_mul hn).2 hoff⟩
  let g : Fin n := ⟨off % n, Nat.mod_lt _ hn⟩
  have hforward : (varEquiv n) (.inr (i, g)) = v := by
    apply Fin.ext
    rw [slackVar_index]
    dsimp [i, g, off]
    have hmod : (v.val - n * n) / n * n +
        (v.val - n * n) % n = v.val - n * n := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (v.val - n * n) n
    omega
  calc
    (varEquiv n).symm v =
        (varEquiv n).symm
          ((varEquiv n) (.inr (i, g))) := by
      rw [hforward]
    _ = .inr (i, g) := by simp

end SupportCorrectionLP
end FairDivision.FE.Hardness
