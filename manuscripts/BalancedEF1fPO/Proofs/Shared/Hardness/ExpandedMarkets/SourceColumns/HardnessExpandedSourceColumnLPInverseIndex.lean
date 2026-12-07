import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPIndex
import Mathlib.Tactic

/-!
# Inverse physical indices for the source-column LP

Each numeric row/variable range of the fixed array writer is identified
with one constructor of the exact rational source-column program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

/-- The first `2n` rows are column quotas. -/
theorem rowEquiv_symm_column {n : ℕ}
    (r : Fin (Fintype.card (Constraint n)))
    (hr : r.val < n * 2) :
    (rowEquiv n).symm r =
      .inl (.inl
        ((⟨r.val / 2,
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 hr⟩ : Fin n),
         (⟨r.val % 2,
            Nat.mod_lt _ (by decide : 0 < 2)⟩ : Fin 2))) := by
  let g : Fin n :=
    ⟨r.val / 2,
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 hr⟩
  let t : Fin 2 :=
    ⟨r.val % 2, Nat.mod_lt _ (by decide : 0 < 2)⟩
  have hforward :
      (rowEquiv n) (.inl (.inl (g, t))) = r := by
    apply Fin.ext
    rw [columnRow_index]
    dsimp [g, t]
    simpa only [Nat.mul_comm 2] using Nat.div_add_mod r.val 2
  calc
    (rowEquiv n).symm r =
        (rowEquiv n).symm
          ((rowEquiv n) (.inl (.inl (g, t)))) := by
      rw [hforward]
    _ = .inl (.inl (g, t)) := by simp

/-- The next `2n²` rows restrict source entries. -/
theorem rowEquiv_symm_entry {n : ℕ}
    (hn : 0 < n)
    (r : Fin (Fintype.card (Constraint n)))
    (hlo : n * 2 ≤ r.val)
    (hhi : r.val < n * 2 + (n * n) * 2) :
    let off := r.val - n * 2
    let entry := off / 2
    (rowEquiv n).symm r =
      .inl (.inr
        (((⟨entry / n, by
            have he : entry < n * n := by omega
            exact (Nat.div_lt_iff_lt_mul hn).2 he⟩ : Fin n),
          (⟨entry % n, Nat.mod_lt _ hn⟩ : Fin n)),
         (⟨off % 2,
            Nat.mod_lt _ (by decide : 0 < 2)⟩ : Fin 2))) := by
  dsimp only
  let off := r.val - n * 2
  let entry := off / 2
  have he : entry < n * n := by
    dsimp [entry, off]
    omega
  let i : Fin n :=
    ⟨entry / n, (Nat.div_lt_iff_lt_mul hn).2 he⟩
  let g : Fin n := ⟨entry % n, Nat.mod_lt _ hn⟩
  let t : Fin 2 :=
    ⟨off % 2, Nat.mod_lt _ (by decide : 0 < 2)⟩
  have hforward :
      (rowEquiv n) (.inl (.inr ((i, g), t))) = r := by
    apply Fin.ext
    rw [entryRow_index]
    dsimp [i, g, t, entry, off]
    have hentry : (r.val - n * 2) / 2 / n * n + (r.val - n * 2) / 2 % n =
        (r.val - n * 2) / 2 := by
      simpa only [Nat.mul_comm n] using Nat.div_add_mod ((r.val - n * 2) / 2) n
    rw [hentry]
    have hoff := Nat.div_add_mod (r.val - n * 2) 2
    omega
  calc
    (rowEquiv n).symm r =
        (rowEquiv n).symm
          ((rowEquiv n) (.inl (.inr ((i, g), t)))) := by
      rw [hforward]
    _ = .inl (.inr ((i, g), t)) := by simp

/-- The next `2n` rows are row-surplus and expenditure caps. -/
theorem rowEquiv_symm_buyer {n : ℕ}
    (r : Fin (Fintype.card (Constraint n)))
    (hlo : n * 2 + (n * n) * 2 ≤ r.val)
    (hhi : r.val < n * 2 + (n * n) * 2 + n * 2) :
    let off := r.val - (n * 2 + (n * n) * 2)
    (rowEquiv n).symm r =
      .inr (.inl
        ((⟨off / 2, by
            exact (Nat.div_lt_iff_lt_mul
              (by decide : 0 < 2)).2 (by omega)⟩ : Fin n),
         (⟨off % 2,
            Nat.mod_lt _ (by decide : 0 < 2)⟩ : Fin 2))) := by
  dsimp only
  let off := r.val - (n * 2 + (n * n) * 2)
  have hi : off < n * 2 := by dsimp [off]; omega
  let i : Fin n :=
    ⟨off / 2,
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 hi⟩
  let t : Fin 2 :=
    ⟨off % 2, Nat.mod_lt _ (by decide : 0 < 2)⟩
  have hforward :
      (rowEquiv n) (.inr (.inl (i, t))) = r := by
    apply Fin.ext
    rw [buyerRow_index]
    dsimp [i, t, off]
    have hoff := Nat.div_add_mod
      (r.val - (n * 2 + (n * n) * 2)) 2
    omega
  calc
    (rowEquiv n).symm r =
        (rowEquiv n).symm
          ((rowEquiv n) (.inr (.inl (i, t)))) := by
      rw [hforward]
    _ = .inr (.inl (i, t)) := by simp

/-- The final row is the total surplus cap. -/
theorem rowEquiv_symm_budget {n : ℕ}
    (r : Fin (Fintype.card (Constraint n)))
    (hlo : n * 2 + (n * n) * 2 + n * 2 ≤ r.val) :
    (rowEquiv n).symm r = .inr (.inr ()) := by
  have htop :
      r.val = n * 2 + (n * n) * 2 + n * 2 := by
    have ht := r.isLt.trans_le (row_card n).le
    omega
  have hforward :
      (rowEquiv n) (.inr (.inr ())) = r := by
    apply Fin.ext
    rw [budgetRow_index]
    exact htop.symm
  calc
    (rowEquiv n).symm r =
        (rowEquiv n).symm
          ((rowEquiv n) (.inr (.inr ()))) := by
      rw [hforward]
    _ = .inr (.inr ()) := by simp

/-- The first `n²` variables are completed matrix entries. -/
theorem varEquiv_symm_entry {n : ℕ}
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
    rw [entryVar_index]
    dsimp [i, g]
    simpa only [Nat.mul_comm n] using Nat.div_add_mod v.val n
  calc
    (varEquiv n).symm v =
        (varEquiv n).symm
          ((varEquiv n) (.inl (i, g))) := by
      rw [hforward]
    _ = .inl (i, g) := by simp

/-- The final `n` variables are row-surplus slacks. -/
theorem varEquiv_symm_surplus {n : ℕ}
    (v : Fin (Fintype.card (Variable n)))
    (hlo : n * n ≤ v.val) :
    (varEquiv n).symm v =
      .inr (⟨v.val - n * n, by
        have ht := v.isLt.trans_le (var_card n).le
        omega⟩ : Fin n) := by
  let i : Fin n := ⟨v.val - n * n, by
    have ht := v.isLt.trans_le (var_card n).le
    omega⟩
  have hforward : (varEquiv n) (.inr i) = v := by
    apply Fin.ext
    rw [surplusVar_index]
    dsimp [i]
    omega
  calc
    (varEquiv n).symm v =
        (varEquiv n).symm
          ((varEquiv n) (.inr i)) := by
      rw [hforward]
    _ = .inr i := by simp

end SourceColumnLP
end FairDivision.FE.Hardness
