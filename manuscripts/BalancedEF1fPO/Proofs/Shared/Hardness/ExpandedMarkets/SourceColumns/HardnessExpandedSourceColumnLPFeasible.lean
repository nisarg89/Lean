import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDecode
import Mathlib.Tactic

/-!
# Feasibility of the source-column LP

The manuscript's allowed matching and explicit two-stage fill witness
feasibility.  The LP solver may select a different rational completion,
but every feasible primal obeys the same surplus and expenditure bounds.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax109476.LinearProgram
open FairDivision.Finite
open RationalPathMove
open RationalColumnFill

/-- Pack a semantic completed matrix and row-surplus vector into the
exact solver's finite coordinate order. -/
noncomputable def pack {n : ℕ}
    (F : Fin n → Fin n → ℚ)
    (r : Fin n → ℚ) :
    Fin (Fintype.card (Variable n)) → ℚ :=
  fun j => match (varEquiv n).symm j with
    | .inl (i, g) => F i g
    | .inr i => r i

theorem completed_pack {n : ℕ}
    (F : Fin n → Fin n → ℚ) (r : Fin n → ℚ)
    (i g : Fin n) :
    completed (pack F r) i g = F i g := by
  simp [completed, pack]

theorem surplus_pack {n : ℕ}
    (F : Fin n → Fin n → ℚ) (r : Fin n → ℚ)
    (i : Fin n) :
    surplus (pack F r) i = r i := by
  simp [surplus, pack]

/-- A semantic completion with the encoded budgets is a feasible
primal for the exact rational source-column LP. -/
theorem pack_feasible {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y F : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (hF : IsColumnStochasticRat F)
    (hSupport : SupportedOnRat
      (fun i g => allowed i g = true) F)
    (hmono : ∀ i g, Y i g ≤ F i g)
    (hbudget :
      (∑ i : Fin n, rowSurplusRat F i) ≤
        surplusBudget Y q)
    (hprice : ∀ i,
      (∑ g : Fin n, q g * F i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * selectedDeficit Y q) :
    PrimalFeasible (program allowed Y q M)
      (pack F (rowSurplusRat F)) := by
  constructor
  · intro j
    cases hv : (varEquiv n).symm j with
    | inl ig =>
        rcases ig with ⟨i, g⟩
        simpa [pack, hv] using hF.1 i g
    | inr i =>
        have hi : 0 ≤ rowSurplusRat F i := by
          unfold rowSurplusRat
          exact le_max_right _ _
        simpa [pack, hv] using hi
  · intro j
    obtain ⟨r, rfl⟩ := (rowEquiv n).surjective j
    rw [rowValue_program_eq_native]
    cases r with
    | inl r =>
        cases r with
        | inl gt =>
            rcases gt with ⟨g, t⟩
            fin_cases t
            · simpa [columnUpperRow, program, bound,
                completed_pack] using le_of_eq (hF.2 g)
            · have hg := hF.2 g
              simpa [columnLowerRow, program, bound,
                completed_pack, hg]
        | inr igt =>
            rcases igt with ⟨⟨i, g⟩, t⟩
            fin_cases t
            · have hi := hmono i g
              simpa [retainedEntryRow, program, bound,
                completed_pack] using neg_le_neg hi
            · by_cases ha : allowed i g = true
              · simp [supportRow, program, bound, ha]
              · have hzero : F i g = 0 := by
                  by_contra hne
                  exact ha (hSupport i g hne)
                simp [supportRow, program, bound,
                  completed_pack, ha, hzero]
    | inr r =>
        cases r with
        | inl it =>
            rcases it with ⟨i, t⟩
            fin_cases t
            · have hi :
                (∑ g : Fin n, F i g) -
                  rowSurplusRat F i ≤ 1 := by
                  have hmax :
                      (∑ g : Fin n, F i g) - 1 ≤
                        rowSurplusRat F i :=
                    le_max_left _ _
                  linarith
              simpa [rowSurplusRow, program, bound,
                completed_pack, surplus_pack] using hi
            · simpa [priceRow, program, bound,
                completed_pack] using hprice i
        | inr unit =>
            cases unit
            simpa [totalSurplusRow, program, bound,
              surplus_pack] using hbudget

/-- Under the manuscript's allowed-matching hypothesis, the exact
source-column LP has a rational feasible point. -/
theorem exists_feasible_of_matching {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (f : Fin n → Fin n) (M : ℚ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g)
    (hq0 : ∀ g, 0 ≤ q g)
    (hqM : ∀ g, q g ≤ M)
    (hM : 0 ≤ M) :
    ∃ z : Fin (Fintype.card (Variable n)) → ℚ,
      PrimalFeasible
        (program (sourceAllowedBool u q) Y q M) z := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun g : Fin n => q g ≠ 0)
  let F := fillSourceColumnsRat Y q f
  obtain ⟨hF, hFsupport, hmono,
    hsurplusReal, hpriceExact⟩ :=
    fillSourceColumnsRat_spec u q Y f
      hYnonneg hcol hSupport hfAllowed
  have hFbool : SupportedOnRat
      (fun i g => sourceAllowedBool u q i g = true) F := by
    intro i g hentry
    exact (sourceAllowedBool_iff u q i g).2
      (hFsupport i g hentry)
  have hdeficitCast :
      (selectedDeficit Y q : ℝ) =
        ∑ g ∈ S,
          columnShortfall
            (fun a h => (Y a h : ℝ)) g := by
    simp [selectedDeficit, S, Rat.cast_sum,
      columnShortfallRat_cast]
  have hbudgetCast :
      (surplusBudget Y q : ℝ) =
        (∑ i : Fin n,
          rowSurplus (fun a g => (Y a g : ℝ)) i) +
        (∑ g ∈ S,
          columnShortfall
            (fun a h => (Y a h : ℝ)) g) := by
    simp [surplusBudget, hdeficitCast, Rat.cast_sum,
      rowSurplusRat_cast]
  have hsurplusRat :
      (∑ i : Fin n, rowSurplusRat F i) ≤
        surplusBudget Y q := by
    have hr :
        ((∑ i : Fin n, rowSurplusRat F i : ℚ) : ℝ) ≤
          (surplusBudget Y q : ℝ) := by
      simpa only [Rat.cast_sum, rowSurplusRat_cast,
        hbudgetCast] using hsurplusReal
    exact_mod_cast hr
  have hpriceRat : ∀ i,
      (∑ g : Fin n, q g * F i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * selectedDeficit Y q := by
    intro i
    have hselected := fillSelectedColumnsRat_price_le
      Y q S f M hcol hq0 hqM hM i
    have hfullReal :
        (∑ g : Fin n, (q g : ℝ) * (F i g : ℝ)) ≤
          (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
            (M : ℝ) *
              (∑ g ∈ S,
                columnShortfall
                  (fun a h => (Y a h : ℝ)) g) := by
      have hpriceCast := congrArg (fun v : ℚ => (v : ℝ))
        (hpriceExact i)
      simp only [Rat.cast_sum, Rat.cast_mul] at hpriceCast
      rw [hpriceCast]
      exact hselected
    have hr :
        ((∑ g : Fin n, q g * F i g : ℚ) : ℝ) ≤
          (((∑ g : Fin n, q g * Y i g) +
            M * selectedDeficit Y q : ℚ) : ℝ) := by
      simpa only [Rat.cast_sum, Rat.cast_mul,
        Rat.cast_add, hdeficitCast] using hfullReal
    exact_mod_cast hr
  exact ⟨pack F (rowSurplusRat F),
    pack_feasible (sourceAllowedBool u q) Y F q M
      hF hFbool hmono hsurplusRat hpriceRat⟩

end SourceColumnLP
end FairDivision.FE.Hardness
