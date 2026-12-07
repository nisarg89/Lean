import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCategoryCellStoreRAM
import Mathlib.Tactic

/-!
# Counted expanded-market category array producer

The fixed cell program scans every physical agent-item pair in row-major
order. Its loop invariant is the exact prefix of the semantic category
array. The complete result is a represented natural array ready for the
public rational-entry writer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedCategoryArrayLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open ExpandedCategoryCellStoreRAM

/-- Preallocated source-tag array is filled in physical row-major order. -/
def buildCategoryArray : Com :=
  .seq (.assign "copy.i" (.lit 0))
    (.while (.lt (.var "copy.i") (.var "copy.count"))
      storeNextCategory)

/-- The loop invariant records the semantic prefix and the fixed
population-size parameters used by the cell classifier. -/
def Invariant
    (n k T d Q : ℕ) (hT : 0 < T)
    (sourceTag : Fin n → Fin n → ℕ)
    (O : List ℕ) (σ : Env) : Prop :=
  let A := expandedAgentCount n k T
  let N := A * (A * Q)
  let target := expandedNumericPhysicalCategoryList (n := n)
    (k := k) (T := T) (d := d) (Q := Q)
    hT (sourceTagArrayWords sourceTag)
  σ.arrs "source.tags" = sourceTagArrayWords sourceTag ∧
  σ.arrs "copy.tags" =
    categoryPrefixArray target (σ.vars "copy.i") ∧
  σ.vars "copy.n" = n ∧
  σ.vars "copy.k" = k ∧
  σ.vars "copy.T" = T ∧
  σ.vars "copy.Q" = Q ∧
  σ.vars "table.cols" = A * Q ∧
  σ.vars "copy.originals" = n * k ∧
  σ.vars "copy.twice" = 2 * (n * k) ∧
  σ.vars "copy.goodLimit" =
    n * k + universalGoodCount n k d ∧
  σ.vars "copy.interpLen" = 2 * T - 1 ∧
  σ.vars "copy.count" = N ∧
  σ.vars "copy.i" ≤ N ∧
  σ.out = O

/-- Every physical copied-market category is written in a single
counted scan. The operation count is linear in the number of cells. -/
theorem buildCategoryArray_spec
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (B : ℕ)
    (hAB : expandedAgentCount n k T < B)
    (hMB : expandedAgentCount n k T * Q < B)
    (hNB : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B)
    (hQB : Q < B)
    (hnB : n < B) (hkB : k < B)
    (hTB : T < B) (hcountB : n * n < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hgoodLimitB :
      n * k + universalGoodCount n k d < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hthreeB : 2 < B) :
    let A := expandedAgentCount n k T
    let N := A * (A * Q)
    let target := expandedNumericPhysicalCategoryList (n := n)
      (k := k) (T := T) (d := d) (Q := Q)
      hT (sourceTagArrayWords sourceTag)
    Spec B
      (fun σ =>
        σ.arrs "source.tags" = sourceTagArrayWords sourceTag ∧
        σ.arrs "copy.tags" = List.replicate N 0 ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.Q" = Q ∧
        σ.vars "table.cols" = A * Q ∧
        σ.vars "copy.originals" = n * k ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.goodLimit" =
          n * k + universalGoodCount n k d ∧
        σ.vars "copy.interpLen" = 2 * T - 1 ∧
        σ.vars "copy.count" = N)
      buildCategoryArray
      (fun σ τ =>
        τ.arrs "source.tags" = sourceTagArrayWords sourceTag ∧
        τ.arrs "copy.tags" = target ∧
        τ.vars "copy.i" = N ∧
        τ.out = σ.out)
      (89 * N + 6) := by
  dsimp
  intro σ ⟨hsource, htags, hnreg, hkreg,
    hTreg, hQreg, hcols, horiginals,
    htwice, hgoodLimit, hinterpLen, hcount⟩
  let A := expandedAgentCount n k T
  let N := A * (A * Q)
  let target := expandedNumericPhysicalCategoryList (n := n)
    (k := k) (T := T) (d := d) (Q := Q)
    hT (sourceTagArrayWords sourceTag)
  let I := Invariant n k T d Q hT sourceTag σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "copy.i" < N)
      storeNextCategory
      (fun ρ τ => I τ ∧
        τ.vars "copy.i" = ρ.vars "copy.i" + 1)
      85 := by
    intro ρ ⟨hI, hlt⟩
    rcases hI with ⟨hsrc, hprefix, hn, hk0,
      hT0, hQ0, hcols0, horiginals0,
      htwice0, hgoodLimit0, hinterpLen0,
      hcount0, hle, hout0⟩
    obtain ⟨τ, hr, hsrcτ, hprefixτ, hiτ,
      houtτ⟩ :=
      (storeNextCategory_spec hT hk hQ sourceTag htag
        B (ρ.vars "copy.i") hAB hMB hNB hQB
        hnB hkB hTB hcountB horiginalsB
        htwiceB hgoodLimitB hinterpLenB
        hthreeB hlt)
        ρ ⟨hsrc, hprefix, hn, hk0, hT0,
          hQ0, rfl, hcols0, horiginals0,
          htwice0, hgoodLimit0, hinterpLen0⟩
    refine ⟨τ, hr, ?_, hiτ⟩
    refine ⟨hsrcτ, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hiτ] using hprefixτ
    · rw [hr.frame_var "copy.n" (by decide)]
      exact hn
    · rw [hr.frame_var "copy.k" (by decide)]
      exact hk0
    · rw [hr.frame_var "copy.T" (by decide)]
      exact hT0
    · rw [hr.frame_var "copy.Q" (by decide)]
      exact hQ0
    · rw [hr.frame_var "table.cols" (by decide)]
      exact hcols0
    · rw [hr.frame_var "copy.originals" (by decide)]
      exact horiginals0
    · rw [hr.frame_var "copy.twice" (by decide)]
      exact htwice0
    · rw [hr.frame_var "copy.goodLimit" (by decide)]
      exact hgoodLimit0
    · rw [hr.frame_var "copy.interpLen" (by decide)]
      exact hinterpLen0
    · rw [hr.frame_var "copy.count" (by decide)]
      exact hcount0
    · rw [hiτ]; exact hlt
    · exact houtτ.trans hout0
  have hle : ∀ ρ, I ρ → ρ.vars "copy.i" ≤ N := by
    intro ρ h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, hle0, _⟩
    exact hle0
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "copy.count" = N := by
    intro ρ h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _,
      _, hcount0, _, _⟩
    exact hcount0
  have hloop := Spec.forRangeZero
    "copy.i" "copy.count" I N 85 hNB
    hle hlimit hstep
  have hpre : I (σ.setVar "copy.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hsource
    · change σ.arrs "copy.tags" = categoryPrefixArray target 0
      rw [categoryPrefixArray_zero]
      simpa only [target, expandedNumericPhysicalCategoryList_length] using htags
    · simpa using hnreg
    · simpa using hkreg
    · simpa using hTreg
    · simpa using hQreg
    · simpa using hcols
    · simpa using horiginals
    · simpa using htwice
    · simpa using hgoodLimit
    · simpa using hinterpLen
    · simpa using hcount
    · simp
    · rfl
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  rcases hIτ with ⟨hsrcτ, hprefixτ, _, _, _, _, _, _,
    _, _, _, _, _, houtτ⟩
  refine ⟨τ, ?_, hsrcτ, ?_, hidxτ, ?_⟩
  · simpa [buildCategoryArray] using hr
  · have hlen : target.length = N := by
      exact expandedNumericPhysicalCategoryList_length
        hT (sourceTagArrayWords sourceTag)
    rw [hidxτ] at hprefixτ
    exact hprefixτ.trans (by simpa only [hlen] using categoryPrefixArray_full target)
  · exact houtτ

end ExpandedCategoryArrayLoopRAM
end FairDivision.FE.Hardness
