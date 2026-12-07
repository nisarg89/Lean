import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedRowCellStoreRAM
import Mathlib.Tactic

/-!
# Counted physical row-index array producer

The fixed row program scans every copied-market cell and stores the
common-grid numerator of its agent row. This array is shared by the
public goods and chores bit writers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedRowArrayLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open ExpandedRowCellStoreRAM

/-- Initialize the scratch good index and scan all physical cells. -/
def buildRowArray : Com :=
  .seq (.assign "copy.good" (.lit 0))
    (.seq (.assign "copy.i" (.lit 0))
      (.while (.lt (.var "copy.i")
        (.var "copy.count"))
        storeNextRowIndex))

/-- Exact row-index prefix and fixed numeric inputs. -/
def Invariant
    (n k T Q : ℕ) (hT : 0 < T)
    (O : List ℕ) (σ : Env) : Prop :=
  let A := expandedAgentCount n k T
  let M := A * Q
  let N := A * M
  let target := expandedPhysicalRowIndexList
    (n := n) (k := k) (T := T) (Q := Q) hT
  σ.arrs "copy.rows" =
    categoryPrefixArray target (σ.vars "copy.i") ∧
  σ.vars "copy.n" = n ∧
  σ.vars "copy.k" = k ∧
  σ.vars "copy.T" = T ∧
  σ.vars "copy.Q" = Q ∧
  σ.vars "table.cols" = M ∧
  σ.vars "copy.originals" = n * k ∧
  σ.vars "copy.twice" = 2 * (n * k) ∧
  σ.vars "copy.interpLen" = 2 * T - 1 ∧
  σ.vars "copy.count" = N ∧
  σ.vars "copy.good" = 0 ∧
  σ.vars "copy.i" ≤ N ∧
  σ.out = O

/-- The represented row-index array is fully produced in a single
counted loop. -/
theorem buildRowArray_spec
    {n k T Q : ℕ} (hT : 0 < T)
    (B : ℕ)
    (hAB : expandedAgentCount n k T < B)
    (hMB : expandedAgentCount n k T * Q < B)
    (hNB : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B)
    (hQB : Q < B)
    (hnB : n < B) (hkB : k < B) (hTB : T < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hfourTB : 4 * T + 3 < B) :
    let A := expandedAgentCount n k T
    let M := A * Q
    let N := A * M
    let target := expandedPhysicalRowIndexList
      (n := n) (k := k) (T := T) (Q := Q) hT
    Spec B
      (fun σ =>
        σ.arrs "copy.rows" = List.replicate N 0 ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.Q" = Q ∧
        σ.vars "table.cols" = M ∧
        σ.vars "copy.originals" = n * k ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.interpLen" = 2 * T - 1 ∧
        σ.vars "copy.count" = N)
      buildRowArray
      (fun σ τ =>
        τ.arrs "copy.rows" = target ∧
        τ.vars "copy.i" = N ∧
        τ.out = σ.out)
      (61 * N + 8) := by
  dsimp
  intro σ ⟨hrows, hnreg, hkreg, hTreg,
    hQreg, hcols, horiginals,
    htwice, hinterpLen, hcount⟩
  let A := expandedAgentCount n k T
  let M := A * Q
  let N := A * M
  let target := expandedPhysicalRowIndexList
    (n := n) (k := k) (T := T) (Q := Q) hT
  let I := Invariant n k T Q hT σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "copy.i" < N)
      storeNextRowIndex
      (fun ρ τ => I τ ∧
        τ.vars "copy.i" = ρ.vars "copy.i" + 1)
      57 := by
    intro ρ ⟨hI, hlt⟩
    rcases hI with ⟨hprefix, hn0, hk0, hT0,
      hQ0, hcols0, horiginals0, htwice0,
      hinterpLen0, hcount0, hgood0,
      hle0, hout0⟩
    obtain ⟨τ, hr, hprefixτ, hiτ,
      houtτ⟩ :=
      (storeNextRowIndex_spec hT B
        (ρ.vars "copy.i") hAB hMB hNB hQB
        hnB hkB hTB horiginalsB htwiceB
        hinterpLenB hfourTB hlt)
        ρ ⟨hprefix, hn0, hk0, hT0,
          hQ0, rfl, hcols0, hgood0,
          horiginals0, htwice0, hinterpLen0⟩
    refine ⟨τ, hr, ?_, hiτ⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hiτ] using hprefixτ
    · rw [hr.frame_var "copy.n" (by decide)]
      exact hn0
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
    · rw [hr.frame_var "copy.interpLen" (by decide)]
      exact hinterpLen0
    · rw [hr.frame_var "copy.count" (by decide)]
      exact hcount0
    · rw [hr.frame_var "copy.good" (by decide)]
      exact hgood0
    · rw [hiτ]; exact hlt
    · exact houtτ.trans hout0
  have hle : ∀ ρ, I ρ → ρ.vars "copy.i" ≤ N := by
    intro ρ h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _,
      _, hle0, _⟩
    exact hle0
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "copy.count" = N := by
    intro ρ h
    rcases h with ⟨_, _, _, _, _, _, _, _, _,
      hcount0, _, _, _⟩
    exact hcount0
  have hloop := Spec.forRangeZero
    "copy.i" "copy.count" I N 57 hNB
    hle hlimit hstep
  let υ := σ.setVar "copy.good" 0
  have hgoodInit : Run B
      (.assign "copy.good" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit (by omega : 0 < B)))
  have hpre : I (υ.setVar "copy.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hlen : target.length = N :=
        expandedPhysicalRowIndexList_length hT
      change σ.arrs "copy.rows" = categoryPrefixArray target 0
      rw [categoryPrefixArray_zero, hlen]
      exact hrows
    · simpa [υ] using hnreg
    · simpa [υ] using hkreg
    · simpa [υ] using hTreg
    · simpa [υ] using hQreg
    · simpa [υ] using hcols
    · simpa [υ] using horiginals
    · simpa [υ] using htwice
    · simpa [υ] using hinterpLen
    · simpa [υ] using hcount
    · simp [υ]
    · simp
    · rfl
  obtain ⟨τ, hloopRun, hIτ, hidxτ⟩ := hloop υ hpre
  rcases hIτ with ⟨hprefixτ, _, _, _, _, _,
    _, _, _, _, _, _, houtτ⟩
  refine ⟨τ, ?_, ?_, hidxτ, ?_⟩
  · unfold buildRowArray
    apply (hgoodInit.seq hloopRun).mono
    change 2 + (61*N+6) ≤ 61*N+8
    omega
  · have hlen : target.length = N :=
      expandedPhysicalRowIndexList_length hT
    rw [hidxτ] at hprefixτ
    exact hprefixτ.trans (by simpa only [hlen] using categoryPrefixArray_full target)
  · exact houtτ

end ExpandedRowArrayLoopRAM
end FairDivision.FE.Hardness
