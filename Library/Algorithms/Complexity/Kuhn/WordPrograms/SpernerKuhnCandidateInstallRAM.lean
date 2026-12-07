import Algorithms.Complexity.WordPrograms.HardnessGraphArrayCopyLoopRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellFieldReadRAM
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Installing a locally generated candidate for shared validation

The existing graph array-copy program is reused twice. Source geometric
arrays may therefore be kept in the separate neighbor bank until the
candidate has been generated in full. This module contains no new RAM or
Turing simulation theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnCandidateInstallRAM

open FairDivision.FE Hardness.GraphArrayCopyLoopRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame
open SpernerKuhnCellFieldReadRAM

def program : Com :=
  .seq (.assign "copy.count" (.add (.var "kuhn.dimension") (.lit 1)))
    (.seq (copyArray "neighbor.base" "kuhn.base")
      (.seq (.assign "copy.count" (.var "kuhn.dimension"))
        (copyArray "neighbor.perm" "kuhn.perm")))

/-- Both actual candidate arrays are copied; the inverse scratch array and
all tapes are preserved. The candidate need not pass geometric validation. -/
theorem program_spec {d q : ℕ} (f : KuhnCellFields d q) (B : ℕ)
    (hB : d + 2 ^ q.size + 2 ^ d.size + 8 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d ∧
      σ.arrs "neighbor.base" = baseValues f ∧ σ.arrs "neighbor.perm" = permValues f ∧
      (σ.arrs "kuhn.base").length = d + 1 ∧ (σ.arrs "kuhn.perm").length = d)
      program
      (fun σ τ => τ.arrs "kuhn.base" = baseValues f ∧ τ.arrs "kuhn.perm" = permValues f ∧
        τ.vars "kuhn.dimension" = d ∧ τ.inp = σ.inp ∧ τ.out = σ.out ∧
        (∀ a, a ≠ "kuhn.base" → a ≠ "kuhn.perm" → τ.arrs a = σ.arrs a))
      (12 * (d + 1) + 12 * d + 18) := by
  have hBaseLength : (baseValues f).length = d + 1 := by
    simp only [baseValues, List.length_ofFn]
  have hPermLength : (permValues f).length = d := by
    simp only [permValues, List.length_ofFn]
  have hdLe : d ≤ d + 2 ^ q.size + 2 ^ d.size :=
    (Nat.le_add_right d (2 ^ q.size)).trans
      (Nat.le_add_right (d + 2 ^ q.size) (2 ^ d.size))
  have hdOneB : d + 1 < B := calc
    d + 1 ≤ (d + 2 ^ q.size + 2 ^ d.size) + 1 := Nat.add_le_add_right hdLe 1
    _ ≤ (d + 2 ^ q.size + 2 ^ d.size) + 8 :=
      Nat.add_le_add_left (by decide : 1 ≤ 8) _
    _ < B := hB
  have hdB : d < B := (Nat.lt_succ_self d).trans hdOneB
  have hOneB : 1 < B := (Nat.le_add_left 1 d).trans_lt hdOneB
  have hBaseWord : 2 ^ q.size < B := calc
    2 ^ q.size ≤ d + 2 ^ q.size := Nat.le_add_left _ _
    _ ≤ d + 2 ^ q.size + 2 ^ d.size := Nat.le_add_right _ _
    _ ≤ d + 2 ^ q.size + 2 ^ d.size + 8 := Nat.le_add_right _ _
    _ < B := hB
  have hPermWord : 2 ^ d.size < B := calc
    2 ^ d.size ≤ d + 2 ^ q.size + 2 ^ d.size := Nat.le_add_left _ _
    _ ≤ d + 2 ^ q.size + 2 ^ d.size + 8 := Nat.le_add_right _ _
    _ < B := hB
  have hb := copyArray_spec "neighbor.base" "kuhn.base" (by decide)
    (baseValues f) B (by rw [hBaseLength]; exact hdOneB)
    (by intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact (f.base i).isLt.trans hBaseWord)
  have hp := copyArray_spec "neighbor.perm" "kuhn.perm" (by decide)
    (permValues f) B (by rw [hPermLength]; exact hdB)
    (by intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact (f.perm i).isLt.trans hPermWord)
  intro σ ⟨hd, hbase, hperm, hbaseRoom, hpermRoom⟩
  let ρ := σ.setVar "copy.count" (d + 1)
  have hDimension : (Expr.var "kuhn.dimension").evalB B σ = some d := by
    simpa only [hd] using
      (evalB_var (B := B) (σ := σ) (x := "kuhn.dimension")
        (by rw [hd]; exact hdB))
  have hCount : (Expr.add (.var "kuhn.dimension") (.lit 1)).evalB B σ =
      some (d + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hDimension (evalB_lit hOneB)
        (by simpa only [Bop.apply_add] using hdOneB))
  have hSetBase : Run B (.assign "copy.count"
      (.add (.var "kuhn.dimension") (.lit 1))) σ ρ 4 := Run.assign hCount
  obtain ⟨τ, hCopyBase, hBaseτ, _, _, _, _⟩ := hb ρ
    ⟨by simpa [ρ, hBaseLength] using hbaseRoom,
      by simpa [ρ] using hbase, by simp [ρ, hBaseLength]⟩
  have hdτ : τ.vars "kuhn.dimension" = d :=
    (hCopyBase.frame_var "kuhn.dimension" (by decide)).trans (by simpa [ρ] using hd)
  have hpermτ : τ.arrs "neighbor.perm" = permValues f :=
    (hCopyBase.frame_arr "neighbor.perm" (by decide)).trans (by simpa [ρ] using hperm)
  have hpermRoomτ : (τ.arrs "kuhn.perm").length = d := by
    rw [hCopyBase.frame_arr "kuhn.perm" (by decide)]
    simpa [ρ] using hpermRoom
  let υ := τ.setVar "copy.count" d
  have hDimensionτ : (Expr.var "kuhn.dimension").evalB B τ = some d := by
    simpa only [hdτ] using
      (evalB_var (B := B) (σ := τ) (x := "kuhn.dimension")
        (by rw [hdτ]; exact hdB))
  have hSetPerm : Run B (.assign "copy.count" (.var "kuhn.dimension")) τ υ 2 :=
    Run.assign hDimensionτ
  obtain ⟨θ, hCopyPerm, hPermθ, _, _, _, _⟩ := hp υ
    ⟨by simpa [υ, hPermLength] using hpermRoomτ,
      by simpa [υ] using hpermτ, by simp [υ, hPermLength]⟩
  have hall : Run B program σ θ
      (4 + (12 * (baseValues f).length + 6 +
        (2 + (12 * (permValues f).length + 6)))) :=
    hSetBase.seq (hCopyBase.seq (hSetPerm.seq hCopyPerm))
  refine ⟨θ, hall.mono (by rw [hBaseLength, hPermLength]; omega),
    ?_, hPermθ, ?_, ?_, ?_, ?_⟩
  · exact (hCopyPerm.frame_arr "kuhn.base" (by decide)).trans (by simpa [υ] using hBaseτ)
  · exact (hall.frame_var "kuhn.dimension" (by decide)).trans hd
  · exact hall.frame_inp (by decide)
  · exact hall.out_eq (by decide)
  · intro a hbase hperm
    exact hall.frame_arr a (by
      simp [program, copyArray, Hardness.GraphArrayCopyStepRAM.copyStep,
        Com.warrs, hbase, hperm])

end FairDivision.FE.SpernerKuhnCandidateInstallRAM
