import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTFlatKindRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericDatum
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskFlatDataBuilder
import Lax109476Proofs.RamPadSelector
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed three-block LP datum dispatch

This command selects a matrix entry, a right-hand-side entry, or zero
objective coefficient.  It is independent of the padded LP dimensions
except for one multiplication and two comparisons.  The matrix and RHS
entry producers are supplied as uniform costed commands in the theorem.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTFlatDatumBranchRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def L (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q

/-- The common state after flat-block classification. -/
def Classified (q : SpernerQPPaddedKKTQuery)
    (i : Fin (L q)) (σ : Env) : Prop :=
  SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
    σ.vars "fe.rows" = R q ∧ σ.vars "fe.split" = S q ∧
    σ.vars "build.i" = i.val ∧ σ.vars "build.count" = L q ∧
    σ.vars "select.matrixCount" = R q * S q ∧
    σ.vars "select.kind" =
      SpernerQPPaddedKKTFlatKindRAM.kind (R q) (S q) i.val ∧
    σ.vars "select.blockLocal" =
      SpernerQPPaddedKKTFlatKindRAM.blockLocal (R q) (S q) i.val

def selectFlatDatum (matrixEntry rhsEntry : Com) : Com :=
  .seq SpernerQPPaddedKKTFlatKindRAM.classifyFlatData
    (.ite (.eq (.var "select.kind") (.lit 0)) matrixEntry
      (.ite (.eq (.var "select.kind") (.lit 1)) rhsEntry
        (Lax109476Proofs.RamPadSelector.constantFraction 0)))

private theorem classify_masked_spec (q : SpernerQPPaddedKKTQuery)
    (B : ℕ) (i : Fin (L q))
    (hB : 2 < B) (hLB : L q < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        σ.vars "fe.rows" = R q ∧ σ.vars "fe.split" = S q ∧
        σ.vars "build.i" = i.val ∧ σ.vars "build.count" = L q)
      SpernerQPPaddedKKTFlatKindRAM.classifyFlatData
      (fun _ τ => Classified q i τ) 22 := by
  intro σ ⟨⟨hq, hmask⟩, hR, hS, hi, hcount⟩
  have hiB : i.val < B := i.isLt.trans hLB
  have hCountB : R q * S q + R q + S q < B := hLB
  have hRB : R q < B := by omega
  have hSB : S q < B := by omega
  have hmulB : R q * S q < B := by omega
  have hsumB : R q * S q + R q < B := by omega
  have hlocalB :
      SpernerQPPaddedKKTFlatKindRAM.blockLocal (R q) (S q) i.val < B := by
    unfold SpernerQPPaddedKKTFlatKindRAM.blockLocal
    split_ifs <;> omega
  have hraw : ∃ τ : Env,
      Run B SpernerQPPaddedKKTFlatKindRAM.classifyFlatData σ τ 22 ∧
      τ.vars "select.matrixCount" = R q * S q ∧
      τ.vars "select.kind" =
        SpernerQPPaddedKKTFlatKindRAM.kind (R q) (S q) i.val ∧
      τ.vars "select.blockLocal" =
        SpernerQPPaddedKKTFlatKindRAM.blockLocal (R q) (S q) i.val ∧
      τ.vars "fe.rows" = R q ∧ τ.vars "fe.split" = S q ∧
      τ.vars "build.i" = i.val ∧ τ.vars "build.count" = L q := by
    unfold SpernerQPPaddedKKTFlatKindRAM.classifyFlatData
    run_vcg
    all_goals simp [Env.setVar, Bop.apply_mul, Bop.apply_add,
      Bop.apply_sub, hR, hS, hi, hcount] at *
    all_goals simp_all [SpernerQPPaddedKKTFlatKindRAM.kind,
      SpernerQPPaddedKKTFlatKindRAM.blockLocal]
    all_goals first | omega | (split_ifs at * <;> omega)
  obtain ⟨τ, hr, hmatrix, hkind, hlocal, hRτ, hSτ,
      hiτ, hcountτ⟩ := hraw
  have hqτ : q.Represented τ :=
    q.represented_frame hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;>
          decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  have hmaskτ :
      SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ := by
    calc
      τ.arrs "fe.mask" = σ.arrs "fe.mask" := hr.frame_arr _ (by decide)
      _ = _ := hmask
  exact ⟨τ, hr, ⟨hqτ, hmaskτ⟩, hRτ, hSτ, hiτ,
    hcountτ, hmatrix, hkind, hlocal⟩

/-- The only remaining obligations are the two entry-producing Specs.
Their postconditions use the exact flat numeric datum, so this composition
cannot conceal a matrix-orientation or RHS-sign assumption. -/
theorem selectFlatDatum_spec
    (q : SpernerQPPaddedKKTQuery) (B Cmat Crhs : ℕ)
    (matrixEntry rhsEntry : Com)
    (hB : 2 < B) (hLB : L q < B)
    (hmat : ∀ i : Fin (L q),
      SpernerQPPaddedKKTFlatKindRAM.kind (R q) (S q) i.val = 0 →
      Spec B (Classified q i) matrixEntry
        (fun _ τ => FractionOutput (q.numericDatum i.val) τ) Cmat)
    (hrhs : ∀ i : Fin (L q),
      SpernerQPPaddedKKTFlatKindRAM.kind (R q) (S q) i.val = 1 →
      Spec B (Classified q i) rhsEntry
        (fun _ τ => FractionOutput (q.numericDatum i.val) τ) Crhs) :
    ∀ i : Fin (L q),
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        σ.vars "fe.rows" = R q ∧ σ.vars "fe.split" = S q ∧
        σ.vars "build.i" = i.val ∧ σ.vars "build.count" = L q)
      (selectFlatDatum matrixEntry rhsEntry)
      (fun _ τ => FractionOutput (q.numericDatum i.val) τ)
      (54 + max Cmat (max Crhs 6)) := by
  intro i σ hσ
  obtain ⟨υ, hr₁, hυ⟩ :=
    (classify_masked_spec q B i hB hLB) σ hσ
  let k := SpernerQPPaddedKKTFlatKindRAM.kind (R q) (S q) i.val
  have hkB : k < B := by
    unfold k SpernerQPPaddedKKTFlatKindRAM.kind
    split_ifs <;> omega
  have he : (Expr.var "select.kind").evalB B υ = some k := by
    simpa only [hυ.2.2.2.2.2.2.1] using
      (evalB_var (B := B) (σ := υ) (x := "select.kind")
        (by rw [hυ.2.2.2.2.2.2.1]; exact hkB))
  have hz : (Expr.lit 0).evalB B υ = some 0 := evalB_lit (by omega)
  have ho : (Expr.lit 1).evalB B υ = some 1 := evalB_lit (by omega)
  have hCmat : Cmat ≤ max Cmat (max Crhs 6) := le_max_left _ _
  have hCrhs : Crhs ≤ max Cmat (max Crhs 6) :=
    (le_max_left Crhs 6).trans (le_max_right Cmat (max Crhs 6))
  have hCzero : 6 ≤ max Cmat (max Crhs 6) :=
    (le_max_right Crhs 6).trans (le_max_right Cmat (max Crhs 6))
  by_cases hk0 : k = 0
  · obtain ⟨τ, hr₂, hout⟩ := (hmat i hk0) υ hυ
    have hc : (Cond.eq (.var "select.kind") (.lit 0)).evalB B υ =
        some true := by simpa [hk0] using evalB_condEq he hz
    refine ⟨τ, ?_, hout⟩
    have hr := hr₁.seq
      (Run.ite_true
        (d := .ite (.eq (.var "select.kind") (.lit 1)) rhsEntry
          (Lax109476Proofs.RamPadSelector.constantFraction 0)) hc hr₂)
    simpa only [selectFlatDatum] using
      hr.mono (K' := 54 + max Cmat (max Crhs 6)) (by simp only [Cond.size, Expr.size]; omega)
  · have hc0 : (Cond.eq (.var "select.kind") (.lit 0)).evalB B υ =
        some false := by simpa [hk0] using evalB_condEq he hz
    by_cases hk1 : k = 1
    · obtain ⟨τ, hr₂, hout⟩ := (hrhs i hk1) υ hυ
      have hc1 : (Cond.eq (.var "select.kind") (.lit 1)).evalB B υ =
          some true := by simpa [hk1] using evalB_condEq he ho
      refine ⟨τ, ?_, hout⟩
      have hr := hr₁.seq
        (Run.ite_false (c := matrixEntry) hc0
          (Run.ite_true
            (d := Lax109476Proofs.RamPadSelector.constantFraction 0) hc1 hr₂))
      simpa only [selectFlatDatum] using
        hr.mono (K' := 54 + max Cmat (max Crhs 6)) (by simp only [Cond.size, Expr.size]; omega)
    · have hk2 : k = 2 := by
        have hle : k ≤ 2 := by
          dsimp only [k, SpernerQPPaddedKKTFlatKindRAM.kind]
          split_ifs <;> omega
        omega
      have hc1 : (Cond.eq (.var "select.kind") (.lit 1)).evalB B υ =
          some false := by simpa [hk1] using evalB_condEq he ho
      obtain ⟨τ, hr₂, hout⟩ :=
        (Lax109476Proofs.RamPadSelector.constantFraction_spec
          B 0 (by omega) (by omega)) υ True.intro
      have houtsideMatrix : ¬i.val < R q * S q := by
        intro h
        have : k = 0 := by
          simp [k, SpernerQPPaddedKKTFlatKindRAM.kind, h]
        omega
      have houtsideRhs : ¬i.val < R q * S q + R q := by
        intro h
        have : k = 1 := by
          simp [k, SpernerQPPaddedKKTFlatKindRAM.kind,
            houtsideMatrix, h]
        omega
      have hobjective : q.numericDatum i.val = 0 := by
        change (if i.val < R q * S q then
            q.matrixNumeric (i.val / S q) (i.val % S q)
          else if i.val < R q * S q + R q then
            q.rhsNumeric (i.val - R q * S q)
          else 0) = 0
        rw [if_neg houtsideMatrix, if_neg houtsideRhs]
      refine ⟨τ, ?_, ?_⟩
      · have hr := hr₁.seq
          (Run.ite_false (c := matrixEntry) hc0
            (Run.ite_false (c := rhsEntry) hc1 hr₂))
        simpa only [selectFlatDatum] using
          hr.mono (K' := 54 + max Cmat (max Crhs 6)) (by simp only [Cond.size, Expr.size]; omega)
      · simpa only [Nat.cast_zero, hobjective] using hout

end FairDivision.FE.SpernerQPPaddedKKTFlatDatumBranchRAM
