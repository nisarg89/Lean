import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDescriptor
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalBankPrefixCopyRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalBankSegmentCopyRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Lax109476Proofs.RamZeroArray
import Lax109476Proofs.RamFrame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Assemble the computed column-LP source bank

The retained matrix, prices, computed row caps, and computed budget
are copied into the exact bank order of the column LP descriptor.
Every copy is the shared bounded prefix or segment program; the
bank is initialized before its first coordinate is filled.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

attribute [local simp] Expr.size Expr.add_def

private def bankFields : List String :=
  ["fe.n", "fe.n2", "fe.bank.length"]

private def retainedSources (σ τ : Env) : Prop :=
  (∀ qs, Represents "fe.recovery.Y" qs τ ↔ Represents "fe.recovery.Y" qs σ) ∧
  (∀ qs, Represents "fe.recovery.q" qs τ ↔ Represents "fe.recovery.q" qs σ) ∧
  (∀ qs, Represents "fe.column.cap" qs τ ↔ Represents "fe.column.cap" qs σ) ∧
  (∀ qs, Represents "fe.column.budget.array" qs τ ↔ Represents "fe.column.budget.array" qs σ)

private theorem bankFields_iff (σ τ : Env) : FieldsAgree bankFields σ τ ↔
    τ.vars "fe.n" = σ.vars "fe.n" ∧ τ.vars "fe.n2" = σ.vars "fe.n2" ∧
      τ.vars "fe.bank.length" = σ.vars "fe.bank.length" := by
  simp [FieldsAgree, bankFields]

private theorem represents_setVar (a : String) (qs : List ℚ) (σ : Env) (x : String) (v : ℕ) :
    Represents a qs (σ.setVar x v) ↔ Represents a qs σ := Iff.rfl

private theorem spec_with_column_frame {B K : ℕ} {c : Com} {P : Env → Prop}
    {Q : Env → Env → Prop} (h : Spec B P c Q K)
    (hf : ∀ x ∈ bankFields, x ∉ c.wvars)
    (hY : ∀ s ∈ [".s", ".n", ".d"], "fe.recovery.Y" ++ s ∉ c.warrs)
    (hq : ∀ s ∈ [".s", ".n", ".d"], "fe.recovery.q" ++ s ∉ c.warrs)
    (hCap : ∀ s ∈ [".s", ".n", ".d"], "fe.column.cap" ++ s ∉ c.warrs)
    (hBudget : ∀ s ∈ [".s", ".n", ".d"], "fe.column.budget.array" ++ s ∉ c.warrs) :
    Spec B P c (fun σ τ => Q σ τ ∧ FieldsAgree bankFields σ τ ∧ retainedSources σ τ) K := by
  intro σ hσ
  obtain ⟨τ, hRun, hτ⟩ := h σ hσ
  have hRep (a : String) (ha : ∀ s ∈ [".s", ".n", ".d"], a ++ s ∉ c.warrs) (qs : List ℚ) :
      Represents a qs τ ↔ Represents a qs σ := by
    unfold Represents
    rw [hRun.frame_arr _ (ha ".s" (by simp)), hRun.frame_arr _ (ha ".n" (by simp)),
      hRun.frame_arr _ (ha ".d" (by simp))]
  exact ⟨τ, hRun, hτ, fun x hx => hRun.frame_var x (hf x hx),
    hRep _ hY, hRep _ hq, hRep _ hCap, hRep _ hBudget⟩

local macro "column_frame" : tactic => `(tactic|
  (intro a ha
   simp only [bankFields, List.mem_cons, List.not_mem_nil, or_false] at ha
   rcases ha with he | he | he <;> subst a <;> decide))

/-- Copy all four source-bank families in physical order. -/
def assembleColumnSourceBank : Com :=
  .seq (.assign "vec.n" (.var "fe.bank.length"))
    (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.pareto.bank")
      (.seq (.assign "vec.n" (.var "fe.n2"))
        (.seq (RationalBankPrefixCopy.copyPrefix "fe.recovery.Y" "fe.pareto.bank")
          (.seq (.assign "vec.n" (.var "fe.n"))
            (.seq (.assign "bank.offset" (.var "fe.n2"))
              (.seq (RationalBankSegmentCopy.copySegment "fe.recovery.q" "fe.pareto.bank")
                (.seq (.assign "bank.offset" (.add (.var "fe.n2") (.var "fe.n")))
                  (.seq (RationalBankSegmentCopy.copySegment "fe.column.cap" "fe.pareto.bank")
                    (.seq (.assign "vec.n" (.lit 1))
                      (.seq (.assign "bank.offset"
                        (.add (.add (.var "fe.n2") (.var "fe.n")) (.var "fe.n")))
                        (RationalBankSegmentCopy.copySegment
                          "fe.column.budget.array" "fe.pareto.bank")))))))))))

def columnBankAssemblyCost (n : ℕ) : ℕ :=
  2 + (33 * (n * n + n + n + 1) + 18) +
    2 + (38 * (n * n) + 6) +
    2 + 2 + (44 * n + 6) +
    4 + (44 * n + 6) + 2 + 6 + (44 * 1 + 6)

set_option maxHeartbeats 8000000 in
/-- The assembled array is exactly the descriptor's source bank. -/
theorem assembleColumnSourceBank_spec
    {n HY HQ HC HB : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (M : ℚ) (B : ℕ)
    (hB : 1 < B) (hLengthB : n * n + n + n + 1 < B)
    (hYB : HY < B) (hqB : HQ < B) (hCapB : HC < B) (hBudgetB : HB < B)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ)
    (hCap : ∀ i, Height (rowPriceCap Y q M i) HC)
    (hBudget : Height (surplusBudget Y q) HB) :
    Spec B
      (fun σ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        Represents "fe.recovery.q" (List.ofFn q) σ ∧
        Represents "fe.column.cap" (List.ofFn (rowPriceCap Y q M)) σ ∧
        Represents "fe.column.budget.array" [surplusBudget Y q] σ ∧
        (σ.arrs "fe.pareto.bank.s").length = n * n + n + n + 1 ∧
        (σ.arrs "fe.pareto.bank.n").length = n * n + n + n + 1 ∧
        (σ.arrs "fe.pareto.bank.d").length = n * n + n + n + 1 ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n ∧
        σ.vars "fe.bank.length" = n * n + n + n + 1)
      assembleColumnSourceBank
      (fun _ τ => Represents "fe.pareto.bank" (sourceBank Y q M) τ)
      (columnBankAssemblyCost n) := by
  have hZero' :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B (n * n + n + n + 1) "fe.pareto.bank" hLengthB hB)
  have hPrefix' :=
    (RationalBankPrefixCopy.copyPrefix_spec
      "fe.recovery.Y" "fe.pareto.bank"
      (fun t : Fin (n * n) =>
        let ig := finProdFinEquiv.symm t
        Y ig.1 ig.2)
      (n + n + 1) B HY hB (by omega) hYB
      (by
        intro t
        exact hY (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
  have hPrices' :=
    (RationalBankSegmentCopy.copySegment_spec
      "fe.recovery.q" "fe.pareto.bank" (RationalMatrixRows.flat Y)
      q (n + 1) B HQ hB (by simp [RationalMatrixRows.flat_length]; omega)
      hqB hq
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
  have hCaps' :=
    (RationalBankSegmentCopy.copySegment_spec
      "fe.column.cap" "fe.pareto.bank"
      (RationalMatrixRows.flat Y ++ List.ofFn q)
      (rowPriceCap Y q M) 1 B HC hB
      (by simp [RationalMatrixRows.flat_length]; omega)
      hCapB hCap
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
  have hBudgetCopy' :=
    (RationalBankSegmentCopy.copySegment_spec
      "fe.column.budget.array" "fe.pareto.bank"
      (RationalMatrixRows.flat Y ++ List.ofFn q ++ List.ofFn (rowPriceCap Y q M))
      (fun _ : Fin 1 => surplusBudget Y q) 0 B HB hB
      (by simp [RationalMatrixRows.flat_length]; omega)
      hBudgetB (by intro _; exact hBudget)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
  have hZero := spec_with_column_frame hZero'
    (by column_frame) (by column_frame) (by column_frame) (by column_frame) (by column_frame)
  have hPrefix := spec_with_column_frame hPrefix'
    (by column_frame) (by column_frame) (by column_frame) (by column_frame) (by column_frame)
  have hPrices := spec_with_column_frame hPrices'
    (by column_frame) (by column_frame) (by column_frame) (by column_frame) (by column_frame)
  have hCaps := spec_with_column_frame hCaps'
    (by column_frame) (by column_frame) (by column_frame) (by column_frame) (by column_frame)
  have hBudgetCopy := spec_with_column_frame hBudgetCopy'
    (by column_frame) (by column_frame) (by column_frame) (by column_frame) (by column_frame)
  intro σ ⟨hYσ, hqσ, hCapσ, hBudgetσ, hSσ, hNσ, hDσ, hnσ, hn2σ, hLengthσ⟩
  let σ₀ := σ.setVar "vec.n" (n * n + n + n + 1)
  have hLengthRun : Run B (.assign "vec.n" (.var "fe.bank.length")) σ σ₀ 2 := by
    simpa [σ₀, hLengthσ] using Run.assign
      (evalB_var (B := B) (σ := σ) (x := "fe.bank.length") (hLengthσ ▸ hLengthB))
  obtain ⟨α, hZeroRun, hZeroPost, hαFields, hαSources⟩ := hZero σ₀
    ⟨by simpa [σ₀] using hSσ, by simpa [σ₀] using hNσ, by simpa [σ₀] using hDσ, by simp [σ₀]⟩
  obtain ⟨hnα, hn2α, _⟩ := (bankFields_iff _ _).mp hαFields
  have hnα : α.vars "fe.n" = n := hnα.trans (by simpa [σ₀] using hnσ)
  have hn2α : α.vars "fe.n2" = n * n := hn2α.trans (by simpa [σ₀] using hn2σ)
  let α₀ := α.setVar "vec.n" (n * n)
  have hSquareRun : Run B (.assign "vec.n" (.var "fe.n2")) α α₀ 2 := by
    simpa [α₀, hn2α] using Run.assign
      (evalB_var (B := B) (σ := α) (x := "fe.n2") (by rw [hn2α]; omega))
  have hYα : Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) α :=
    (hαSources.1 _).2 (by simpa only [σ₀, represents_setVar] using hYσ)
  obtain ⟨β, hPrefixRun, hPrefixPost, hβFields, hβSources⟩ := hPrefix α₀
    ⟨by simpa only [α₀, represents_setVar, RationalMatrixRows.flat] using hYα,
      by simpa only [α₀, represents_setVar, Nat.add_assoc] using hZeroPost.1,
      by simp [α₀]⟩
  obtain ⟨hnβ, hn2β, _⟩ := (bankFields_iff _ _).mp hβFields
  have hnβ : β.vars "fe.n" = n := hnβ.trans (by simpa [α₀] using hnα)
  have hn2β : β.vars "fe.n2" = n * n := hn2β.trans (by simpa [α₀] using hn2α)
  let β₀ := β.setVar "vec.n" n
  have hCountRun : Run B (.assign "vec.n" (.var "fe.n")) β β₀ 2 := by
    simpa [β₀, hnβ] using Run.assign
      (evalB_var (B := B) (σ := β) (x := "fe.n") (by rw [hnβ]; omega))
  have hn2β₀ : β₀.vars "fe.n2" = n * n := by simpa [β₀] using hn2β
  let β₁ := β₀.setVar "bank.offset" (n * n)
  have hPriceOffset : Run B (.assign "bank.offset" (.var "fe.n2")) β₀ β₁ 2 := by
    simpa [β₁, hn2β₀] using Run.assign
      (evalB_var (B := B) (σ := β₀) (x := "fe.n2") (by rw [hn2β₀]; omega))
  have hqα : Represents "fe.recovery.q" (List.ofFn q) α :=
    (hαSources.2.1 _).2 (by simpa only [σ₀, represents_setVar] using hqσ)
  have hqβ : Represents "fe.recovery.q" (List.ofFn q) β :=
    (hβSources.2.1 _).2 (by simpa only [α₀, represents_setVar] using hqα)
  obtain ⟨γ, hPricesRun, hPricesPost, hγFields, hγSources⟩ := hPrices β₁
    ⟨by simpa only [β₀, β₁, represents_setVar] using hqβ,
      by simpa only [β₀, β₁, represents_setVar, RationalMatrixRows.flat, Nat.add_assoc]
        using hPrefixPost.2.1,
      by simp [β₀, β₁], by simp [β₁, RationalMatrixRows.flat_length]⟩
  obtain ⟨hnγ, hn2γ, _⟩ := (bankFields_iff _ _).mp hγFields
  have hnγ : γ.vars "fe.n" = n := hnγ.trans (by simpa [β₀, β₁] using hnβ)
  have hn2γ : γ.vars "fe.n2" = n * n := hn2γ.trans (by simpa [β₀, β₁] using hn2β)
  let γ₀ := γ.setVar "bank.offset" (n * n + n)
  have hCapOffset : Run B (.assign "bank.offset" (.add (.var "fe.n2") (.var "fe.n"))) γ γ₀ 4 := by
    unfold γ₀
    simpa only [Expr.size, Expr.add_def, hnγ, hn2γ, Bop.apply_add] using
      Run.assign (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := γ) (x := "fe.n2") (by rw [hn2γ]; omega))
        (evalB_var (B := B) (σ := γ) (x := "fe.n") (by rw [hnγ]; omega))
        (by rw [hnγ, hn2γ, Bop.apply_add]; omega))
  have hCapα : Represents "fe.column.cap" (List.ofFn (rowPriceCap Y q M)) α :=
    (hαSources.2.2.1 _).2 (by simpa only [σ₀, represents_setVar] using hCapσ)
  have hCapβ : Represents "fe.column.cap" (List.ofFn (rowPriceCap Y q M)) β :=
    (hβSources.2.2.1 _).2 (by simpa only [α₀, represents_setVar] using hCapα)
  have hCapγ : Represents "fe.column.cap" (List.ofFn (rowPriceCap Y q M)) γ :=
    (hγSources.2.2.1 _).2 (by simpa only [β₀, β₁, represents_setVar] using hCapβ)
  obtain ⟨δ, hCapsRun, hCapsPost, hδFields, hδSources⟩ := hCaps γ₀
    ⟨by simpa only [γ₀, represents_setVar] using hCapγ,
      by simpa only [γ₀, represents_setVar] using hPricesPost.2.1,
      by simpa [γ₀] using hPricesPost.2.2.1, by simp [γ₀, RationalMatrixRows.flat_length]⟩
  obtain ⟨hnδ, hn2δ, _⟩ := (bankFields_iff _ _).mp hδFields
  have hnδ : δ.vars "fe.n" = n := hnδ.trans (by simpa [γ₀] using hnγ)
  have hn2δ : δ.vars "fe.n2" = n * n := hn2δ.trans (by simpa [γ₀] using hn2γ)
  let δ₀ := δ.setVar "vec.n" 1
  have hOneRun : Run B (.assign "vec.n" (.lit 1)) δ δ₀ 2 := Run.assign (evalB_lit hB)
  have hnδ₀ : δ₀.vars "fe.n" = n := by simpa [δ₀] using hnδ
  have hn2δ₀ : δ₀.vars "fe.n2" = n * n := by simpa [δ₀] using hn2δ
  let δ₁ := δ₀.setVar "bank.offset" (n * n + n + n)
  have hN : (Expr.var "fe.n").evalB B δ₀ = some n := by
    simpa only [hnδ₀] using evalB_var (B := B) (σ := δ₀) (x := "fe.n") (by rw [hnδ₀]; omega)
  have hN2 : (Expr.var "fe.n2").evalB B δ₀ = some (n * n) := by
    simpa only [hn2δ₀] using evalB_var (B := B) (σ := δ₀) (x := "fe.n2") (by rw [hn2δ₀]; omega)
  have hSum : (Expr.add (.var "fe.n2") (.var "fe.n")).evalB B δ₀ = some (n * n + n) := by
    exact evalB_bin (op := .add) hN2 hN (by simp only [Bop.apply_add]; omega)
  have hBudgetOffset : Run B (.assign "bank.offset"
      (.add (.add (.var "fe.n2") (.var "fe.n")) (.var "fe.n"))) δ₀ δ₁ 6 := by
    exact Run.assign (evalB_bin (op := .add) hSum hN (by simp only [Bop.apply_add]; omega))
  have hBudgetα : Represents "fe.column.budget.array" [surplusBudget Y q] α :=
    (hαSources.2.2.2 _).2 (by simpa only [σ₀, represents_setVar] using hBudgetσ)
  have hBudgetβ : Represents "fe.column.budget.array" [surplusBudget Y q] β :=
    (hβSources.2.2.2 _).2 (by simpa only [α₀, represents_setVar] using hBudgetα)
  have hBudgetγ : Represents "fe.column.budget.array" [surplusBudget Y q] γ :=
    (hγSources.2.2.2 _).2 (by simpa only [β₀, β₁, represents_setVar] using hBudgetβ)
  have hBudgetδ : Represents "fe.column.budget.array" [surplusBudget Y q] δ :=
    (hδSources.2.2.2 _).2 (by simpa only [γ₀, represents_setVar] using hBudgetγ)
  obtain ⟨τ, hBudgetRun, hBudgetPost, _, _⟩ := hBudgetCopy δ₁
    ⟨by simpa [δ₀, δ₁, represents_setVar, List.ofFn_succ] using hBudgetδ,
      by simpa only [δ₀, δ₁, represents_setVar, Nat.add_zero] using hCapsPost.2.1,
      by simp [δ₀, δ₁], by simp [δ₁, RationalMatrixRows.flat_length, Nat.add_assoc]⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa only [assembleColumnSourceBank, columnBankAssemblyCost, Nat.add_assoc] using
      hLengthRun.seq (hZeroRun.seq (hSquareRun.seq (hPrefixRun.seq
        (hCountRun.seq (hPriceOffset.seq (hPricesRun.seq (hCapOffset.seq
          (hCapsRun.seq (hOneRun.seq (hBudgetOffset.seq hBudgetRun))))))))))
  · simpa [sourceBank, RationalMatrixRows.flat, List.ofFn_succ] using hBudgetPost.2.1


end SourceColumnLP
end FairDivision.FE.Hardness
