import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedTagEntryEmitterRAM
import Mathlib.Tactic

/-!
# Costed copied-chores table body from represented finite categories

Two natural arrays supply, for each physical agent-item cell, its
zero/middle/one category and the agent's grid row index. The fixed loop
emits every public rational-entry code. The remaining producer obligation
is to fill those two arrays from the source market's tagged word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedChoresTagTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM ExpandedTagEntryEmitterRAM

/-- Exact word body for the first `N` represented cells. -/
def choresTagTableWords
    (T : ℕ) (tags rows : List ℕ) (N : ℕ) : List ℕ :=
  ((List.zip tags rows).take N).flatMap fun (tag, r) =>
    bitWords (FairDivision.FE.rationalEntryBits
      (-(expandedChoresTagMagnitude T tag r : ℚ)))

theorem choresTagTableWords_succ
    (T : ℕ) (tags rows : List ℕ) (i : ℕ)
    (hiTag : i < tags.length) (hiRow : i < rows.length) :
    choresTagTableWords T tags rows (i + 1) =
      choresTagTableWords T tags rows i ++
        bitWords (FairDivision.FE.rationalEntryBits
          (-(expandedChoresTagMagnitude T tags[i] rows[i] : ℚ))) := by
  have hiZip : i < (List.zip tags rows).length := by
    simp [List.length_zip]
    omega
  simp [choresTagTableWords,
    List.take_succ_eq_append_getElem hiZip,
    List.getElem_zip, List.flatMap_append]

/-- Load one category and row index, emit its public integer code, then
advance the physical table cursor. -/
def emitStep (tagArray rowArray : String) : Com :=
  .seq (.assign "copy.tag"
      (.get tagArray (.var "copy.i")))
    (.seq (.assign "copy.r"
        (.get rowArray (.var "copy.i")))
      (.seq emitChoresEntry
        (.assign "copy.i"
          (.add (.var "copy.i") (.lit 1)))))

/-- Output prefix and represented-array invariant for the fixed loop. -/
def Invariant
    (tagArray rowArray : String) (T N : ℕ)
    (tags rows O : List ℕ) (σ : Env) : Prop :=
  σ.arrs tagArray = tags ∧
  σ.arrs rowArray = rows ∧
  σ.vars "copy.T" = T ∧
  σ.vars "copy.count" = N ∧
  σ.vars "copy.i" ≤ N ∧
  σ.out = O ++ choresTagTableWords T tags rows
    (σ.vars "copy.i")

/-- One loop step has a uniform cost depending only on fixed `T`.
The source market size enters only through the number of iterations. -/
theorem emitStep_spec
    (B T N : ℕ) (tagArray rowArray : String)
    (tags rows O : List ℕ)
    (hcap : 8 * T + 3 < B) (hT : 0 < T)
    (hNB : N < B)
    (hNtags : N ≤ tags.length)
    (hNrows : N ≤ rows.length)
    (htags : ∀ t ∈ tags, t ≤ 2)
    (hrows : ∀ r ∈ rows, r ≤ 2 * T) :
    Spec B
      (fun σ => Invariant tagArray rowArray T N tags rows O σ ∧
        σ.vars "copy.i" < N)
      (emitStep tagArray rowArray)
      (fun σ τ =>
        Invariant tagArray rowArray T N tags rows O τ ∧
        τ.vars "copy.i" = σ.vars "copy.i" + 1)
      (52 + 23 * entryRuler T) := by
  intro σ ⟨⟨harrTag, harrRow, hTreg, hcount, hle, hout⟩,
    hlt⟩
  let i := σ.vars "copy.i"
  have hiTag : i < tags.length := hlt.trans_le hNtags
  have hiRow : i < rows.length := hlt.trans_le hNrows
  have hiB : i < B := hlt.trans hNB
  have hi1B : i + 1 < B := by omega
  have htag : tags[i] ≤ 2 :=
    htags tags[i] (List.getElem_mem hiTag)
  have hrow : rows[i] ≤ 2 * T :=
    hrows rows[i] (List.getElem_mem hiRow)
  have htagB : tags[i] < B := by omega
  have hrowB : rows[i] < B := by omega
  have hidx : (Expr.var "copy.i").evalB B σ = some i := by
    simpa only [i] using
      (evalB_var (B := B) (σ := σ) (x := "copy.i") hiB)
  have htagCell : (σ.arrs tagArray)[i]? = some tags[i] := by
    rw [harrTag]
    simp
  have htagEval :
      (Expr.get tagArray (.var "copy.i")).evalB B σ =
        some tags[i] := evalB_get hidx htagCell htagB
  let υ := σ.setVar "copy.tag" tags[i]
  have hrTag : Run B
      (.assign "copy.tag" (.get tagArray (.var "copy.i")))
      σ υ 3 := by
    simpa [υ, Expr.size] using Run.assign htagEval
  have hidxυ : (Expr.var "copy.i").evalB B υ = some i := by
    simpa [υ] using hidx
  have hrowCell : (υ.arrs rowArray)[i]? = some rows[i] := by
    simpa [υ, harrRow]
  have hrowEval :
      (Expr.get rowArray (.var "copy.i")).evalB B υ =
        some rows[i] := evalB_get hidxυ hrowCell hrowB
  let κ := υ.setVar "copy.r" rows[i]
  have hrRow : Run B
      (.assign "copy.r" (.get rowArray (.var "copy.i")))
      υ κ 3 := by
    simpa [κ, Expr.size] using Run.assign hrowEval
  have hκT : κ.vars "copy.T" = T := by
    simpa [κ, υ] using hTreg
  obtain ⟨θ, hrEntry, houtEntry⟩ :=
    emitChoresEntry_spec B T tags[i] rows[i]
      hcap hT htag hrow κ
      ⟨hκT, by simp [κ, υ], by simp [κ]⟩
  have hθi : θ.vars "copy.i" = i := by
    rw [hrEntry.frame_var "copy.i" (by decide)]
    simp [κ, υ, i]
  have hθT : θ.vars "copy.T" = T := by
    rw [hrEntry.frame_var "copy.T" (by decide)]
    exact hκT
  have hθcount : θ.vars "copy.count" = N := by
    rw [hrEntry.frame_var "copy.count" (by decide)]
    simpa [κ, υ] using hcount
  have hθTagArray : θ.arrs tagArray = tags := by
    rw [hrEntry.frame_arr tagArray (by change tagArray ∉ ([] : List String); simp)]
    simpa [κ, υ] using harrTag
  have hθRowArray : θ.arrs rowArray = rows := by
    rw [hrEntry.frame_arr rowArray (by change rowArray ∉ ([] : List String); simp)]
    simpa [κ, υ] using harrRow
  have hnext :
      (Expr.add (.var "copy.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    have hidxθ : (Expr.var "copy.i").evalB B θ =
        some i := by
      simpa only [hθi] using
        (evalB_var (B := B) (σ := θ) (x := "copy.i")
          (by simpa only [hθi] using hiB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hidxθ
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hi1B))
  let τ := θ.setVar "copy.i" (i + 1)
  have hrInc : Run B
      (.assign "copy.i"
        (.add (.var "copy.i") (.lit 1))) θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hnext
  have hprefix : τ.out = O ++
      choresTagTableWords T tags rows (i + 1) := by
    change θ.out = _
    rw [houtEntry]
    have hκout : κ.out = σ.out := rfl
    rw [hκout, hout,
      choresTagTableWords_succ T tags rows i hiTag hiRow]
    simp [List.append_assoc, i]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [emitStep] using
      (hrTag.seq (hrRow.seq (hrEntry.seq hrInc))).mono
        (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, hprefix⟩
    · simpa [τ] using hθTagArray
    · simpa [τ] using hθRowArray
    · simpa [τ] using hθT
    · simpa [τ] using hθcount
    · simp [τ]
      omega
  · simp [τ, i]

/-- One fixed counted loop emits all represented physical chores entries. -/
def emitPrefix (tagArray rowArray : String) : Com :=
  .seq (.assign "copy.i" (.lit 0))
    (.while (.lt (.var "copy.i") (.var "copy.count"))
      (emitStep tagArray rowArray))

theorem emitPrefix_spec
    (B T N : ℕ) (tagArray rowArray : String)
    (tags rows : List ℕ)
    (hcap : 8 * T + 3 < B) (hT : 0 < T)
    (hNB : N < B)
    (hNtags : N ≤ tags.length)
    (hNrows : N ≤ rows.length)
    (htags : ∀ t ∈ tags, t ≤ 2)
    (hrows : ∀ r ∈ rows, r ≤ 2 * T) :
    Spec B
      (fun σ =>
        σ.arrs tagArray = tags ∧
        σ.arrs rowArray = rows ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.count" = N)
      (emitPrefix tagArray rowArray)
      (fun σ τ =>
        τ.out = σ.out ++ choresTagTableWords T tags rows N ∧
        τ.arrs tagArray = tags ∧
        τ.arrs rowArray = rows ∧
        τ.vars "copy.T" = T ∧
        τ.vars "copy.count" = N)
      ((56 + 23 * entryRuler T) * N + 6) := by
  intro σ ⟨harrTag, harrRow, hTreg, hcount⟩
  let I := Invariant tagArray rowArray T N tags rows σ.out
  have hstep := emitStep_spec B T N tagArray rowArray
    tags rows σ.out hcap hT hNB hNtags hNrows
    htags hrows
  have hle : ∀ ρ, I ρ → ρ.vars "copy.i" ≤ N :=
    fun _ h => h.2.2.2.2.1
  have hlimit : ∀ ρ, I ρ → ρ.vars "copy.count" = N :=
    fun _ h => h.2.2.2.1
  have hloop := Spec.forRangeZero "copy.i" "copy.count"
    I N (52 + 23 * entryRuler T) hNB hle hlimit hstep
  have hpre : I (σ.setVar "copy.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using harrTag
    · simpa using harrRow
    · simpa using hTreg
    · simpa using hcount
    · simp
    · simp [choresTagTableWords]
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  have cost : 52 + 23 * entryRuler T + 4 = 56 + 23 * entryRuler T := by omega
  rw [cost] at hr
  refine ⟨τ, hr, ?_, hIτ.1, hIτ.2.1,
    hIτ.2.2.1, hIτ.2.2.2.1⟩
  simpa only [hidxτ] using hIτ.2.2.2.2.2

end ExpandedChoresTagTableRAM
end FairDivision.FE.Hardness
