import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagStoreRAM
import Mathlib.Tactic

/-!
# Counted source-table category projection

The canonical rational-entry reader supplies all cells in `fe.v`.
This fixed loop classifies every source cell and fills the row-major
finite-tag array used by the expanded-market producer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceTagArrayLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open ExpandedSourceTagStoreRAM

/-- One fixed scan over the parsed public rational table. -/
def buildSourceTagArray : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.while (.lt (.var "vec.i")
      (.var "raw.entryCount"))
      storeNextSourceTag)

/-- Exact prefix invariant of the source-tag scan. -/
def Invariant (qs : List ℚ) (O : List ℕ)
    (σ : Env) : Prop :=
  Represents "fe.v" qs σ ∧
  σ.arrs "source.tags" =
    categoryPrefixArray
      (qs.map expandedEntryCategory) (σ.vars "vec.i") ∧
  σ.vars "raw.entryCount" = qs.length ∧
  σ.vars "vec.i" ≤ qs.length ∧
  σ.out = O

/-- After one physical scan, the complete natural array contains the
three-value tag of each decoded source valuation. -/
theorem buildSourceTagArray_spec
    (B : ℕ) (qs : List ℚ)
    (hNB : qs.length < B) (hthreeB : 2 < B)
    (hnumBound : ∀ q ∈ qs, q.num.natAbs < B)
    (hdenBound : ∀ q ∈ qs, q.den < B)
    (hpromise : ∀ q ∈ qs,
      q = 0 ∨ q = 1 / 2 ∨ q = 1) :
    let target := qs.map expandedEntryCategory
    Spec B
      (fun σ =>
        Represents "fe.v" qs σ ∧
        σ.arrs "source.tags" =
          List.replicate qs.length 0 ∧
        σ.vars "raw.entryCount" = qs.length)
      buildSourceTagArray
      (fun σ τ =>
        Represents "fe.v" qs τ ∧
        τ.arrs "source.tags" = target ∧
        τ.vars "vec.i" = qs.length ∧
        τ.out = σ.out)
      (38 * qs.length + 6) := by
  dsimp
  intro σ ⟨hrep, htags, hcount⟩
  let I := Invariant qs σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "vec.i" < qs.length)
      storeNextSourceTag
      (fun ρ τ => I τ ∧
        τ.vars "vec.i" = ρ.vars "vec.i" + 1)
      34 := by
    intro ρ ⟨⟨hrepρ, hprefixρ, hcountρ,
      hleρ, houtρ⟩, hlt⟩
    obtain ⟨τ, hr, hrepτ, hprefixτ,
      hidxτ, houtτ⟩ :=
      (storeNextSourceTag_spec B qs
        (ρ.vars "vec.i") hlt hNB hthreeB
        hnumBound hdenBound hpromise)
        ρ ⟨hrepρ, hprefixρ, rfl⟩
    refine ⟨τ, hr, ?_, hidxτ⟩
    refine ⟨hrepτ, ?_, ?_, ?_, ?_⟩
    · simpa only [hidxτ] using hprefixτ
    · rw [hr.frame_var "raw.entryCount" (by decide)]
      exact hcountρ
    · omega
    · exact houtτ.trans houtρ
  have hle : ∀ ρ, I ρ →
      ρ.vars "vec.i" ≤ qs.length :=
    fun _ h => h.2.2.2.1
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "raw.entryCount" = qs.length :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero
    "vec.i" "raw.entryCount" I qs.length 34
    hNB hle hlimit hstep
  have hpre : I (σ.setVar "vec.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [Represents, Env.setVar] using hrep
    · have hlen :
          (qs.map expandedEntryCategory).length =
            qs.length := by simp
      simpa [categoryPrefixArray_zero, hlen] using htags
    · simpa using hcount
    · simp
    · rfl
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  rcases hIτ with ⟨hrepτ, hprefixτ, _, _, houtτ⟩
  refine ⟨τ, ?_, hrepτ, ?_, hidxτ, houtτ⟩
  · simpa [buildSourceTagArray] using hr
  · have hlen :
        (qs.map expandedEntryCategory).length =
          qs.length := by simp
    rw [hidxτ] at hprefixτ
    exact hprefixτ.trans (by simpa only [hlen] using categoryPrefixArray_full (qs.map expandedEntryCategory))

end ExpandedSourceTagArrayLoopRAM
end FairDivision.FE.Hardness
