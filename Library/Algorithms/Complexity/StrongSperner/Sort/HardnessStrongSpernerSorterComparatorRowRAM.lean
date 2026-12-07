import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterComparatorGateRAM
import Mathlib.Tactic

/-!
# Five physical descriptor records for one sorter comparator

The fixed loop writes the five gate records in slot order and moves the
six-column cursor from the comparator's first address to the next
comparator block.  The schedule and current-wire lookup are separate
producer stages.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterComparatorRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterComparatorFieldsRAM
open StrongSpernerSorterComparatorGateRAM
open StrongSpernerDescriptorCellStoreRAM

def StaticPrepared
    (left right base : ℕ) (ρ : Env) : Prop :=
  ρ.vars "sorter.left" = left ∧
  ρ.vars "sorter.right" = right ∧
  ρ.vars "sorter.fresh0" = base ∧
  ρ.vars "sorter.fresh1" = base + 1 ∧
  ρ.vars "sorter.fresh2" = base + 2 ∧
  ρ.vars "sorter.fresh3" = base + 3 ∧
  ρ.vars "sorter.fresh4" = base + 4 ∧
  ρ.vars "sorter.zero" = 0

def sorterComparatorRowBody : Com :=
  .seq emitSorterComparatorGate
    (.seq
      (.assign "source.gate.i"
        (.add (.var "source.gate.i")
          (.lit 1)))
      (.assign "sorter.slot"
        (.add (.var "sorter.slot")
          (.lit 1))))

def emitSorterComparatorRow : Com :=
  .seq (.assign "sorter.slot" (.lit 0))
    (.while (.lt (.var "sorter.slot") (.var "sorter.slot.limit")) sorterComparatorRowBody)

private def RowInvariant
    {wires G : ℕ}
    (C : PureCircuit wires G)
    (left right base start : ℕ)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "sorter.slot" ≤ 5 ∧
  ρ.vars "sorter.slot.limit" = 5 ∧
  ρ.vars "source.gate.i" =
    start + ρ.vars "sorter.slot" ∧
  DescriptorPrefixes C
    (start + ρ.vars "sorter.slot") ρ ∧
  StaticPrepared left right base ρ ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

/-- The complete five-gate row has linear cost in its fixed length.
Its typed gate identity is supplied by the semantic sorter constructor
at the five consecutive addresses. -/
theorem emitSorterComparatorRow_spec
    {wires G B start : ℕ}
    (C : PureCircuit wires G)
    (left right : Fin wires)
    (out : Fin 5 → Fin wires)
    (base : ℕ)
    (hB : 5 < B)
    (hWiresB : wires < B)
    (hGB : G < B)
    (hstart : start + 5 ≤ G)
    (hout : ∀ s : Fin 5,
      (out s).val = base + s.val)
    (hgate : ∀ s : Fin 5,
      C.gate
        (⟨start + s.val,
          by omega⟩ : Fin G) =
        pureComparatorGate left right out s) :
    Spec B
      (fun σ =>
        σ.vars "sorter.slot.limit" = 5 ∧
        σ.vars "source.gate.i" = start ∧
        DescriptorPrefixes C start σ ∧
        StaticPrepared left.val right.val base σ)
      emitSorterComparatorRow
      (fun σ τ =>
        DescriptorPrefixes C (start + 5) τ ∧
        τ.vars "source.gate.i" = start + 5 ∧
        τ.vars "sorter.slot" = 5 ∧
        StaticPrepared left.val right.val base τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((46 + 4 + 4 + 4) * 5 + 6) := by
  intro σ ⟨hlimitσ, hcursorσ,
    hprefixσ, hstaticσ⟩
  let I := RowInvariant C left.val right.val
    base start σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "sorter.slot" < 5)
      sorterComparatorRowBody
      (fun ρ θ => I θ ∧
        θ.vars "sorter.slot" =
          ρ.vars "sorter.slot" + 1)
      (46 + 4 + 4) := by
    intro ρ ⟨⟨hslotLe, hlimitρ,
      hcursorρ, hprefixρ,
      hstaticρ, hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "sorter.slot"
    let slot : Fin 5 := ⟨k, hlt⟩
    let i : Fin G := ⟨start + k, by omega⟩
    have hprepared :
        Prepared left.val right.val base
          slot.val ρ := by
      rcases hstaticρ with
        ⟨hl, hr, hf0, hf1, hf2,
          hf3, hf4, hz⟩
      exact ⟨rfl, hl, hr, hf0, hf1,
        hf2, hf3, hf4, hz⟩
    obtain ⟨υ, rGate, hprefixυ,
      hcursorυ, hinυ, houtυ⟩ :=
      (emitSorterComparatorGate_spec
        C i left right out base slot
        hB hWiresB hGB hout
        (by simpa [i, slot] using hgate slot))
        ρ ⟨hprepared,
          by simpa [i] using hcursorρ,
          by simpa [i] using hprefixρ⟩
    have hSourceB : start + k + 1 < B := by
      omega
    have eSource :
        (Expr.add (.var "source.gate.i")
          (.lit 1)).evalB B υ =
          some (start + k + 1) := by
      simpa only [Bop.apply_add, hcursorυ, i] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ)
            (x := "source.gate.i")
            (by simpa [hcursorυ, i]
              using (i.isLt.trans hGB)))
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hcursorυ,
            Bop.apply_add] using hSourceB))
    let η := υ.setVar "source.gate.i"
      (start + k + 1)
    have rSource : Run B
        (.assign "source.gate.i"
          (.add (.var "source.gate.i")
            (.lit 1))) υ η 4 := by
      simpa [η, Expr.size] using
        Run.assign eSource
    have eSlot :
        (Expr.add (.var "sorter.slot")
          (.lit 1)).evalB B η =
            some (k + 1) := by
      have hslotη : η.vars "sorter.slot" = k := by
        exact (rSource.frame_var
          "sorter.slot" (by decide)).trans
            (rGate.frame_var
              "sorter.slot" (by decide))
      simpa only [Bop.apply_add, hslotη] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := η)
            (x := "sorter.slot")
            (by simpa [hslotη] using
              (by omega : k < B)))
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hslotη,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := η.setVar "sorter.slot" (k + 1)
    have rSlot : Run B
        (.assign "sorter.slot"
          (.add (.var "sorter.slot")
            (.lit 1))) η θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eSlot
    have rBody : Run B sorterComparatorRowBody
        ρ θ (46 + 4 + 4) := by
      simpa [sorterComparatorRowBody] using
        rGate.seq (rSource.seq rSlot)
    have hstaticθ : StaticPrepared
        left.val right.val base θ := by
      rcases hstaticρ with
        ⟨hl, hr, hf0, hf1, hf2,
          hf3, hf4, hz⟩
      refine ⟨?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "sorter.left" (by decide)]; exact hl
      · rw [rBody.frame_var
          "sorter.right" (by decide)]; exact hr
      · rw [rBody.frame_var
          "sorter.fresh0" (by decide)]; exact hf0
      · rw [rBody.frame_var
          "sorter.fresh1" (by decide)]; exact hf1
      · rw [rBody.frame_var
          "sorter.fresh2" (by decide)]; exact hf2
      · rw [rBody.frame_var
          "sorter.fresh3" (by decide)]; exact hf3
      · rw [rBody.frame_var
          "sorter.fresh4" (by decide)]; exact hf4
      · rw [rBody.frame_var
          "sorter.zero" (by decide)]; exact hz
    have hprefixθ : DescriptorPrefixes C
        (start + (k + 1)) θ := by
      intro f
      simpa [θ, η, Env.setVar, i,
        Nat.add_assoc] using hprefixυ f
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, hstaticθ,
        ?_, ?_⟩
      · rw [rBody.frame_var
          "sorter.slot.limit" (by decide)]
        exact hlimitρ
      · simpa [θ, η, Env.setVar,
          Nat.add_assoc] using hcursorυ
      · simpa [θ, k,
          Nat.add_assoc] using hprefixθ
      · exact rBody.frame_inp (by decide) |>.trans hinρ
      · exact rBody.out_eq (by decide) |>.trans houtρ
    exact ⟨θ, rBody, hIθ,
      by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "sorter.slot" ≤ 5 :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "sorter.slot.limit" = 5 :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "sorter.slot" "sorter.slot.limit"
    I 5 (46 + 4 + 4) (by omega : 5 < B)
    hle hcount hstep
  have hpre : I
      (σ.setVar "sorter.slot" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hlimitσ
    · simpa [Env.setVar] using hcursorσ
    · simpa [Env.setVar,
        DescriptorPrefixes] using hprefixσ
    · simpa [StaticPrepared,
        Env.setVar] using hstaticσ
  obtain ⟨τ, hr, hIτ, hslotτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, hcursorτ, hprefixτ,
      hstaticτ, hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [emitSorterComparatorRow]
      using hr,
    by simpa [hslotτ] using hprefixτ,
    by simpa [hslotτ] using hcursorτ,
    hslotτ, hstaticτ, hinτ, houtτ⟩

end StrongSpernerSorterComparatorRowRAM
end FairDivision.FE.Hardness
