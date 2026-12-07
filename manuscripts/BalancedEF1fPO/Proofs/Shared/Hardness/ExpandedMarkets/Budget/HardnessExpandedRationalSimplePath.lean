import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathMoveBasic
import Mathlib.Tactic

/-!
# Explicit rational transfer along a simple source-correction path

This is the finite path update used in the paper's supported row
correction, carried out entirely on rational entries. Each arc changes
one column; processing the tail first leaves that column untouched
before its own transfer. The theorem records column feasibility,
support, endpoint row changes, and the exact removed arc entries.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- Row mass over the rationals. -/
def rowMassRat {n : ℕ}
    (K : Fin n → Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ g : Fin n, K i g

private theorem moveToDiagonalRat_otherColumn {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j a b : Fin n) (δ : ℚ) (hb : b ≠ j) :
    moveToDiagonalRat K i j δ a b = K a b := by
  simp [moveToDiagonalRat, hb]

private theorem moveToDiagonalRat_rowMass_general {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j a : Fin n) (δ : ℚ) :
    rowMassRat (moveToDiagonalRat K i j δ) a =
      rowMassRat K a + (if a = j then δ else 0) -
        (if a = i then δ else 0) := by
  classical
  by_cases haj : a = j <;> by_cases hai : a = i <;>
    simp [rowMassRat, moveToDiagonalRat, haj, hai,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] <;>
    by_cases hji : j = i <;> simp_all

/-- A rational path transfer has the same exact local invariants as the
real path transfer in the finite transportation proof. -/
theorem moveAlongSimplePathRat_spec {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (K : Fin n → Fin n → ℚ)
    (start sink : Fin n) (tail : List (Fin n))
    (δ : ℚ)
    (hK : IsColumnStochasticRat K)
    (hSupport : SupportedOnRat E K)
    (hdiag : ∀ j, E j j)
    (hends : (start :: tail).getLast
      (List.cons_ne_nil _ _) = sink)
    (hnodup : (start :: tail).Nodup)
    (hδ : 0 ≤ δ)
    (hcap : List.IsChain
      (fun i j => δ ≤ K i j) (start :: tail)) :
    let Z := moveAlongSimplePathRat K start tail δ
    IsColumnStochasticRat Z ∧
      SupportedOnRat E Z ∧
      (∀ a, rowMassRat Z a = rowMassRat K a +
        (if a = sink then δ else 0) -
        (if a = start then δ else 0)) ∧
      (∀ a b, b ∉ tail → Z a b = K a b) ∧
      (∀ a b, a ≠ b → Z a b ≤ K a b) ∧
      (∀ a b, PathArc start tail a b →
        Z a b = K a b - δ) := by
  induction tail generalizing K start with
  | nil =>
      have hsink : sink = start := by
        simpa using hends.symm
      subst sink
      refine ⟨hK, hSupport, ?_, ?_, ?_, ?_⟩
      · intro a
        by_cases ha : a = start <;>
          simp [moveAlongSimplePathRat, ha]
      · intro a b _
        rfl
      · intro a b _
        exact le_rfl
      · intro a b hArc
        cases hArc
  | cons next rest ih =>
      have hstart : start ≠ next := by
        have hn := (List.nodup_cons.mp hnodup).1
        exact fun h => hn (by simp [h])
      have hrestnodup : (next :: rest).Nodup :=
        (List.nodup_cons.mp hnodup).2
      have hnextnotrest : next ∉ rest :=
        (List.nodup_cons.mp hrestnodup).1
      have hcapstep : δ ≤ K start next :=
        (List.isChain_cons_cons.mp hcap).1
      have hcaprest : List.IsChain
          (fun i j => δ ≤ K i j)
          (next :: rest) :=
        (List.isChain_cons_cons.mp hcap).2
      have hendsrest : (next :: rest).getLast
          (List.cons_ne_nil _ _) = sink := by
        simpa using hends
      let Y := moveAlongSimplePathRat K next rest δ
      obtain ⟨hY, hYsupport, hrowY,
        hfarY, hmonoY, harcY⟩ :=
        ih K next hK hSupport
          hendsrest hrestnodup hcaprest
      have hcapY : δ ≤ Y start next := by
        change δ ≤ moveAlongSimplePathRat K next rest δ start next
        rw [hfarY start next hnextnotrest]
        exact hcapstep
      let Z := moveToDiagonalRat Y start next δ
      have hZ : IsColumnStochasticRat Z :=
        moveToDiagonalRat_columnStochastic
          Y start next δ hstart hY hδ hcapY
      have hZsupport : SupportedOnRat E Z := by
        intro a b hab
        exact moveToDiagonalRat_supported E Y start next δ
          hYsupport (hdiag next) hδ hcapY a b hab
      change IsColumnStochasticRat Z ∧
        SupportedOnRat E Z ∧
        (∀ a, rowMassRat Z a = rowMassRat K a +
          (if a = sink then δ else 0) -
          (if a = start then δ else 0)) ∧
        (∀ a b, b ∉ next :: rest → Z a b = K a b) ∧
        (∀ a b, a ≠ b → Z a b ≤ K a b) ∧
        (∀ a b, PathArc start (next :: rest) a b →
          Z a b = K a b - δ)
      refine ⟨hZ, hZsupport, ?_, ?_, ?_, ?_⟩
      · intro a
        rw [show Z = moveToDiagonalRat Y start next δ by rfl]
        rw [moveToDiagonalRat_rowMass_general, hrowY]
        by_cases hanext : a = next <;>
          by_cases hastart : a = start <;>
          simp [hanext, hastart]
      · intro a b hb
        have hbnext : b ≠ next := by
          intro h
          exact hb (by simp [h])
        have hbrest : b ∉ rest := by
          intro h
          exact hb (by simp [h])
        rw [show Z = moveToDiagonalRat Y start next δ by rfl]
        rw [moveToDiagonalRat_otherColumn Y start next a b δ hbnext]
        exact hfarY a b hbrest
      · intro a b hab
        have htarget : ¬ (a = next ∧ b = next) := by
          intro h
          exact hab (h.1.trans h.2.symm)
        have hle : Z a b ≤ Y a b := by
          simp only [Z, moveToDiagonalRat,
            if_neg htarget, add_zero]
          exact sub_le_self _ (by split_ifs <;> linarith)
        exact hle.trans (hmonoY a b hab)
      · intro a b hArc
        cases hArc with
        | head =>
            have hentry : Y start next = K start next :=
              hfarY start next hnextnotrest
            simp [Z, moveToDiagonalRat, hstart, hentry]
        | tail hsub =>
            have hbrest : b ∈ rest :=
              PathArc.target_mem_tail hsub
            have hbnext : b ≠ next := by
              intro h
              exact hnextnotrest (h ▸ hbrest)
            rw [show Z = moveToDiagonalRat Y start next δ by rfl]
            rw [moveToDiagonalRat_otherColumn Y start next a b δ hbnext]
            exact harcY a b hsub

end RationalPathMove
end FairDivision.FE.Hardness
