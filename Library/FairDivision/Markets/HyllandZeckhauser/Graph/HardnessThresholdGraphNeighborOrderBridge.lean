import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNeighborRank
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetIndex
import Mathlib.Tactic

/-!
# Prefix rank equals the market's increasing neighbor ordinal

The wire descriptor uses Mathlib's increasing `Finset.orderIsoOfFin`.
The machine row scan counts preceding one-bits.  This file constructs
the latter as an order isomorphism and identifies the two by uniqueness
of an order isomorphism from a finite chain.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM

theorem outgoing_neighbor_bit_one {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (w : G.outNeighbors u) :
    (graphEdgeWords G).getD
      (u.val * n + w.1.val) 0 = 1 := by
  have hedge : G.edge u w.1 = true := by
    simpa [ThresholdGraph.outNeighbors] using w.2
  rw [graphEdgeWord_at_row, hedge]
  rfl

/-- A neighbor's zero-based rank is the number of earlier one-bits. -/
def outgoingNeighborPrefixRank {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (w : G.outNeighbors u) :
    Fin (G.outNeighbors u).card :=
  ⟨outDegreePrefix n (graphEdgeWords G) u w.1.val,
    by
      have hbit := outgoing_neighbor_bit_one G u w
      have hstep := outDegreePrefix_succ
        n (graphEdgeWords G) u w.1.val
      have hmono := outDegreePrefix_mono
        n (graphEdgeWords G) u
        (show w.1.val + 1 ≤ n by omega)
      have hfull : outDegreePrefix n (graphEdgeWords G)
          u n = (G.outNeighbors u).card := by
        rw [outDegreePrefix_full,
          numericOutDegree_graphEdgeWords]
      omega⟩

noncomputable def selectedOutgoingSubtype {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (r : Fin (G.outNeighbors u).card) :
    G.outNeighbors u :=
  ⟨selectedOutgoingNeighbor G u r,
    by
      have hbit := (selectedOutgoingNeighbor_spec G u r).2
      have hedge : G.edge u
          (selectedOutgoingNeighbor G u r) = true := by
        rw [graphEdgeWord_at_row] at hbit
        cases h : G.edge u
            (selectedOutgoingNeighbor G u r) <;>
          simp [h, bitWord] at hbit ⊢
      simpa [ThresholdGraph.outNeighbors] using hedge⟩

theorem prefixRank_selected {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (r : Fin (G.outNeighbors u).card) :
    outgoingNeighborPrefixRank G u
      (selectedOutgoingSubtype G u r) = r := by
  apply Fin.ext
  exact (selectedOutgoingNeighbor_spec G u r).1

theorem selected_prefixRank {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (w : G.outNeighbors u) :
    selectedOutgoingSubtype G u
      (outgoingNeighborPrefixRank G u w) = w := by
  apply Subtype.ext
  exact outgoing_rank_unique G u
    (selectedOutgoingNeighbor G u
      (outgoingNeighborPrefixRank G u w)) w.1
    (by simpa [outgoingNeighborPrefixRank] using
      (selectedOutgoingNeighbor_spec G u
        (outgoingNeighborPrefixRank G u w)).1)
    (selectedOutgoingNeighbor_spec G u
      (outgoingNeighborPrefixRank G u w)).2
    (outgoing_neighbor_bit_one G u w)

/-- The machine rank and ordered neighbor subtype are inverse chains. -/
noncomputable def selectedOutgoingOrderIso {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n) :
    Fin (G.outNeighbors u).card ≃o G.outNeighbors u where
  toFun := selectedOutgoingSubtype G u
  invFun := outgoingNeighborPrefixRank G u
  left_inv := prefixRank_selected G u
  right_inv := selected_prefixRank G u
  map_rel_iff' := by
    intro r t
    constructor
    · intro hle
      have hmono := outDegreePrefix_mono
        n (graphEdgeWords G) u
        (show (selectedOutgoingNeighbor G u r).val ≤
            (selectedOutgoingNeighbor G u t).val from hle)
      have hr := (selectedOutgoingNeighbor_spec G u r).1
      have ht := (selectedOutgoingNeighbor_spec G u t).1
      exact Fin.le_iff_val_le_val.mpr (by omega)
    · intro hle
      by_cases hrt : r = t
      · subst t
        exact le_rfl
      have hlt : r.val < t.val := by
        have := Fin.le_iff_val_le_val.mp hle
        omega
      by_contra hnot
      have hrev : (selectedOutgoingNeighbor G u t).val <
          (selectedOutgoingNeighbor G u r).val := by
        exact Nat.lt_of_not_ge hnot
      have hmono := outDegreePrefix_mono
        n (graphEdgeWords G) u
        (Nat.le_of_lt hrev)
      have hr := (selectedOutgoingNeighbor_spec G u r).1
      have ht := (selectedOutgoingNeighbor_spec G u t).1
      omega

/-- The market equivalence picks exactly the row-scan target. -/
theorem selectedOutgoingNeighbor_eq_marketOrdinal
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (u : Fin n)
    (r : Fin (G.outNeighbors u).card) :
    selectedOutgoingNeighbor G u r =
      ((s.outNeighborOffsetEquiv G u).symm r).1 := by
  have heq : selectedOutgoingOrderIso G u =
      Finset.orderIsoOfFin (G.outNeighbors u) rfl :=
    Subsingleton.elim _ _
  have hvalue := congrArg (fun e :
      Fin (G.outNeighbors u).card ≃o G.outNeighbors u =>
        (e r).1) heq
  simpa [selectedOutgoingOrderIso,
    selectedOutgoingSubtype,
    ThresholdMarketScale.outNeighborOffsetEquiv]
    using hvalue

end FairDivision.FE.Hardness
