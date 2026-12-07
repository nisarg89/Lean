import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreePrefix
import Mathlib.Tactic

/-!
# Ordered outgoing-neighbor ranks in the dense graph word

The count of one-bits before column `j` is its outgoing-neighbor rank.
Every rank below the promised outdegree occurs at exactly one one-bit.
These are the semantic invariants for the costed wire-target row scan.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM

theorem graphEdgeWord_at_row {n : ℕ}
    (G : ThresholdGraph n) (u j : Fin n) :
    (graphEdgeWords G).getD (u.val * n + j.val) 0 =
      bitWord (G.edge u j) := by
  have hidx : u.val * n + j.val <
      (graphEdgeWords G).length := by
    simpa [graphEdgeWords_length,
      finProdFinEquiv, Nat.add_comm,
      Nat.mul_comm] using
      (finProdFinEquiv (u, j)).isLt
  rw [List.getD_eq_getElem _ _ hidx]
  simpa [finProdFinEquiv, Nat.add_comm,
    Nat.mul_comm] using graphEdgeWords_at G u j

theorem graphEdgeWord_at_row_le_one {n : ℕ}
    (G : ThresholdGraph n) (u j : Fin n) :
    (graphEdgeWords G).getD
      (u.val * n + j.val) 0 ≤ 1 := by
  rw [graphEdgeWord_at_row]
  cases G.edge u j <;> decide

/-- Every rank occurs at a one-bit in the source row. -/
theorem outgoing_rank_exists {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (r : ℕ) (hr : r < (G.outNeighbors u).card) :
    ∃ j : Fin n,
      outDegreePrefix n (graphEdgeWords G) u j.val = r ∧
      (graphEdgeWords G).getD
        (u.val * n + j.val) 0 = 1 := by
  let edges := graphEdgeWords G
  have aux : ∀ i : ℕ, i ≤ n →
      r < outDegreePrefix n edges u i →
      ∃ j : ℕ, j < i ∧
        outDegreePrefix n edges u j = r ∧
        edges.getD (u.val * n + j) 0 = 1 := by
    intro i
    induction i with
    | zero =>
        intro _ h
        simp [outDegreePrefix_zero] at h
    | succ i ih =>
        intro hi hbefore
        by_cases hprev :
            r < outDegreePrefix n edges u i
        · obtain ⟨j, hj, hrank, hone⟩ :=
            ih (by omega) hprev
          exact ⟨j, by omega, hrank, hone⟩
        · have hin : i < n := by omega
          have hwLe : edges.getD
              (u.val * n + i) 0 ≤ 1 := by
            exact graphEdgeWord_at_row_le_one
              G u ⟨i, hin⟩
          have hstep := outDegreePrefix_succ
            n edges u i
          have hrank : outDegreePrefix
              n edges u i = r := by omega
          have hone : edges.getD
              (u.val * n + i) 0 = 1 := by omega
          exact ⟨i, by omega, hrank, hone⟩
  have hfull : outDegreePrefix
      n edges u n = (G.outNeighbors u).card := by
    rw [outDegreePrefix_full,
      numericOutDegree_graphEdgeWords]
  obtain ⟨j, hj, hrank, hone⟩ :=
    aux n le_rfl (by simpa [hfull] using hr)
  exact ⟨⟨j, hj⟩, hrank, hone⟩

/-- The earlier-one count strictly separates two selected columns. -/
theorem outgoing_rank_unique {n : ℕ}
    (G : ThresholdGraph n) (u j k : Fin n)
    (hj : outDegreePrefix n (graphEdgeWords G)
        u j.val =
      outDegreePrefix n (graphEdgeWords G) u k.val)
    (hbit : (graphEdgeWords G).getD
      (u.val * n + j.val) 0 = 1)
    (hbitk : (graphEdgeWords G).getD
      (u.val * n + k.val) 0 = 1) :
    j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := outDegreePrefix_succ
      n (graphEdgeWords G) u j.val
    have hmono := outDegreePrefix_mono
      n (graphEdgeWords G) u
      (show j.val + 1 ≤ k.val by omega)
    omega
  · have hstep := outDegreePrefix_succ
      n (graphEdgeWords G) u k.val
    have hmono := outDegreePrefix_mono
      n (graphEdgeWords G) u
      (show k.val + 1 ≤ j.val by omega)
    omega

/-- The mathematical target of a zero-based neighbor rank. -/
noncomputable def selectedOutgoingNeighbor {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (r : Fin (G.outNeighbors u).card) : Fin n :=
  Classical.choose (outgoing_rank_exists G u r.val r.isLt)

theorem selectedOutgoingNeighbor_spec {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (r : Fin (G.outNeighbors u).card) :
    outDegreePrefix n (graphEdgeWords G) u
      (selectedOutgoingNeighbor G u r).val = r.val ∧
    (graphEdgeWords G).getD
      (u.val * n + (selectedOutgoingNeighbor G u r).val) 0 =
        1 :=
  Classical.choose_spec (outgoing_rank_exists G u r.val r.isLt)

end FairDivision.FE.Hardness
