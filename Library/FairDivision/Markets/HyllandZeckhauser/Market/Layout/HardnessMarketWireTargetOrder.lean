import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketFinSumList
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockDescriptorWords
import Mathlib.Tactic

/-!
# Wire-buyer target order

The wire buyer block traverses all outgoing neighbors, in increasing
vertex order, once for each wire copy.  This is the exact nested loop
order used by the source-side descriptor writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

/-- The increasing target vertices in one outgoing-neighbor pass. -/
def neighborTargetWords : List ℕ :=
  List.ofFn (fun j : Fin (G.outNeighbors v).card =>
    ((s.outNeighborOffsetEquiv G v).symm j).1.val)

/-- The wire block in the local buyer descriptor target field. -/
def wireTargetWords : List ℕ :=
  List.ofFn (fun t : Fin
      (s.wireMultiplicity * (G.outNeighbors v).card) =>
    ((s.wireBuyerOffsetEquiv G v).symm t).2.1.val)

theorem neighborTargetWords_length :
    (s.neighborTargetWords G v).length =
      (G.outNeighbors v).card := by
  simp [neighborTargetWords]

theorem wireTargetWords_length :
    (s.wireTargetWords G v).length =
      s.wireMultiplicity * (G.outNeighbors v).card := by
  simp [wireTargetWords]

/-- Product ordinals make neighbor rank the inner loop. -/
theorem wireTargetWords_eq_copies :
    s.wireTargetWords G v =
      (List.replicate s.wireMultiplicity
        (s.neighborTargetWords G v)).flatten := by
  have hpoint :
      s.wireTargetWords G v =
        List.ofFn (fun t : Fin
            (s.wireMultiplicity * (G.outNeighbors v).card) =>
          ((s.outNeighborOffsetEquiv G v).symm
            (finProdFinEquiv.symm t).2).1.val) := by
    unfold wireTargetWords
    rfl
  rw [hpoint]
  rw [MarketFinSumList.ofFn_finProdFinEquiv
    (fun t : Fin s.wireMultiplicity × Fin (G.outNeighbors v).card =>
      ((s.outNeighborOffsetEquiv G v).symm t.2).1.val)]
  simp only [neighborTargetWords, List.flatMap_def, List.finRange,
    List.map_ofFn, Function.comp_def, List.ofFn_const]

/-- Every enumerated target is a bounded graph vertex. -/
theorem neighborTargetWords_lt
    (B : ℕ) (hnB : n < B) :
    ∀ w ∈ s.neighborTargetWords G v, w < B := by
  intro w hw
  obtain ⟨j, _, rfl⟩ :=
    (List.mem_ofFn.mp (by
      simpa [neighborTargetWords] using hw))
  exact ((s.outNeighborOffsetEquiv G v).symm j).1.isLt.trans hnB

theorem wireTargetWords_lt
    (B : ℕ) (hnB : n < B) :
    ∀ w ∈ s.wireTargetWords G v, w < B := by
  rw [s.wireTargetWords_eq_copies G v]
  intro w hw
  simp only [List.mem_flatten,
    List.mem_replicate] at hw
  obtain ⟨ys, ⟨_, hys⟩, hwy⟩ := hw
  subst ys
  exact s.neighborTargetWords_lt G v B hnB w hwy

end ThresholdMarketScale
end FairDivision.FE.Hardness
