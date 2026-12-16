import SantaClaus.Algorithm.RootNetwork
import Algorithms.SC.OrderedCycle
import Algorithms.SC.Frame

/-! Tables for the four edge types and four vertex types in the split root network. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

def rootSize (s : ExchangeInput) := s.I.n + (s.I.n*s.I.m + (s.I.m+s.I.n))
def vertexSize (s : ExchangeInput) := s.I.n + s.I.m + 1 + 1

def rootIndex (s : ExchangeInput) : RootEdge s ≃ Fin (rootSize s) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def vertexIndex (s : ExchangeInput) : RootVertex s ≃ Fin (vertexSize s) :=
  (Equiv.optionCongr ((Equiv.optionCongr finSumFinEquiv).trans
    (finSuccEquiv _).symm)).trans (finSuccEquiv _).symm

def arcRank (s : ExchangeInput) (r : RootEdge s) := (rootIndex s r).val
def vertexRank (s : ExchangeInput) (v : RootVertex s) := (vertexIndex s v).val

def edgeWord {s : ExchangeInput} (x : RootEdge s → ℚ) :=
  tab fun k : Fin (rootSize s) => ratBits (x ((rootIndex s).symm k))

abbrev RootCycle (s : ExchangeInput) (D : ℤ) (x : RootEdge s → ℤ) :=
  OrderedCycle (rootNetwork s) D x (arcRank s)

variable {s : ExchangeInput}

theorem arcRank_inj : Function.Injective (arcRank s) := by
  exact fun _ _ h => (rootIndex s).injective (Fin.ext h)

theorem vertexRank_inj : Function.Injective (vertexRank s) := by
  exact fun _ _ h => (vertexIndex s).injective (Fin.ext h)

theorem card_root : Fintype.card (RootEdge s) = rootSize s := by
  rw [Fintype.card_congr (rootIndex s),Fintype.card_fin]

theorem card_vertex : Fintype.card (RootVertex s) = vertexSize s := by
  rw [Fintype.card_congr (vertexIndex s),Fintype.card_fin]

theorem rootExit_rank (i : Agent s) :
    arcRank s (rootExit s i) = s.I.n + (s.I.n*s.I.m + (s.I.m+i.val)) := by
  rfl

theorem vertex_agent (i : Agent s) : vertexRank s (rootAgent s i) = i.val + 1 + 1 := by
  rfl

theorem vertex_good (g : Good s) :
    vertexRank s (rootGood s g) = s.I.n + g.val + 1 + 1 := by
  rfl

theorem edgeWord_get (x : RootEdge s → ℚ) (r : RootEdge s) :
    fieldAt (edgeWord x) (arcRank s r) = ratBits (x r) := by
  rw [edgeWord,arcRank,fieldAt_tab,Equiv.symm_apply_apply]

end SantaClaus
