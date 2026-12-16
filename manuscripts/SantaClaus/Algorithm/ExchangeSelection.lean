import SantaClaus.Algorithm.Issued
import SantaClaus.Algorithm.RetainedValue
import SantaClaus.Algorithm.PathAccounting
import SantaClaus.Algorithm.ExtractRoot
import SantaClaus.Algorithm.CoinLoop

/-! Data and invariants after fixing terminals and deeper coins. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff

structure ExchangeSelection (s : ExchangeInput) where
  T : History s → ExchangeTree.Flow s
  L : History s → Tape s
  P : List (TrailSC s)
  E : Finset (Agent s)
  p : CoinPlan s
  feasible : Feasible T
  partition : ExchangeTree.Partition T (parts L)
  traces : ∀ u : History s, u.length ≤ s.h → u ≠ [] →
    GreedyTrace (matrix (T u)) (L u) ∧ (L u).length ≤ (s.I.m+1)^2
  initial : initialSC s P
  ends : ∀ t ∈ P, ∃ i ∈ E, bigTrail s t.1 t.2 (some i)
  covers : ∀ i ∈ E, ∃ t ∈ P, bigTrail s t.1 t.2 (some i)
  positive : ∀ i ∈ E, 0 < (T [i]).mass
  supported : SupportedSchedule T p
  binary : BinarySchedule p
  score : selectionMark T (parts L) (endpointBit E) p < 1

variable {s : ExchangeInput} (a : ExchangeSelection s)

def ExchangeSelection.nodes := forestNodes (endpointBit a.E) a.p

def ExchangeSelection.agents := chosenLabels a.nodes

def ExchangeSelection.deleted := overloaded a.T (parts a.L) a.nodes

def ExchangeSelection.row := issued a.T a.L a.p a.deleted

def ExchangeSelection.paths := (a.nodes.map a.row).flatten

theorem ExchangeSelection.end_binary (i : Agent s) :
    endpointBit a.E i = 0 ∨ endpointBit a.E i = 1 := by
  by_cases hi : i ∈ a.E <;> simp [endpointBit,hi]

theorem ExchangeSelection.end_live (i : Agent s) (hi : endpointBit a.E i = 1) :
    0 < (a.T [i]).mass := by
  exact a.positive i (by simpa [endpointBit] using hi)

theorem ExchangeSelection.live {u : History s} (hu : u ∈ a.nodes) :
    NodeLive a.T (endpointBit a.E) u ∧ ∀ j, a.p u j = 1 → j :: u ∈ a.nodes := by
  exact forest_live a.feasible a.supported a.end_live u hu

theorem ExchangeSelection.exists_of_flow (T : History s → ExchangeTree.Flow s)
    (L : History s → Tape s) (h : Feasible T) (b : ExchangeTree.Partition T (parts L))
    (ht : ∀ u : History s, u.length ≤ s.h → u ≠ [] →
      GreedyTrace (matrix (T u)) (L u) ∧ (L u).length ≤ (s.I.m+1)^2) :
    ∃ a : ExchangeSelection s, a.T = T ∧ a.L = L := by
  obtain ⟨P,E,hP,hend,hcover,hpos,hscore⟩ := initial_paths h b
  let p := fixMany T (parts L) (endpointBit E) (coinKeys s)
  have hh := fixMany_spec T (parts L) (endpointBit E) h (coinKeys s)
  have hb := fixMany_binary T (parts L) (endpointBit E) h
  exact ⟨⟨T,L,P,E,p,h,b,ht,hP,hend,hcover,hpos,hh.1,hb,
    lt_of_le_of_lt hh.2.1 hscore⟩,rfl,rfl⟩

end SantaClaus
