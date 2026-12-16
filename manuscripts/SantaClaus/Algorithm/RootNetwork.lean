import SantaClaus.Algorithm.Normalize
import Algorithms.SC.RationalNetwork

/-! The split network for the exchange LP's initial flow.
A branch starts at an unmatched agent, so the first big arc
cannot conflict with an arc continuing a different branch. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable (s : ExchangeInput)

abbrev RootVertex := Option (Option (Agent s ⊕ Good s))
abbrev RootEdge := Agent s ⊕ (Agent s × Good s) ⊕ Good s ⊕ Agent s

def rootAgent (i : Agent s) : RootVertex s := some (some (.inl i))
def rootGood (g : Good s) : RootVertex s := some (some (.inr g))
def rootOwner (g : Good s) : RootVertex s := (s.M g).elim none (rootAgent s)

def rootExit (i : Agent s) : RootEdge s := .inr (.inr (.inr i))

def rootSource : RootEdge s → RootVertex s
  | .inl _ => none
  | .inr (.inl e) => rootAgent s e.1
  | .inr (.inr (.inl g)) => rootGood s g
  | .inr (.inr (.inr i)) => rootAgent s i

def rootTarget : RootEdge s → RootVertex s
  | .inl i => rootAgent s i
  | .inr (.inl e) => rootGood s e.2
  | .inr (.inr (.inl g)) => rootOwner s g
  | .inr (.inr (.inr _)) => some none

def rootNetwork : UnitNetwork (RootVertex s) (RootEdge s) where
  src := rootSource s
  dst := rootTarget s
  sink := some none
  loopless := by
    rintro (i | ⟨i,g⟩ | g | i)
    · simp [rootSource, rootTarget, rootAgent]
    · simp [rootSource, rootTarget, rootAgent, rootGood]
    · simp only [rootSource, rootTarget, rootOwner]
      cases s.M g <;> simp [rootAgent, rootGood]
    · simp [rootSource, rootTarget, rootAgent]
  terminal := by
    rintro (i | ⟨i,g⟩ | g | i) <;> simp [rootSource, rootAgent, rootGood]

def rootDemand : RootVertex s → ℤ
  | none => -(((s.R.card + 1)/2 : ℕ) : ℤ)
  | some none => ((s.R.card + 1)/2 : ℕ)
  | some (some _) => 0

variable {s}

def rootRat (f : ExchangeTree.Flow s) : RootEdge s → ℚ
  | .inl i => f.starts i
  | .inr (.inl e) => f.first e.1 e.2 + f.more e.1 e.2
  | .inr (.inr (.inl g)) => f.load g
  | .inr (.inr (.inr i)) => f.stop i

theorem root_cap {T : History s → ExchangeTree.Flow s} (h : Feasible T) (e : RootEdge s) :
    0 ≤ rootRat (T []) e ∧ rootRat (T []) e ≤ 1 := by
  have hu : ([] : History s).length ≤ s.h := Nat.zero_le _
  have f := h.localFlow [] hu
  have hg (g : Good s) : (T []).load g ≤ 1 := (h.load_le [] hu g).trans h.root.le
  rcases e with i | ⟨i,g⟩ | g | i
  · exact ⟨add_nonneg (f.empty i).1 (Finset.sum_nonneg (fun g _ => (f.initial i g).1)),
      (f.source rfl).1 i⟩
  · have hn (j : Agent s) (_ : j ∈ Finset.univ) : 0 ≤ (T []).first j g + (T []).more j g :=
      add_nonneg (f.initial j g).1 (f.big j g).1
    exact ⟨hn i (Finset.mem_univ i),
      (Finset.single_le_sum hn (Finset.mem_univ i)).trans (hg g)⟩
  · exact ⟨h.load_nonneg [] hu g, hg g⟩
  · exact ⟨f.endAt i, (h.stop_le [] hu i).trans h.root.le⟩

end SantaClaus
