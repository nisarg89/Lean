import SantaClaus.Algorithm.NodeLiveness

/-! Repeated labels on selected occurrences merge into the set of agents
switching to small goods. Only initial endpoints can also be unmatched. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
open scoped Classical
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {p : CoinPlan s}
    {x : Agent s → ℝ}

def chosenLabels (L : List (History s)) : Finset (Agent s) :=
  Finset.univ.filter fun i => ∃ u, i :: u ∈ L

def endpointBit (E : Finset (Agent s)) (i : Agent s) : ℝ := if i ∈ E then 1 else 0

theorem live_label (h : Feasible T) (i : Agent s) (u : History s) (hl : NodeLive T x (i :: u)) :
    (u = [] ∧ i ∈ s.R ∧ x i = 1) ∨ ∃ g, s.M g = some i := by
  by_cases he : ∃ g, s.M g = some i
  · exact Or.inr he
  push Not at he
  have hu : u.length < s.h := hl.2.1
  have f := h.localFlow u hu.le
  have hz : (T u).arrival i = 0 := by simp [ExchangeTree.Flow.arrival,he]
  have hp := hl.2.2.1
  rw [h.child u hu i] at hp
  have hn : u = [] ∧ i ∈ s.R := by
    by_contra hn
    have hb := f.balance i
    rw [hz,(f.empty i).2 hn] at hb
    have hg : 0 ≤ ∑ g, (T u).more i g := Finset.sum_nonneg fun g _ => (f.big i g).1
    linarith
  exact Or.inl ⟨hn.1,hn.2,hl.2.2.2 i (by rw [hn.1])⟩

theorem chosen_labels (h : Feasible T) (hs : SupportedSchedule T p) (E : Finset (Agent s))
    (he : ∀ i ∈ E, 0 < (T [i]).mass) :
    let X := chosenLabels (forestNodes (endpointBit E) p)
    E ⊆ X ∧ X ∩ s.R = E ∩ s.R ∧
      ∀ i ∈ X, i ∈ s.R ∨ ∃ g, s.M g = some i := by
  intro X
  have hx (i : Agent s) (hi : endpointBit E i = 1) := he i (by simpa [endpointBit] using hi)
  have hh (i : Agent s) (hi : i ∈ X) : (i ∈ E ∧ i ∈ s.R) ∨ ∃ g, s.M g = some i := by
    obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hi).2
    rcases live_label h i u (forest_live h hs hx _ hu).1 with ⟨_,hr,he'⟩|hm
    · exact Or.inl ⟨by simpa [endpointBit] using he',hr⟩
    · exact Or.inr hm
  have sub : E ⊆ X := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,[],(mem_branches _ _).mpr
      ⟨i,mem_enabled.mpr ⟨by simp [endpointBit,hi],subtree_self _ _⟩⟩⟩
  refine ⟨sub,Finset.Subset.antisymm ?_ (Finset.inter_subset_inter_right sub),?_⟩
  · intro i hi
    obtain ⟨hi,hr⟩ := Finset.mem_inter.mp hi
    rcases hh i hi with he'|⟨g,hg⟩
    · exact Finset.mem_inter.mpr he'
    · exact (s.unmatched _ hr g hg).elim
  · exact fun i hi => (hh _ hi).imp_left And.right

end SantaClaus
