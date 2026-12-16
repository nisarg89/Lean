import SantaClaus.Algorithm.InitialEstimate
import SantaClaus.Algorithm.RootNetwork

/-! Reindex the terminal polynomial along the terminal arcs. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

def rootLabel (s : ExchangeInput) : RootEdge s → Agent s
  | .inr (.inr (.inr i)) => i
  | _ => ⟨0, lt_of_lt_of_le (by decide) s.hn⟩

variable {s : ExchangeInput}

theorem rootExit_bij :
    (∀ i, rootExit s i ∈ terminalEdges (rootNetwork s)) ∧
    Function.Injective (rootExit s) ∧
    ∀ e ∈ terminalEdges (rootNetwork s), ∃ i, rootExit s i = e := by
  refine ⟨fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
    fun i j h => by simpa [rootExit] using h, ?_⟩
  rintro (i | ⟨i,g⟩ | g | i) he
  · have ho : rootAgent s i = some none := (Finset.mem_filter.mp he).2
    simp [rootAgent] at ho
  · have ho : rootGood s g = some none := (Finset.mem_filter.mp he).2
    simp [rootGood] at ho
  · have ho : rootOwner s g = some none := (Finset.mem_filter.mp he).2
    unfold rootOwner at ho
    cases he : s.M g <;> simp [he,rootAgent] at ho
  · exact ⟨i,rfl⟩

variable (T : History s → ExchangeTree.Flow s) (A : Parts s)

def networkMark (D : ℤ) : (RootEdge s → ℤ) → ℝ :=
  rootFlowMark (rootNetwork s) D s.I.n s.h (monitored s) Finset.univ
    (fun e => firstValue T A (meanSchedule T) (rootLabel s e))
    (fun g e => firstMoment T A (meanSchedule T) g (rootLabel s e))
    (fun g e => firstMoment T A (meanSchedule T) g (rootLabel s e))

theorem networkMark_eq (D : ℤ) (x : RootEdge s → ℤ) :
    networkMark T A D x =
      selectionMark T A (fun i => (x (rootExit s i) : ℝ) / D) (meanSchedule T) := by
  obtain ⟨hm,hi,hs⟩ := rootExit_bij (s := s)
  have hb (g : Good s) :
      (∏ e ∈ terminalEdges (rootNetwork s),
        keepMoment ((x e : ℝ) / D) (firstMoment T A (meanSchedule T) g (rootLabel s e))) =
        ∏ i, keepMoment ((x (rootExit s i) : ℝ) / D) (firstMoment T A (meanSchedule T) g i) := by
    symm
    refine Finset.prod_bij (fun i _ => rootExit s i) (fun i _ => hm i)
      (fun _ _ _ _ h => hi h) ?_ (fun _ _ => rfl)
    intro e he
    obtain ⟨i, rfl⟩ := hs e he
    exact ⟨i, Finset.mem_univ _,rfl⟩
  unfold networkMark rootFlowMark selectionMark initialMark
  simp_rw [hb]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => rootExit s i) (fun i _ => hm i)
    (fun _ _ _ _ h => hi h) ?_ (fun _ _ => rfl)
  intro e he
  obtain ⟨i,rfl⟩ := hs e he
  exact ⟨i,Finset.mem_univ _,rfl⟩

variable {T A}

theorem networkMark_concave (h : Feasible T) (a : ExchangeTree.Partition T A) (D : ℤ) :
    (rootNetwork s).exchangeConcave D (rootDemand s) (networkMark T A D) := by
  have hc (g : Good s) (e : RootEdge s) :
      1 ≤ (firstMoment T A (meanSchedule T) g (rootLabel s e)).fst ∧
      0 ≤ (firstMoment T A (meanSchedule T) g (rootLabel s e)).snd := by
    have hh := s.depth.1
    have hp := (loadTree_bound h a g [rootLabel s e] (s.h-1)
      (by simp only [List.length_cons,List.length_nil]; omega) (by simp)).1
    exact ⟨hp.1,hp.2.1⟩
  exact rootFlowMark_concave _ _ _ _ _ _ _ _ _ _
    (fun g _ e _ => hc g e) (fun g _ e _ => hc g e)

end SantaClaus
