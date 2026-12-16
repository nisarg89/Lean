import SantaClaus.Algorithm.ExchangeSelection
import SantaClaus.Algorithm.IssuedTotals

/-! Each selected label receives the required retained utility from at least
one occurrence. Paths from repeated occurrences can only increase it. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.PathSplit
open scoped Classical
variable {s : ExchangeInput} (a : ExchangeSelection s)

theorem ExchangeSelection.row_valid (u : History s) (hu : u ∈ a.nodes)
    (t : Weighted s) (ht : t ∈ a.row u) :
    0 < t.1 ∧ smallTrail s a.agents t.2 := by
  have hl := a.live hu
  cases u with
  | nil => exact (hl.1.1 rfl).elim
  | cons i v =>
    have ha := a.feasible.localFlow (i :: v) hl.1.2.1
    have hb := (a.traces (i :: v) hl.1.2.1 hl.1.1).1
    exact issued_valid a.T a.L a.p a.deleted i v ha hb a.agents
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hu⟩)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hl.2 j hj⟩) t ht

theorem ExchangeSelection.valid (t : Weighted s) (ht : t ∈ a.paths) :
    0 < t.1 ∧ smallTrail s a.agents t.2 := by
  obtain ⟨l,hl,ht⟩ := List.mem_flatten.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact a.row_valid u hu t ht

theorem ExchangeSelection.value (i : Agent s) (hi : i ∈ a.agents) :
    1/32 ≤ (a.paths.map (issuedUtility s i)).sum := by
  let f (u : History s) := ((a.row u).map (issuedUtility s i)).sum
  have hp (u : History s) (hu : u ∈ a.nodes) : 0 ≤ f u := by
    apply List.sum_nonneg
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have hpos := (a.row_valid u hu t ht).1.le
    unfold issuedUtility
    split
    · exact mul_nonneg hpos (by cases t.2.2.head? with
        | none => exact le_rfl
        | some g => exact s.I.nonneg i g)
    · exact le_rfl
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hi).2
  have hl : 1/32 ≤ f (i :: v) := by
    unfold f row
    rw [issued_utility_eq]
    exact retained_lower a.feasible a.partition a.supported a.binary a.end_binary a.end_live
      a.score hv
  have he : (∑ q, f (a.nodes.get q)) = (a.nodes.map f).sum := by
    have he' := congrArg (fun l : List (History s) => (l.map f).sum) (List.ofFn_get a.nodes)
    simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] using he'
  obtain ⟨k,hk⟩ := List.get_of_mem hv
  rw [← hk] at hl
  rw [paths,total_flatten,← he]
  exact hl.trans (Finset.single_le_sum (fun q _ => hp _ (a.nodes.get_mem q)) (Finset.mem_univ k))

end SantaClaus
