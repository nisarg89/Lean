import SantaClaus.Algorithm.ExchangeSelection
import SantaClaus.Algorithm.IssuedTotals

/-! Overloaded free goods are dropped. Every other good obeys the deterministic
load bound after reindexing the incoming child units. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.PathSplit
variable {s : ExchangeInput} (a : ExchangeSelection s)

theorem ExchangeSelection.no_deleted (g : Good s) (hg : g ∈ a.deleted) :
    (a.paths.map (issuedLoad s g)).sum = 0 := by
  have hm : s.M g = none := by
    by_contra hn
    have hl := (recover_bounds a.feasible a.partition a.supported a.binary
      a.end_binary a.end_live a.score).2.1 g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    exact (not_lt.mpr hl) (Finset.mem_filter.mp hg).2
  rw [paths,total_flatten]
  have he : (a.nodes.map fun u => ((a.row u).map (issuedLoad s g)).sum) =
      a.nodes.map (fun _ => (0 : ℚ)) := by
    refine List.map_congr_left fun u hu => ?_
    have hl := (a.live hu).1
    exact issued_deleted a.T a.L a.p a.deleted u (a.traces u hl.2.1 hl.1).1 g hg hm
  rw [he]
  simp

theorem ExchangeSelection.load_budget (g : Good s) :
    (a.paths.map (issuedLoad s g)).sum ≤
      (a.nodes.map fun u => d a.T (parts a.L) u g).sum := by
  let f (u : History s) := incoming a.T (parts a.L) u g
  let z (u : History s) := freeLoad a.T (parts a.L) u g / 4
  have hshift : (a.nodes.map f).sum = (a.nodes.map (nextTotal a.p f)).sum :=
    forest_shift a.feasible a.supported f (fun i => by simp [f,incoming])
  rw [paths,total_flatten]
  change _ ≤ (a.nodes.map fun u => f u + z u).sum
  rw [List.sum_map_add,hshift,← List.sum_map_add]
  apply List.sum_le_sum
  intro u hu
  have hl := (a.live hu).1
  unfold row issuedLoad
  rw [issued_load]
  exact visit_integral a.T a.L a.p a.deleted u (a.feasible.localFlow _ hl.2.1)
    (a.traces _ hl.2.1 hl.1).1 hl.1 g

theorem ExchangeSelection.load (g : Good s) :
    (a.paths.map (issuedLoad s g)).sum ≤ 2 * (congestionSC s.I.n s.h : ℚ) := by
  by_cases hg : g ∈ a.deleted
  · rw [a.no_deleted g hg]
    positivity
  have hl : realizedLoad a.T (parts a.L) a.nodes g ≤ (congestionSC s.I.n s.h : ℝ) :=
    le_of_not_gt fun hlt => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩)
  have hm : (a.nodes.map fun u => d a.T (parts a.L) u g).sum ≤
      (congestionSC s.I.n s.h : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_list_sum,List.map_map,Rat.cast_natCast]
    change (a.nodes.map (fun u => (d a.T (parts a.L) u g : ℝ))).sum ≤ _
    rw [← sum_positions]
    exact hl
  refine (a.load_budget g).trans (hm.trans ?_)
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end SantaClaus
