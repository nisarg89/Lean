import SantaClaus.Algorithm.SupportedSchedule

/-! Support and closure of deterministic subtrees. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {p : CoinPlan s}
    {x : Agent s → ℝ}

def NodeLive (T : History s → ExchangeTree.Flow s) (x : Agent s → ℝ) (v : History s) : Prop :=
  v ≠ [] ∧ v.length ≤ s.h ∧ 0 < (T v).mass ∧ ∀ i, v = [i] → x i = 1

theorem mem_enabled {α : Type*} {x : ℝ} {L : List α} {a : α} :
    a ∈ enabled x L ↔ x = 1 ∧ a ∈ L := by
  by_cases he : x = 1 <;> simp [enabled,he]

theorem subtree_self (u : History s) (k : ℕ) : u ∈ subtreeNodes p u k := by
  cases k <;> simp [subtreeNodes]

theorem subtree_live (h : Feasible T) (hs : SupportedSchedule T p)
    (u : History s) (k : ℕ) (hk : u.length + k = s.h) (hu : NodeLive T x u)
    (v : History s) (hv : v ∈ subtreeNodes p u k) :
    NodeLive T x v ∧ ∀ j, p v j = 1 → j :: v ∈ subtreeNodes p u k := by
  induction k generalizing u with
  | zero =>
    have he : v = u := by simpa [subtreeNodes] using hv
    subst v
    refine ⟨hu,fun j hj => ?_⟩
    exact (zero_ne_one ((hs.bottom h u (by omega) j).symm.trans hj)).elim
  | succ k ih =>
    rw [subtreeNodes,List.mem_cons] at hv
    rcases hv with rfl|ht
    · refine ⟨hu,fun j hj => ?_⟩
      rw [subtreeNodes,List.mem_cons]
      exact Or.inr ((mem_branches _ _).mpr ⟨j,mem_enabled.mpr ⟨hj,subtree_self _ _⟩⟩)
    obtain ⟨i,hi⟩ := (mem_branches _ _).mp ht
    obtain ⟨he,hv⟩ := mem_enabled.mp hi
    have hl : (i :: u).length + k = s.h := by simp only [List.length_cons]; omega
    have hn : NodeLive T x (i :: u) :=
      ⟨by simp,by omega,hs.child h u (by omega) hu.2.2.1 i he,
        fun _ hnil => (hu.1 (List.cons.inj hnil).2).elim⟩
    obtain ⟨hlive,hsub⟩ := ih _ hl hn hv
    refine ⟨hlive,fun j hj => ?_⟩
    rw [subtreeNodes,List.mem_cons]
    exact Or.inr ((mem_branches _ _).mpr ⟨i,mem_enabled.mpr ⟨he,hsub j hj⟩⟩)

theorem forest_live (h : Feasible T) (hs : SupportedSchedule T p)
    (hx : ∀ i, x i = 1 → 0 < (T [i]).mass)
    (v : History s) (hv : v ∈ forestNodes x p) :
    NodeLive T x v ∧ ∀ j, p v j = 1 → j :: v ∈ forestNodes x p := by
  obtain ⟨i,hi⟩ := (mem_branches _ _).mp hv
  obtain ⟨he,hv⟩ := mem_enabled.mp hi
  have hh := s.depth.1
  have hl : [i].length + (s.h-1) = s.h := by simp only [List.length_cons,List.length_nil]; omega
  have hn : NodeLive T x [i] :=
    ⟨by simp,hh,hx _ he,fun _ hj => (List.cons.inj hj).1 ▸ he⟩
  obtain ⟨hlive,hsub⟩ := subtree_live h hs [i] (s.h-1) hl hn v hv
  exact ⟨hlive,fun j hj => (mem_branches _ _).mpr ⟨i,mem_enabled.mpr ⟨he,hsub j hj⟩⟩⟩

end SantaClaus
