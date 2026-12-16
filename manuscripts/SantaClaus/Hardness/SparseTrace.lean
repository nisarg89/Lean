import SantaClaus.Hardness.SparseController
import SantaClaus.Hardness.SparseTransport
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSCompletedTree

/-! A completed stack traversal reports the disjoint sparse leaves in reverse visit order. -/
noncomputable section
namespace SantaClaus.Sparse
open OAI.Algorithms.SubexponentialSAT
open SqrtLogSpace.DisjointReuse SparseDFSRefinement

variable {v : ℕ}

def frontReady (m : ℕ) (p : List (Node v)) (l : List (RawCNF v)) : Prop :=
  (∀ a ∈ p, Valid 3 a.formula) ∧
  (∀ F ∈ l, Valid 3 F ∧ SparsePriority.select (ExecCNF.formulaSet F) m = none)

def front (p : List (Node v)) (l : List (RawCNF v)) : Frontier v :=
  ⟨p, (l.map rawCount).sum⟩

def memory (p : List (Node v)) (l : List (RawCNF v)) : Word :=
  code (p.map fun a => asWords a.formula) (l.map asWords)

def leafWords (l : List (RawCNF v)) : Word := true :: pack ((l.map present).map satBits)

variable {m : ℕ} {p : List (Node v)} {l : List (RawCNF v)}

-- uses: turn_cons split_typed
theorem advance_front (hm : 2 ≤ m) (hr : frontReady m p l) (hp : p ≠ []) :
    ∃ (p' : List (Node v)) (l' : List (RawCNF v)),
      Transition 3 m (front p l) (front p' l') ∧ frontReady m p' l' ∧
      p'.length + l'.length ≤ p.length + l.length + 1 ∧
      turn m (memory p l) = memory p' l' := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons a p =>
    obtain ⟨hvalid,hl⟩ := hr
    obtain ⟨ha,hp'⟩ := List.forall_mem_cons.mp hvalid
    rcases split_typed m a.formula hm ha with ⟨hs,hn⟩ | ⟨c,H,hpr,hs⟩
    · refine ⟨p,a.formula :: l,?_,⟨hp', List.forall_mem_cons.mpr ⟨⟨ha,hn⟩,hl⟩⟩,?_,?_⟩
      · unfold front
        rw [List.map_cons, List.sum_cons, Nat.add_comm]
        exact .leaf a p _ hn
      · simp only [List.length_cons]; omega
      · simp only [memory, List.map_cons, turn_cons, hs, List.length_nil, ite_true]
    · obtain ⟨hA,hB⟩ := ha.children hpr (by omega)
      let x : Node v := ⟨childA a.formula c H,a.depth + 1⟩
      let y : Node v := ⟨childB a.formula c H,a.depth + 1⟩
      refine ⟨x :: y :: p,l,.branch a p _ c H ha hpr,⟨?_,hl⟩,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨hA,List.forall_mem_cons.mpr ⟨hB,hp'⟩⟩
      · simp only [List.length_cons]; omega
      · simp [memory, List.map_cons, turn_cons, hs, x, y]

-- uses: turn_done advance_front
theorem active (hm : 2 ≤ m) (hr : frontReady m p l) (i : ℕ) :
    ∃ (p' : List (Node v)) (l' : List (RawCNF v)),
      frontReady m p' l' ∧ p'.length + l'.length ≤ p.length + l.length + i ∧
      (turn m)^[i] (memory p l) = memory p' l' := by
  induction i with
  | zero => exact ⟨p,l,hr,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨q,r,hq,hlen,he⟩ := ih
    rw [Function.iterate_succ_apply', he]
    by_cases hn : q = []
    · subst q
      exact ⟨[],r,hq,by omega,turn_done _ _⟩
    obtain ⟨a,b,_,ha,hb,ht⟩ := advance_front hm hq hn
    exact ⟨a,b,ha,by omega,ht⟩

-- uses: close_code present_bits
theorem close_front (p : List (Node v)) (l : List (RawCNF v)) :
    close (natBits v) (memory p l) = if p.length = 0 then leafWords l else [] := by
  simp only [memory, close_code, List.length_map, leafWords, List.map_map,
    Function.comp_def, present_bits]

-- uses: turn_done advance_front close_front
theorem complete_front {p : List (Node v)} {l : List (RawCNF v)}
    (hm : 2 ≤ m) (hr : frontReady m p l) :
    ∃ (k : ℕ) (out : List (RawCNF v)), frontReady m [] out ∧
      Transitions 3 m k (front p l) (front [] out) ∧
      ∀ j : ℕ, close (natBits v) ((turn m)^[j] (memory p l)) =
        if j < k then [] else leafWords out := by
  by_cases hp : p = []
  · subst p
    refine ⟨0,l,hr,.refl _,?_⟩
    intro j
    have hfix : turn m (memory ([] : List (Node v)) l) = memory [] l := turn_done _ _
    rw [Function.iterate_fixed hfix, close_front]
    simp
  obtain ⟨q,r,hstep,hq,_,he⟩ := advance_front hm hr hp
  obtain ⟨k,out,hout,hpath,houtcome⟩ := complete_front hm hq
  refine ⟨k+1,out,hout,.cons hstep hpath,?_⟩
  intro j
  cases j with
  | zero => simp [close_front, hp]
  | succ j =>
    rw [Function.iterate_succ_apply, he, houtcome]
    simp only [Nat.succ_lt_succ_iff]
termination_by DFSCompletedTree.potential (front p l)
decreasing_by exact DFSCompletedTree.transition_potential_lt hstep hm

-- uses: present_count
theorem leaf_count (l : List (RawCNF v)) :
    0 < (l.map rawCount).sum ↔ ∃ u ∈ l.map present, satYes u := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_pos_iff_pos_or_pos, ih,
      List.mem_cons, or_and_right, exists_or, exists_eq_left, present_count]

end SantaClaus.Sparse
