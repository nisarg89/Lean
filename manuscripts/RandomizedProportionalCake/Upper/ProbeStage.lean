import FairDivision.Cake.Model
import RandomizedProportionalCake.Upper.ProbeDraw
import RandomizedProportionalCake.Upper.ProbeSelection
import Mathlib.Data.List.OfFn

/-!
# One executed burnt probe batch

The budget guard has already reserved all `4h` evaluation queries. The batch
uses only public endpoints, earlier lists, supplied ranks, and supplied Eval
replies. The returned rows are chronological, unlike `Model`'s prepended
history. Tape freshness and attaching the rows to the protocol are separate.

The stage reuses `UniformChoice.draw`, `UniformChoice.draw_mem`,
`ProbePool.executed_prefix`, and the tie-broken `FiniteSorting.sortSlots`.
The new invariant is a chronological finite draw trace with exact pool deletion.
-/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.ProbeStage

open FairDivision.Cake

open MeasureTheory
open scoped ENNReal

/-- The head agent is drawn from the current pool and erased before the tail. -/
inductive DrawsFrom {k : ℕ} : Finset (Agent k) → List Point → List (Agent k) → Prop
  | nil (pool : Finset (Agent k)) : DrawsFrom pool [] []
  | cons {pool : Finset (Agent k)} {rank : Point} {ranks : List Point}
      {agent : Agent k} {agents : List (Agent k)} (hp : pool.Nonempty)
      (head : agent = UniformChoice.draw pool hp rank)
      (tail : DrawsFrom (pool.erase agent) ranks agents) :
      DrawsFrom pool (rank :: ranks) (agent :: agents)

def chooseAgents {k : ℕ} (pool : Finset (Agent k)) : List Point → List (Agent k)
  | [] => []
  | rank :: ranks =>
    if hp : pool.Nonempty then
      let agent := UniformChoice.draw pool hp rank
      agent :: chooseAgents (pool.erase agent) ranks
    else []

theorem chooseAgents_draws {k : ℕ} (pool : Finset (Agent k)) (ranks : List Point)
    (hroom : ranks.length ≤ pool.card) : DrawsFrom pool ranks (chooseAgents pool ranks) := by
  induction ranks generalizing pool with
  | nil => exact .nil pool
  | cons rank ranks ih =>
    simp only [List.length_cons] at hroom
    have hp : pool.Nonempty := Finset.card_pos.mp (by omega)
    let agent := UniformChoice.draw pool hp rank
    have ha : agent ∈ pool := UniformChoice.draw_mem pool hp rank
    have htail : ranks.length ≤ (pool.erase agent).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    simp only [chooseAgents, dite_eq_left hp]
    exact .cons hp rfl (ih _ htail)

/-- Later ranks do not change any earlier draw. -/
theorem chooseAgents_take {k : ℕ} (pool : Finset (Agent k)) (ranks : List Point) (i : ℕ) :
    (chooseAgents pool ranks).take i = chooseAgents pool (ranks.take i) := by
  induction ranks generalizing pool i with
  | nil => simp [chooseAgents]
  | cons rank ranks ih =>
    cases i with
    | zero => simp [chooseAgents]
    | succ i =>
      by_cases hp : pool.Nonempty
      · simp [chooseAgents, hp, ih]
      · simp [chooseAgents, hp]

theorem DrawsFrom.spec {k : ℕ} {pool : Finset (Agent k)} {ranks : List Point}
    {agents : List (Agent k)} (d : DrawsFrom pool ranks agents) :
    agents.length = ranks.length ∧ agents.Nodup ∧ ∀ a ∈ agents, a ∈ pool := by
  induction d with
  | nil => simp
  | @cons pool rank ranks agent agents hp hh _ ih =>
    have ha : agent ∈ pool := hh ▸ UniformChoice.draw_mem pool hp rank
    refine ⟨by simp [ih.1], List.nodup_cons.2 ⟨?_, ih.2.1⟩, ?_⟩
    · intro ha'
      exact (Finset.mem_erase.1 (ih.2.2 agent ha')).1 rfl
    · intro a hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ha
      · exact Finset.mem_of_mem_erase (ih.2.2 a hm)

/-- The suffix still follows the draw rule, with exactly the prefix erased. -/
theorem DrawsFrom.drop {k : ℕ} {pool : Finset (Agent k)} {ranks : List Point}
    {agents : List (Agent k)} (d : DrawsFrom pool ranks agents) (i : ℕ) :
    DrawsFrom (pool \ (agents.take i).toFinset) (ranks.drop i) (agents.drop i) := by
  induction d generalizing i with
  | nil pool => simpa using (DrawsFrom.nil pool)
  | @cons pool rank ranks agent agents hp hh tail ih =>
    cases i with
    | zero => simpa using (DrawsFrom.cons hp hh tail)
    | succ i =>
      simp only [List.take_succ_cons, List.toFinset_cons, List.drop_succ_cons]
      have hp' : pool \ insert agent (agents.take i).toFinset =
          pool.erase agent \ (agents.take i).toFinset := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [hp']
      exact ih i

structure Context (k h : ℕ) where
  left : Point
  right : Point
  ordered : left ≤ right
  listed : Finset (Agent k)
  δ : ℝ
  delta_nonneg : 0 ≤ δ
  delta_le_one : δ ≤ 1
  agents_pos : 0 < k
  size_pos : 0 < h
  spent : ℕ
  listed_le : listed.card ≤ spent
  reserved : spent + 4*h ≤ ProbePool.probeCap δ k

variable {k h : ℕ}

private theorem Context.room (c : Context k h) :
    4*h ≤ (ProbePool.available c.listed ∅).card := by
  have hk : ProbePool.probeCap c.δ k ≤ k := by
    apply Nat.floor_le_of_le
    have hd := mul_le_mul_of_nonneg_right c.delta_le_one (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have hs := c.reserved
  have hl := c.listed_le
  simp only [ProbePool.available, Finset.union_empty,
    Finset.card_sdiff_of_subset (Finset.subset_univ c.listed), Finset.card_univ, Fintype.card_fin]
  omega

def Context.agents (c : Context k h) (ranks : Fin (4*h) → Point) : List (Agent k) :=
  chooseAgents (ProbePool.available c.listed ∅) (List.ofFn ranks)

theorem Context.agents_draws (c : Context k h) (ranks : Fin (4*h) → Point) :
    DrawsFrom (ProbePool.available c.listed ∅) (List.ofFn ranks) (c.agents ranks) :=
  chooseAgents_draws _ _ (by simpa using c.room)

theorem Context.agents_length (c : Context k h) (ranks : Fin (4*h) → Point) :
    (c.agents ranks).length = 4*h := by
  simpa using (c.agents_draws ranks).spec.1

def Context.picked (c : Context k h) (ranks : Fin (4*h) → Point) : Fin (4*h) ↪ Agent k :=
  ⟨fun i => (c.agents ranks).get (i.cast (c.agents_length ranks).symm), fun _ _ he => by
    have hc := (c.agents_draws ranks).spec.2.1.injective_get he
    exact Fin.ext (congrArg (fun j : Fin (c.agents ranks).length => j.val) hc)⟩

theorem Context.picked_not_listed (c : Context k h) (ranks : Fin (4*h) → Point) (i : Fin (4*h)) :
    c.picked ranks i ∉ c.listed := by
  have hm := (c.agents_draws ranks).spec.2.2 (c.picked ranks i) (List.get_mem ..)
  simpa [ProbePool.available] using hm

def Context.poolAt (c : Context k h) (ranks : Fin (4*h) → Point) (i : ℕ) : Finset (Agent k) :=
  ProbePool.available c.listed ((c.agents ranks).take i).toFinset

theorem Context.poolAt_prefix (c : Context k h) (ranks : Fin (4*h) → Point) (i : ℕ) :
    c.poolAt ranks i = ProbePool.available c.listed
      (chooseAgents (ProbePool.available c.listed ∅) ((List.ofFn ranks).take i)).toFinset := by
  simp only [Context.poolAt, Context.agents, chooseAgents_take]

theorem Context.draws_after_prefix (c : Context k h) (ranks : Fin (4*h) → Point) (i : ℕ) :
    DrawsFrom (c.poolAt ranks i) ((List.ofFn ranks).drop i) ((c.agents ranks).drop i) := by
  have he : c.poolAt ranks i =
      ProbePool.available c.listed ∅ \ ((c.agents ranks).take i).toFinset := by
    ext a
    simp [Context.poolAt, ProbePool.available, Finset.mem_sdiff, not_or]
  rw [he]
  exact (c.agents_draws ranks).drop i

/-- Only the earlier ranks and the current rank determine this agent. -/
theorem Context.next_agent (c : Context k h) (ranks : Fin (4*h) → Point) (i : Fin (4*h)) :
    ∃ hp : (c.poolAt ranks i.val).Nonempty,
      c.picked ranks i = UniformChoice.draw (c.poolAt ranks i.val) hp (ranks i) := by
  have hd := c.draws_after_prefix ranks i.val
  have hr : i.val < (List.ofFn ranks).length := by simp
  have ha : i.val < (c.agents ranks).length := by simp [c.agents_length ranks]
  have he₁ : (List.ofFn ranks).drop i.val = ranks i :: (List.ofFn ranks).drop (i.val+1) := by
    simpa using List.drop_eq_getElem_cons hr
  have he₂ : (c.agents ranks).drop i.val = c.picked ranks i :: (c.agents ranks).drop (i.val+1) := by
    simp [Context.picked, List.get_eq_getElem]
  rw [he₁, he₂] at hd
  cases hd with
  | cons hp he _ => exact ⟨hp, he⟩

theorem Context.pool_bound (c : Context k h) (ranks : Fin (4*h) → Point) {i : ℕ} (hi : i < 4*h)
    (cost : Agent k → ℝ) (hn : ∀ a, 0 ≤ cost a) :
    k ≤ 2 * (c.poolAt ranks i).card ∧
      Measure.uniformOfFinset (c.poolAt ranks i) (↑(ProbePool.badAgents cost) : Set (Agent k)) ≤
        (4 : ℝ≥0∞)⁻¹ := by
  have hc : ((c.agents ranks).take i).toFinset.card ≤ i :=
    (List.toFinset_card_le _).trans (by simp [List.length_take])
  exact ProbePool.executed_prefix cost hn c.agents_pos c.δ c.delta_nonneg c.delta_le_one
    c.listed _ c.listed_le c.reserved hc hi

structure Batch (k h : ℕ) where
  left : Point
  right : Point
  ordered : left ≤ right
  picked : Fin (4*h) ↪ Agent k
  observed : Fin (4*h) → ℝ

def Batch.query (b : Batch k h) (i : Fin (4*h)) : EvalQuery k :=
  (b.picked i, b.left, b.right)

def Batch.row (b : Batch k h) (i : Fin (4*h)) : EvalQuery k × ℝ := (b.query i, b.observed i)

def Batch.rows (b : Batch k h) : List (EvalQuery k × ℝ) := List.ofFn b.row

def Batch.queries (b : Batch k h) : List (EvalQuery k) := b.rows.map Prod.fst

def Batch.events (b : Batch k h) : List (QueryEvent k) := b.rows.map Sum.inl

def Batch.order (b : Batch k h) : Equiv.Perm (Fin (4*h)) :=
  FiniteSorting.sortSlots b.observed b.picked

def Batch.decision (b : Batch k h) (a γ : ℝ) (hh : 0 < h) : Bool :=
  decide (ProbeSelection.selectedCost b.observed b.order hh ≤ ProbeSelection.threshold a γ h)

theorem Batch.decision_iff (b : Batch k h) (a γ : ℝ) (hh : 0 < h) :
    b.decision a γ hh = true ↔
      ProbeSelection.selectedCost b.observed b.order hh ≤ ProbeSelection.threshold a γ h := by
  simp [Batch.decision]

theorem Batch.rejected_iff (b : Batch k h) (a γ : ℝ) (hh : 0 < h) :
    b.decision a γ hh = false ↔
      ProbeSelection.threshold a γ h < ProbeSelection.selectedCost b.observed b.order hh := by
  simp [Batch.decision]

def execute (c : Context k h) (ranks : Fin (4*h) → Point) (replies : Fin (4*h) → ℝ) : Batch k h :=
  ⟨c.left, c.right, c.ordered, c.picked ranks, replies⟩

theorem query_count (c : Context k h) (ranks : Fin (4*h) → Point) (replies : Fin (4*h) → ℝ) :
    (execute c ranks replies).queries.length = 4*h ∧
      c.spent + (execute c ranks replies).queries.length ≤ ProbePool.probeCap c.δ k := by
  simpa [Batch.queries, Batch.rows] using c.reserved

theorem emitted_query_legal (c : Context k h) (ranks : Fin (4*h) → Point)
    (replies : Fin (4*h) → ℝ) (i : Fin (4*h)) :
    ((execute c ranks replies).query i).2.1 ≤ ((execute c ranks replies).query i).2.2 :=
  c.ordered

theorem row_in_draw_order (c : Context k h) (ranks : Fin (4*h) → Point)
    (replies : Fin (4*h) → ℝ) (i : Fin (4*h)) :
    (execute c ranks replies).rows[i.val]'(by simp [Batch.rows]) =
      ((c.picked ranks i, c.left, c.right), replies i) := by
  simp [Batch.rows, Batch.row, Batch.query, execute]

theorem observed_projection (c : Context k h) (ranks : Fin (4*h) → Point)
    (replies : Fin (4*h) → ℝ) :
    (execute c ranks replies).rows.map (fun row => (row.1.1, row.2)) =
      List.ofFn (fun i => (c.picked ranks i, replies i)) := by
  rw [Batch.rows, List.map_ofFn]
  rfl

end RandomizedProportionalCake.Upper.ProbeStage
