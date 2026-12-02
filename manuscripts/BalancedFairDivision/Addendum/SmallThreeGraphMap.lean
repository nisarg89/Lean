import BalancedFairDivision.Addendum.ThreeAgentRoundingClassification

/-! Moving the finite classifier's connectedness witnesses along an embedding. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeGraphMap

open ThreeAgentRoundingClassification

variable {V W : Type*}

private theorem walk_map (e : V ↪ W) {a : V → V → Bool} {b : W → W → Bool}
    (edge : ∀ i j, b (e i) (e j) = a i j) {vertices : List V} {root target : V}
    (walk : WalkWithin a vertices root target) :
    WalkWithin b (vertices.map e) (e root) (e target) := by
  induction walk with
  | start rootMem => exact .start (List.mem_map_of_mem rootMem)
  | step _ targetMem adjacent ih =>
    exact .step ih (List.mem_map_of_mem targetMem) ((edge _ _).trans adjacent)

theorem rooted_map (e : V ↪ W)
    {a : V → V → Bool} {b : W → W → Bool} (edge : ∀ i j, b (e i) (e j) = a i j)
    {vertices : List V} (rooted : Rooted a vertices) : Rooted b (vertices.map e) := by
  obtain ⟨root, hroot, visit⟩ := rooted
  refine ⟨e root, List.mem_map_of_mem hroot, ?_⟩
  intro target member
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp member
  exact walk_map e edge (visit old hold)

theorem attachment_map [DecidableEq V] [DecidableEq W] (e : V ↪ W)
    {a : V → V → Bool} {b : W → W → Bool} (edge : ∀ i j, b (e i) (e j) = a i j)
    {vertices : List V} (attached : Attachment a vertices) : Attachment b (vertices.map e) := by
  induction attached with
  | point vertex => exact .point (e vertex)
  | @attach graph vertex present connected _ ih =>
    let rest := graph.filter fun w => decide (w ≠ vertex)
    let mappedRest := (graph.map e).filter fun w => decide (w ≠ e vertex)
    have rest_eq : mappedRest = rest.map e := by
      unfold mappedRest rest
      rw [List.filter_map]
      have predicate : (fun w => decide (w ≠ e vertex)) ∘ (e : V → W) =
          (fun w => decide (w ≠ vertex)) := by
        funext w
        simp [Function.comp_def, e.injective.eq_iff]
      rw [predicate]
    have link_eq : mappedRest.filter (b (e vertex)) = (rest.filter (a vertex)).map e := by
      rw [rest_eq, List.filter_map]
      have predicate : b (e vertex) ∘ (e : V → W) = a vertex :=
        funext (fun w => edge vertex w)
      rw [predicate]
    apply Attachment.attach (e vertex) (List.mem_map_of_mem present)
    · change Rooted b (mappedRest.filter (b (e vertex)))
      rw [link_eq]
      exact rooted_map e edge connected
    · change Attachment b mappedRest
      rw [rest_eq]
      exact ih


end FairDivision.BF.Addendum.SmallThreeGraphMap
