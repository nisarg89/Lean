import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPorts

/-!
# The path edges of one PURIFY fanout comb

For a list of occurrences, each PURIFY gate is indexed by one occurrence.
Its input is the root for the first occurrence and the preceding gate's
continuation for later occurrences. The final continuation is the sink.
The path identity below is the incidence invariant needed for the global
one-consumer proof: every root/continuation wire appears exactly once as a
fanout-gate input or the terminal sink, in the list order.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FanoutPath

variable {α V : Type*}

/-- Each occurrence paired with the wire consumed by its PURIFY gate. -/
def edges (root : V) (cont : α → V) : List α → List (α × V)
  | [] => []
  | a :: tail => (a, root) :: edges (cont a) cont tail

/-- The one continuation wire left unused after all PURIFY gates. -/
def terminal (root : V) (cont : α → V) : List α → V
  | [] => root
  | a :: tail => terminal (cont a) cont tail

/-- Renaming path wires commutes with the finite edge list. -/
theorem edges_map {W : Type*} (f : V → W)
    (root : V) (cont : α → V) (occ : List α) :
    edges (f root) (fun a => f (cont a)) occ =
      (edges root cont occ).map (fun edge => (edge.1, f edge.2)) := by
  induction occ generalizing root with
  | nil => rfl
  | cons a tail ih =>
      simp [edges, ih]

/-- Renaming path wires commutes with its terminal continuation. -/
theorem terminal_map {W : Type*} (f : V → W)
    (root : V) (cont : α → V) (occ : List α) :
    terminal (f root) (fun a => f (cont a)) occ =
      f (terminal root cont occ) := by
  induction occ generalizing root with
  | nil => rfl
  | cons a tail ih =>
      simp [terminal, ih]

/-- Every listed occurrence indexes exactly one fanout gate. -/
theorem edges_keys (root : V) (cont : α → V) (occ : List α) :
    (edges root cont occ).map Prod.fst = occ := by
  induction occ generalizing root with
  | nil => rfl
  | cons a tail ih =>
      simp [edges, ih]

/-- Every root or continuation wire is consumed once by a fanout gate or
is the final sink leaf. This is an identity of ordered lists, so it does
not rely on a multiset cancellation or a hidden uniqueness assumption. -/
theorem edges_inputs_and_terminal
    (root : V) (cont : α → V) (occ : List α) :
    (edges root cont occ).map Prod.snd ++ [terminal root cont occ] =
      root :: occ.map cont := by
  induction occ generalizing root with
  | nil => rfl
  | cons a tail ih =>
      simp [edges, terminal, ih]

/-- Distinct continuation names and a fresh root make the exact
consumer-input list duplicate-free, including its terminal sink. -/
theorem edges_inputs_and_terminal_nodup
    (root : V) (cont : α → V) (occ : List α)
    (hocc : occ.Nodup) (hcont : Function.Injective cont)
    (hroot : ∀ a ∈ occ, root ≠ cont a) :
    ((edges root cont occ).map Prod.snd ++
      [terminal root cont occ]).Nodup := by
  rw [edges_inputs_and_terminal]
  apply List.nodup_cons.mpr
  constructor
  · intro hmem
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
    exact hroot a ha heq.symm
  · exact hocc.map hcont

/-- The wire consumed by one path gate is different from that gate's
own fresh continuation output. This follows from the duplicate-free order,
not from any assumption on circuit solutions. -/
theorem edge_input_ne_own_output
    (root : V) (cont : α → V) (occ : List α)
    (hcont : Function.Injective cont) :
    occ.Nodup →
    (∀ a ∈ occ, root ≠ cont a) →
    ∀ a input, (a, input) ∈ edges root cont occ → input ≠ cont a := by
  induction occ generalizing root with
  | nil =>
      intro _ _ a input hmem
      simp [edges] at hmem
  | cons b tail ih =>
      intro hnodup hroot a input hmem
      obtain ⟨hbnot, htail⟩ := List.nodup_cons.mp hnodup
      have hrootTail : ∀ x ∈ tail, cont b ≠ cont x := by
        intro x hx he
        have hbx : b = x := hcont he
        exact hbnot (hbx.symm ▸ hx)
      change (a, input) ∈ (b, root) :: edges (cont b) cont tail at hmem
      rcases List.mem_cons.mp hmem with hhead | hrest
      · have hab : a = b := congrArg Prod.fst hhead
        have hinput : input = root := congrArg Prod.snd hhead
        subst a
        subst input
        exact hroot b (by simp)
      · exact ih (root := cont b) htail hrootTail a input hrest

/-- No fanout gate is duplicated when the occurrence list is duplicate-free. -/
theorem edges_nodupKeys
    (root : V) (cont : α → V) (occ : List α)
    (hocc : occ.Nodup) :
    ((edges root cont occ).map Prod.fst).Nodup := by
  simpa [edges_keys] using hocc

end FanoutPath
end FairDivision.FE.Hardness
