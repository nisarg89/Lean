import SantaClaus.Algorithm.SelectionLoad
import SantaClaus.Algorithm.SelectionValue

/-! Verification of the serialized exchange result. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.PathSplit
variable {s : ExchangeInput}

def ExchangeSelection.output (a : ExchangeSelection s) : Word :=
  pack [pack (a.P.map (trailBits s)), setBitsSC a.E, setBitsSC a.agents,
    pack (a.paths.map fun t => pack [ratBits t.1, trailBits s t.2])]

theorem ExchangeSelection.output_ok (a : ExchangeSelection s) : exchangeSpec s a.output := by
  obtain ⟨hE,hR,hX⟩ := chosen_labels a.feasible a.supported a.E a.positive
  exact ⟨a.P,a.E,a.agents,a.paths,rfl,a.initial,a.ends,a.covers,hE,hR,hX,
    a.valid,a.value,a.load⟩

theorem exchange_exists (s : ExchangeInput) (ha : 1 ≤ opt s.I)
    (hn : ¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none) :
    ∃ w, exchangeSpec s w := by
  obtain ⟨T,L,h,b,ht⟩ := tree_with_paths s ha hn
  obtain ⟨a,_,_⟩ := ExchangeSelection.exists_of_flow T L h b ht
  exact ⟨a.output,a.output_ok⟩

end SantaClaus
