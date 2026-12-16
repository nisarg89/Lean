import SantaClaus.Hardness.ListRequests
import SantaClaus.Hardness.Grouping

/-! Uniform packets for arbitrary explicitly bounded list instances, including
the one-sided randomized compression oracle. -/
noncomputable section
namespace SantaClaus.ListRates


-- uses: grouping
theorem builder (B : ℕ) : Nonempty (ListRequests.MachineFor B) := by
  obtain ⟨M,D,C,_,hC,h⟩ := grouping B
  exact ⟨⟨M,D,C,hC,fun s hs t ht hk => (h s hs t ht hk).1⟩⟩

-- uses: grouping ListRequests.packet
theorem packet (α : ℕ → ℝ) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1)
    (hr₄ : PowerRounding (ε / (4 + ε))) (hr₆ : PowerRounding (ε / (6 + ε)))
    (hα : Factor α) (hf : PowerFactor α ε) (B : ℕ) :
    ∃ (M : Machine) (C : ℕ), ∀ s : Source, s.lists → 1 ≤ s.k → s.bounded B →
      ∃ w, Runs M s.bits w ((2:ℝ)^(C*(lg (2*s.V)+s.x^((s.a:ℝ)/(s.a+ε))))) ∧
        GroupDecision.Testable .agents α s.yes w := by
  obtain ⟨M,D,C,_,hC,h⟩ := grouping B
  let G : ListRequests.MachineFor B := ⟨M,D,C,hC,fun s hs t ht hk => (h s hs t ht hk).1⟩
  exact ListRequests.packet G he he' hr₄ hr₆ hα hf

end SantaClaus.ListRates
