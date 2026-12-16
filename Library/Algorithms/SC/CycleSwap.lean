import Algorithms.SC.CycleTerminal
import Algorithms.SC.SlideStep

/-! Every nonintegral feasible unit flow admits two opposite feasible
perturbations. The terminal changes are zero or one opposite pair. -/
noncomputable section
namespace SantaClaus
variable {V E : Type*} [DecidableEq V] [Fintype E]
  {N : UnitNetwork V E} {D : ℤ} {x : E → ℤ} {b : V → ℤ}

theorem FractionalCycle.sink_swap [DecidableEq E] (C : FractionalCycle N D x) :
    N.terminalSwap C.direction := by
  by_cases hzero : ∀ e, N.dst e = N.sink → C.direction e = 0
  · exact Or.inl hzero
  push Not at hzero
  obtain ⟨e,he,he'⟩ := hzero
  obtain ⟨f,hne,hf,hf'⟩ := N.other_terminal (C.conserved _) he he'
  have hdiff : C.direction f ≠ C.direction e :=
    fun hd => hne (C.terminal_unique hf he hd hf')
  have he₁ := (C.is_movable.2 e he').2
  have hf₁ := (C.is_movable.2 f hf').2
  have hrest (g : E) (hg : N.dst g = N.sink) (hne : g ≠ e) (hnf : g ≠ f) :
      C.direction g = 0 := by
    by_contra h
    have hg₁ := (C.is_movable.2 g h).2
    have h₁ : C.direction g ≠ C.direction e :=
      fun hh => hne (C.terminal_unique hg he hh h)
    have h₂ : C.direction g ≠ C.direction f :=
      fun hh => hnf (C.terminal_unique hg hf hh h)
    omega
  right
  rcases he₁ with hp|hm
  · exact ⟨e, f, hne.symm, he, hf, hp, by omega, hrest⟩
  · exact ⟨f, e, hne, hf, he, by omega, hm, fun g hg h₁ h₂ => hrest g hg h₂ h₁⟩

def UnitNetwork.exchangeConcave (N : UnitNetwork V E) (D : ℤ) (b : V → ℤ)
    (F : (E → ℤ) → ℝ) : Prop :=
  ∀ x z, N.feasible D b x → N.terminalSwap z →
    ∀ l r : ℤ, 0 < l → 0 < r →
      N.feasible D b (slide x z (-l)) → N.feasible D b (slide x z r) →
      min (F (slide x z (-l))) (F (slide x z r)) ≤ F x

end SantaClaus
