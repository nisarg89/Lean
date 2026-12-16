import Algorithms.SC.Residual

/-! Feasible opposite perturbations of a unit flow, with the same net
demands and denominator. Both extremes have smaller fractional support. -/
noncomputable section
namespace SantaClaus
variable {V E : Type*} [DecidableEq V] [Fintype E]
  {N : UnitNetwork V E} {D : ℤ} {x z : E → ℤ} {b : V → ℤ}

def UnitNetwork.progress (N : UnitNetwork V E) (D : ℤ) (b : V → ℤ) (x y : E → ℤ) : Prop :=
  N.feasible D b y ∧ fractionalArcs D y ⊂ fractionalArcs D x ∧
    ∀ e, ¬ UnitNetwork.fractional D x e → y e = x e

theorem slide_extremes (hx : N.feasible D b x) (hz : movable D x z)
    (hc : ∀ v, N.net z v = 0) :
    ∃ l r : ℤ, 0 < l ∧ l ≤ D ∧ 0 < r ∧ r ≤ D ∧
      N.progress D b x (slide x z (-l)) ∧ N.progress D b x (slide x z r) := by
  obtain ⟨l,hl,hl',hcl,hfl⟩ := hz.neg.endpoint hx.2.1
  obtain ⟨r,hr,hr',hcr,hfr⟩ := hz.endpoint hx.2.1
  rw [slide_neg] at hcl hfl
  have hnet (t : ℤ) (v : V) : N.net (slide x z t) v = D * b v := by
    rw [N.net_slide, hc, mul_zero, add_zero, hx.2.2]
  have hfix (t : ℤ) (e : E) (he : ¬ UnitNetwork.fractional D x e) : slide x z t e = x e := by
    have h₀ : z e = 0 := by
      by_contra hne
      exact he (hz.2 e hne).1
    simp [slide, h₀]
  exact ⟨l,r,hl,hl',hr,hr', ⟨⟨hx.1,hcl,hnet _⟩,hfl,hfix _⟩,
    ⟨⟨hx.1,hcr,hnet _⟩,hfr,hfix _⟩⟩

end SantaClaus
