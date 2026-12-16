import Algorithms.SC.CycleSwap

/-! A rounding trace records the signed perturbation at every iteration.
At most one iteration per initially fractional arc is needed. -/
noncomputable section
namespace SantaClaus
variable {V E : Type*} [DecidableEq V] [Fintype E]

inductive CycleTrace (N : UnitNetwork V E) (D : ℤ) (b : V → ℤ) (F : (E → ℤ) → ℝ) :
    (E → ℤ) → (E → ℤ) → ℕ → Prop
  | done (x : E → ℤ) : CycleTrace N D b F x x 0
  | step {x y z : E → ℤ} {k : ℕ} {t : ℤ}
      (hz : movable D x z) (hc : ∀ v, N.net z v = 0) (ht : N.terminalSwap z)
      (ht' : t ≠ 0 ∧ -D ≤ t ∧ t ≤ D)
      (hp : N.progress D b x (slide x z t)) (hf : F (slide x z t) ≤ F x)
      (tail : CycleTrace N D b F (slide x z t) y k) : CycleTrace N D b F x y (k+1)

theorem integral_rounding [Fintype V] {N : UnitNetwork V E} {D : ℤ}
    {b : V → ℤ} {x : E → ℤ} {F : (E → ℤ) → ℝ}
    (hx : N.feasible D b x) (hf : N.exchangeConcave D b F) :
    ∃ (y : E → ℤ) (k : ℕ), k ≤ (fractionalArcs D x).card ∧ CycleTrace N D b F x y k ∧
      N.feasible D b y ∧ (∀ e, y e = 0 ∨ y e = D) ∧
      (∀ e, ¬UnitNetwork.fractional D x e → y e = x e) ∧ F y ≤ F x := by
  classical
  induction x using WellFounded.induction (measure fun x : E → ℤ => (fractionalArcs D x).card).wf with
  | h x ih =>
    by_cases h : ∃ e, UnitNetwork.fractional D x e
    · obtain ⟨e,he⟩ := h
      obtain ⟨C,_⟩ := fractional_cycle_exists hx he
      obtain ⟨l,r,hl,hl',hr,hr',hL,hR⟩ := slide_extremes hx C.is_movable C.conserved
      have hm := hf x C.direction hx C.sink_swap l r hl hr hL.1 hR.1
      have ht : ∃ t : ℤ, (t ≠ 0 ∧ -D ≤ t ∧ t ≤ D) ∧
          N.progress D b x (slide x C.direction t) ∧ F (slide x C.direction t) ≤ F x := by
        rcases min_le_iff.mp hm with hh|hh
        · exact ⟨-l, by omega, hL, hh⟩
        · exact ⟨r, by omega, hR, hh⟩
      obtain ⟨t,ht,hp,hf'⟩ := ht
      have hlt := Finset.card_lt_card hp.2.1
      obtain ⟨y,k,hk,htrace,hy,hint,hfix,hval⟩ := ih _ hlt hp.1
      refine ⟨y,k+1,by omega,
        .step C.is_movable C.conserved C.sink_swap ht hp hf' htrace,
        hy, hint, ?_, hval.trans hf'⟩
      intro e he
      have hxe := hp.2.2 e he
      exact (hfix e (by unfold UnitNetwork.fractional; rw [hxe]; exact he)).trans hxe
    · refine ⟨x,0,Nat.zero_le _,.done x,hx,?_,fun _ _ => rfl,le_rfl⟩
      intro e
      have h₀ : ¬UnitNetwork.fractional D x e := fun he => h ⟨e,he⟩
      have hb := hx.2.1 e
      unfold UnitNetwork.fractional at h₀
      omega

end SantaClaus
