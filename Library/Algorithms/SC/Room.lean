import Algorithms.SC.SlideStep

/-! The only positive step that lowers the fractional support is the
minimum of the residuals on the moving edges. Give stationary edges a
sentinel of one full unit. -/
noncomputable section
namespace SantaClaus
variable {V E : Type*} {D t : ℤ} {x z : E → ℤ}

def room (D a b : ℤ) := if b = 1 then D - a else if b = -1 then a else D

def roomQ (a b : ℚ) := if b = 1 then 1 - a else if b = -1 then a else 1

theorem room_fraction (h : 0 < D) (a b : ℤ) :
    (room D a b : ℚ) / D = roomQ ((a : ℚ) / D) b := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  by_cases h₁ : b = 1
  · simp [room,roomQ,h₁,sub_div,hd]
  by_cases h₂ : b = -1
  · norm_num [room,roomQ,h₂]
  have hb : (b : ℚ) ≠ -1 := by exact_mod_cast h₂
  simp [room,roomQ,h₁,h₂,hd,hb]

variable [DecidableEq V] [Fintype E] {N : UnitNetwork V E} {b : V → ℤ}

theorem room_minimum (hz : movable D x z) (ht : 0 < t ∧ t ≤ D)
    (hp : N.progress D b x (slide x z t)) :
    (∀ e, t ≤ room D (x e) (z e)) ∧ ∃ e, t = room D (x e) (z e) := by
  constructor
  · intro e
    have hh := hp.1.2.1 e
    by_cases he : z e = 0
    · simpa [room,he] using ht.2
    rcases (hz.2 e he).2 with h|h <;> simp [room,slide,h] at hh ⊢ <;> omega
  · obtain ⟨e,he,hn⟩ := Finset.exists_of_ssubset hp.2.1
    simp only [fractionalArcs,Finset.mem_filter,Finset.mem_univ,true_and] at he hn
    have hh := hp.1.2.1 e
    have hne : z e ≠ 0 := by intro h; exact hn (by simpa [slide,h] using he)
    refine ⟨e,?_⟩
    rcases (hz.2 e hne).2 with h|h <;> simp [room,slide,h] at hh hn ⊢ <;> omega

theorem roomQ_minimum (hz : movable D x z) (ht : 0 < t ∧ t ≤ D)
    (hp : N.progress D b x (slide x z t)) :
    (∀ e, (t : ℚ) / D ≤ roomQ ((x e : ℚ) / D) (z e)) ∧
      ∃ e, (t : ℚ) / D = roomQ ((x e : ℚ) / D) (z e) := by
  obtain ⟨hle,e,he⟩ := room_minimum hz ht hp
  have hd : (0 : ℚ) < D := by exact_mod_cast hp.1.1
  simp only [← room_fraction hp.1.1]
  exact ⟨fun i => (div_le_div_iff_of_pos_right hd).2 (by exact_mod_cast hle i),
    e,by rw [he]⟩

end SantaClaus
