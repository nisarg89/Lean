import Algorithms.SC.UnitNetwork

/-! With denominator D, every fractional entry lies strictly between
two neighbouring integral values. Move to the first boundary and keep
all numerators in the same interval. -/
noncomputable section
namespace SantaClaus

variable {V E : Type*}

def movable (D : ℤ) (x z : E → ℤ) : Prop :=
  (∃ e, z e ≠ 0) ∧
  ∀ e, z e ≠ 0 → UnitNetwork.fractional D x e ∧ (z e = 1 ∨ z e = -1)

def slide (x z : E → ℤ) (t : ℤ) (e : E) : ℤ := x e + t * z e

def fractionalArcs [Fintype E] (D : ℤ) (x : E → ℤ) : Finset E :=
  Finset.univ.filter (fun e => 0 < x e ∧ x e < D)

variable {D : ℤ} {x z : E → ℤ}

theorem movable.neg (h : movable D x z) : movable D x (-z) := by
  obtain ⟨⟨e,he⟩,hs⟩ := h
  refine ⟨⟨e, by simpa using he⟩, fun f hf => ?_⟩
  have hf' : z f ≠ 0 := by simpa using hf
  obtain ⟨h₁,h₂⟩ := hs f hf'
  exact ⟨h₁, by rw [Pi.neg_apply]; omega⟩

theorem movable.endpoint [Fintype E] (h : movable D x z)
    (hc : ∀ e, 0 ≤ x e ∧ x e ≤ D) :
    ∃ t : ℤ, 0 < t ∧ t ≤ D ∧
      (∀ e, 0 ≤ slide x z t e ∧ slide x z t e ≤ D) ∧
      fractionalArcs D (slide x z t) ⊂ fractionalArcs D x := by
  let S := Finset.univ.filter fun e => z e ≠ 0
  let r (e : E) := if z e = 1 then D - x e else x e
  obtain ⟨⟨a,ha⟩,hs⟩ := h
  obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image S r
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨⟨hg₁,hg₂⟩,hg₃⟩ := hs g (Finset.mem_filter.mp hg).2
  have ht : 0 < r g ∧ r g ≤ D := by unfold r; split <;> omega
  refine ⟨r g, ht.1, ht.2, ?_, ?_, ?_⟩
  · intro e
    by_cases hz : z e = 0
    · simpa [slide, hz] using hc e
    have hle := hmin e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    obtain ⟨⟨h₁,h₂⟩,hp|hm⟩ := hs e hz
    · have : r e = D - x e := by simp [r, hp]
      rw [slide, hp, mul_one]
      omega
    · have : r e = x e := by simp [r, hm]
      rw [slide, hm, mul_neg_one]
      omega
  · intro e he
    by_cases hz : z e = 0
    · apply Finset.mem_filter.mpr
      simpa only [slide, hz, mul_zero, add_zero] using Finset.mem_filter.mp he
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs e hz).1⟩
  · intro hall
    have hh := (Finset.mem_filter.mp
      (hall (show g ∈ fractionalArcs D x from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁, hg₂⟩))).2
    rcases hg₃ with hp|hm
    · simp [slide, r, hp] at hh
    · simp [slide, r, hm] at hh

theorem UnitNetwork.net_slide [Fintype E] [DecidableEq V] (N : UnitNetwork V E)
    (x z : E → ℤ) (t : ℤ) (v : V) :
    N.net (slide x z t) v = N.net x v + t * N.net z v := by
  simp only [UnitNetwork.net, slide, add_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.mul_sum]

theorem slide_neg (x z : E → ℤ) (t : ℤ) : slide x (-z) t = slide x z (-t) := by
  funext e
  simp [slide]

end SantaClaus
