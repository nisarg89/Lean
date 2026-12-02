import FairDivision.Definitions

/-! Finite bundles in a fixed linear order. -/

set_option autoImplicit false

namespace FairDivision

/-- The items in a half-open interval of the fixed item order. -/
def itemInterval (m a b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun g => a ≤ g.val ∧ g.val < b

/-- A bundle is a union of at most `r` intervals. The empty union is allowed. -/
def HasAtMostIntervals {m : ℕ} (r : ℕ) (B : Finset (Fin m)) : Prop :=
  ∃ I : Finset (ℕ × ℕ), I.card ≤ r ∧ B = I.biUnion (fun ab => itemInterval m ab.1 ab.2)

def IsIntervalConnected {n m : ℕ} (r : ℕ) (A : Allocation n m) : Prop :=
  ∀ i, HasAtMostIntervals r (bundle A i)

theorem hasAtMostIntervals_of_card_le {m r : ℕ} {B : Finset (Fin m)}
    (h : B.card ≤ r) : HasAtMostIntervals r B := by
  let encode (g : Fin m) : ℕ × ℕ := (g.val, g.val + 1)
  refine ⟨B.image encode, Finset.card_image_le.trans h, ?_⟩
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_image, itemInterval, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hg
    exact ⟨encode g, ⟨g, hg, rfl⟩, le_rfl, Nat.lt_succ_self _⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, h₁, h₂⟩
    have hgj : g = j := Fin.ext (by
      change j.val ≤ g.val at h₁
      change g.val < j.val + 1 at h₂
      omega)
    exact hgj.symm ▸ hj

end FairDivision
