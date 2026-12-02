import FairDivision.Definitions

/-! Envy comparisons under deletions on both sides. -/

set_option autoImplicit false

namespace FairDivision

def CanDelete {m : ℕ} (k : ℕ) (D B : Finset (Fin m)) : Prop :=
  D ⊆ B ∧ D.card ≤ k

/-- EF with a separate budget of `k` deletions on each side. -/
def IsEFkk {n m : ℕ} (k : ℕ) (v : Fin n → Finset (Fin m) → ℝ)
    (A : Allocation n m) : Prop :=
  ∀ i j, ∃ C G : Finset (Fin m),
    CanDelete k C (bundle A i) ∧ CanDelete k G (bundle A j) ∧
    v i (bundle A j \ G) ≤ v i (bundle A i \ C)

/-- Each residual witness must belong to the prescribed query family. -/
def IsEFkkWithWitnesses {n m : ℕ} (k : ℕ) (allowed : Finset (Fin m) → Prop)
    (v : Fin n → Finset (Fin m) → ℝ) (A : Allocation n m) : Prop :=
  ∀ i j, ∃ C G : Finset (Fin m),
    CanDelete k C (bundle A i) ∧ CanDelete k G (bundle A j) ∧
    allowed (bundle A i \ C) ∧ allowed (bundle A j \ G) ∧
    v i (bundle A j \ G) ≤ v i (bundle A i \ C)

theorem isEFkk_one_iff {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (A : Allocation n m) : IsEFkk 1 v A ↔ IsEF11 v A :=
  Iff.rfl

theorem IsEFkkWithWitnesses.isEFkk {n m k : ℕ} {allowed : Finset (Fin m) → Prop}
    {v : Fin n → Finset (Fin m) → ℝ} {A : Allocation n m}
    (h : IsEFkkWithWitnesses k allowed v A) : IsEFkk k v A := by
  intro i j
  obtain ⟨C, G, hC, hG, _, _, hval⟩ := h i j
  exact ⟨C, G, hC, hG, hval⟩

end FairDivision
