import FairDivision.Definitions

/-! Ordered indivisible items and deletion witnesses for the BF addendum. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

/-- The items in a half-open interval of the fixed item order. -/
def itemInterval (m a b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun g => a ≤ g.val ∧ g.val < b

/-- A bundle is a union of at most `r` intervals. The empty union is allowed. -/
def HasAtMostIntervals {m : ℕ} (r : ℕ) (B : Finset (Fin m)) : Prop :=
  ∃ I : Finset (ℕ × ℕ), I.card ≤ r ∧ B = I.biUnion (fun ab => itemInterval m ab.1 ab.2)

def IsIntervalConnected {n m : ℕ} (r : ℕ) (A : Allocation n m) : Prop :=
  ∀ i, HasAtMostIntervals r (bundle A i)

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

end FairDivision.BF.Addendum
