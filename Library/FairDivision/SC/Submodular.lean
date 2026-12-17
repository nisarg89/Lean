import FairDivision.SC.Model

/-! Rational monotone submodular Santa Claus with the additive model's partial allocations. -/

namespace SantaClaus

/-- A normalized valuation satisfying diminishing returns on fresh goods. -/
structure SMValuation (m : ℕ) where
  v : Finset (Fin m) → ℚ
  empty : v ∅ = 0
  monotone : ∀ ⦃S T⦄, S ⊆ T → v S ≤ v T
  diminishing : ∀ ⦃S T : Finset (Fin m)⦄ ⦃g : Fin m⦄, S ⊆ T → g ∉ T →
    v (insert g T) - v T ≤ v (insert g S) - v S

instance {m : ℕ} : CoeFun (SMValuation m) (fun _ => Finset (Fin m) → ℚ) :=
  ⟨SMValuation.v⟩

def IsSMValuation {m : ℕ} (v : Finset (Fin m) → ℚ) : Prop :=
  v ∅ = 0 ∧ (∀ ⦃S T⦄, S ⊆ T → v S ≤ v T) ∧
    ∀ ⦃S T : Finset (Fin m)⦄ ⦃g : Fin m⦄, S ⊆ T → g ∉ T →
      v (insert g T) - v T ≤ v (insert g S) - v S

def SMValuation.ofLaws {m : ℕ} (v : Finset (Fin m) → ℚ) (h : IsSMValuation v) :
    SMValuation m := ⟨v, h.1, h.2.1, h.2.2⟩

structure SMInst where
  n : ℕ
  m : ℕ
  B : ℕ
  hn : 0 < n
  valuation : Fin n → SMValuation m
  bits_le : ∀ i S, (ratBits (valuation i S)).length ≤ B

def SMInst.v (I : SMInst) (i : Fin I.n) (S : Finset (Fin I.m)) : ℚ :=
  I.valuation i S

abbrev SMAlloc (I : SMInst) := Fin I.m → Option (Fin I.n)

def smBundle (I : SMInst) (a : SMAlloc I) (i : Fin I.n) : Finset (Fin I.m) :=
  Finset.univ.filter (fun g => a g = some i)

noncomputable def smScore (I : SMInst) (a : SMAlloc I) : ℚ :=
  Finset.univ.inf' ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ (fun i => I.v i (smBundle I a i))

noncomputable def smOpt (I : SMInst) : ℚ :=
  Finset.univ.sup' ⟨fun _ => none, Finset.mem_univ _⟩ (smScore I)

def smOut (I : SMInst) (a : SMAlloc I) : Word :=
  tab fun g : Fin I.m => natBits ((a g).elim 0 fun i => i.val + 1)

theorem SMValuation.nonneg {m : ℕ} (f : SMValuation m) (S : Finset (Fin m)) :
    0 ≤ f S := by
  have h := f.monotone (Finset.empty_subset S)
  rwa [f.empty] at h

theorem smBundle_disjoint (I : SMInst) (a : SMAlloc I) {i j : Fin I.n} (h : i ≠ j) :
    Disjoint (smBundle I a i) (smBundle I a j) := by
  rw [Finset.disjoint_left]
  intro g hi hj
  have hgi : a g = some i := (Finset.mem_filter.mp hi).2
  have hgj : a g = some j := (Finset.mem_filter.mp hj).2
  exact h (Option.some.inj (hgi.symm.trans hgj))

theorem smScore_le (I : SMInst) (a : SMAlloc I) (i : Fin I.n) :
    smScore I a ≤ I.v i (smBundle I a i) := by
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem le_smScore_iff (I : SMInst) (a : SMAlloc I) (q : ℚ) :
    q ≤ smScore I a ↔ ∀ i, q ≤ I.v i (smBundle I a i) := by
  constructor
  · exact fun h i => h.trans (smScore_le I a i)
  · exact fun h => (Finset.le_inf'_iff _ _).2 fun i _ => h i

theorem smScore_le_smOpt (I : SMInst) (a : SMAlloc I) : smScore I a ≤ smOpt I := by
  exact Finset.le_sup' (smScore I) (Finset.mem_univ a)

theorem smOpt_attained (I : SMInst) : ∃ a : SMAlloc I, smScore I a = smOpt I := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    ⟨fun _ => none, Finset.mem_univ _⟩ (smScore I)
  exact ⟨a, ha.symm⟩

theorem smOpt_nonneg (I : SMInst) : 0 ≤ smOpt I := by
  let a : SMAlloc I := fun _ => none
  apply le_trans _ (smScore_le_smOpt I a)
  exact (le_smScore_iff I a 0).2 fun i => (I.valuation i).nonneg (smBundle I a i)

end SantaClaus
