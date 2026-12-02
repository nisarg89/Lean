import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-! Adjacency of the faithful threshold intervals `J(B)` needed for the `hJ` hypothesis of
`thresholdSet_nonempty_of_small_rank`. `FaithfulAdjacent` is stated as an explicit Prop and
is not assumed. It follows from the exchange-core input `ExchangeCore`, which says that the
intersection of two exchange-adjacent rank-`q` sets is admissible. A small instance on
three items shows that `ExchangeCore` cannot be dropped. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineAdjacentJ

open scoped ENat

variable {Item : Type*}

/-- The faithful threshold interval `J(B)`: the interval between the least and greatest
`value` of the admissible one-element deletions of `B`. -/
def faithfulJ (value : Set Item → ℝ) (twoIntervals : Set Item → Prop) (base : Set Item) :
    Set ℝ :=
  Set.Icc (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
    (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))

/-- The adjacency property required by `hJ`: rank-`q` sets differing by one exchange have
meeting faithful intervals. -/
def FaithfulAdjacent (value : Set Item → ℝ) (twoIntervals : Set Item → Prop) (q : ℕ) : Prop :=
  ∀ first second : Set Item, first.encard = (q : ℕ∞) → second.encard = (q : ℕ∞) →
    (first \ second).encard = 1 → (second \ first).encard = 1 →
    (faithfulJ value twoIntervals first ∩ faithfulJ value twoIntervals second).Nonempty

/-- The realizability input: the intersection of two exchange-adjacent rank-`q` sets has at
most two intervals. -/
def ExchangeCore (twoIntervals : Set Item → Prop) (q : ℕ) : Prop :=
  ∀ first second : Set Item, first.encard = (q : ℕ∞) → second.encard = (q : ℕ∞) →
    (first \ second).encard = 1 → (second \ first).encard = 1 → twoIntervals (first ∩ second)

private theorem deleted_eq_inter {first second : Set Item} {a : Item}
    (h : first \ second = {a}) : first \ {a} = first ∩ second := by
  ext x
  have hx := Set.ext_iff.mp h x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff] at hx ⊢
  constructor
  · rintro ⟨hf, hxa⟩
    exact ⟨hf, by_contra fun hs => hxa (hx.mp ⟨hf, hs⟩)⟩
  · rintro ⟨hf, hs⟩
    exact ⟨hf, fun hxa => (hx.mpr hxa).2 hs⟩

private theorem value_mem_faithfulJ [Finite Item] (value : Set Item → ℝ)
    (twoIntervals : Set Item → Prop) {base inter : Set Item} {e : Item} (he : e ∈ base)
    (hdel : base \ {e} = inter) (htwo : twoIntervals inter) :
    value inter ∈ faithfulJ value twoIntervals base := by
  have finiteImage : (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧
      twoIntervals deleted}).Finite := by
    refine Set.Finite.image value (Set.Finite.subset (Set.finite_range fun e : Item => base \ {e})
      ?_)
    rintro deleted ⟨e, _, hdel', _⟩
    exact ⟨e, hdel'.symm⟩
  have hmem : value inter ∈ value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧
      twoIntervals deleted} :=
    ⟨inter, ⟨e, he, hdel.symm, htwo⟩, rfl⟩
  exact ⟨csInf_le finiteImage.bddBelow hmem, le_csSup finiteImage.bddAbove hmem⟩

/-- Exchange-core input implies the adjacency Prop `FaithfulAdjacent`. -/
theorem faithfulAdjacent_of_exchangeCore [Finite Item] (value : Set Item → ℝ)
    (twoIntervals : Set Item → Prop) (q : ℕ) (core : ExchangeCore twoIntervals q) :
    FaithfulAdjacent value twoIntervals q := by
  intro first second hfirst hsecond hfs hsf
  obtain ⟨a, ha⟩ := Set.encard_eq_one.mp hfs
  obtain ⟨b, hb⟩ := Set.encard_eq_one.mp hsf
  have haF : a ∈ first := by
    have : a ∈ first \ second := by
      rw [ha]
      exact Set.mem_singleton a
    exact this.1
  have hbS : b ∈ second := by
    have : b ∈ second \ first := by
      rw [hb]
      exact Set.mem_singleton b
    exact this.1
  have hI := core first second hfirst hsecond hfs hsf
  have hdelS : second \ {b} = first ∩ second := by
    rw [Set.inter_comm]
    exact deleted_eq_inter hb
  have hF := value_mem_faithfulJ value twoIntervals haF (deleted_eq_inter ha) hI
  have hS := value_mem_faithfulJ value twoIntervals hbS hdelS hI
  exact ⟨value (first ∩ second), hF, hS⟩

/-- Positive small case: if every set is admissible, the exchange core holds for every `q`,
so `FaithfulAdjacent` holds on three items. -/
example (value : Set (Fin 3) → ℝ) :
    FaithfulAdjacent value (fun _ => True) 2 :=
  faithfulAdjacent_of_exchangeCore value (fun _ => True) 2 (fun _ _ _ _ _ _ => trivial)

/-- Negative small case on three items with `q = 2`. Every pair is admissible, but the
singleton `{2}` is not, so the exchange `{0,2} ↔ {1,2}` has empty intersection of faithful
intervals. Hence `ExchangeCore` cannot be dropped. -/
noncomputable def counterValue : Set (Fin 3) → ℝ := fun C => by
  classical
  exact if (1 : Fin 3) ∈ C then 1 else 0

def counterTwo : Set (Fin 3) → Prop := fun C => C ≠ {2}

theorem not_faithfulAdjacent_counterexample :
    ¬ FaithfulAdjacent counterValue counterTwo 2 := by
  intro h
  have pair02 : ({0, 2} : Set (Fin 3)).encard = (2 : ℕ∞) := Set.encard_pair (by decide)
  have pair12 : ({1, 2} : Set (Fin 3)).encard = (2 : ℕ∞) := Set.encard_pair (by decide)
  have diff01 : ({0, 2} \ {1, 2} : Set (Fin 3)).encard = 1 :=
    Set.encard_eq_one.mpr ⟨0, by ext x; fin_cases x <;> simp⟩
  have diff10 : ({1, 2} \ {0, 2} : Set (Fin 3)).encard = 1 :=
    Set.encard_eq_one.mpr ⟨1, by ext x; fin_cases x <;> simp⟩
  have img02 : counterValue '' {deleted | ∃ e ∈ ({0, 2} : Set (Fin 3)),
      deleted = {0, 2} \ {e} ∧ counterTwo deleted} = {0} := by
    ext r
    constructor
    · rintro ⟨C, ⟨e, he, rfl, htw⟩, rfl⟩
      rcases he with rfl | he
      · exfalso
        apply htw
        ext x; fin_cases x <;> simp
      · have he' : e = 2 := he
        subst he'
        have : ({0, 2} \ {2} : Set (Fin 3)) = {0} := by ext x; fin_cases x <;> simp
        rw [this]
        simp [counterValue]
    · rintro rfl
      refine ⟨{0}, ⟨2, by simp, ?_, ?_⟩, by simp [counterValue]⟩
      · ext x; fin_cases x <;> simp
      · intro h0; have := congrArg (fun S : Set (Fin 3) => (0 : Fin 3) ∈ S) h0
        simp at this
  have img12 : counterValue '' {deleted | ∃ e ∈ ({1, 2} : Set (Fin 3)),
      deleted = {1, 2} \ {e} ∧ counterTwo deleted} = {1} := by
    ext r
    constructor
    · rintro ⟨C, ⟨e, he, rfl, htw⟩, rfl⟩
      rcases he with rfl | he
      · have : ({1, 2} \ {1} : Set (Fin 3)) = {2} := by ext x; fin_cases x <;> simp
        exfalso
        apply htw
        rw [this]
      · have he' : e = 2 := he
        subst he'
        have : ({1, 2} \ {2} : Set (Fin 3)) = {1} := by ext x; fin_cases x <;> simp
        rw [this]
        simp [counterValue]
    · rintro rfl
      refine ⟨{1}, ⟨2, by simp, ?_, ?_⟩, by simp [counterValue]⟩
      · ext x; fin_cases x <;> simp
      · intro h1; have := congrArg (fun S : Set (Fin 3) => (1 : Fin 3) ∈ S) h1
        simp at this
  obtain ⟨t, ht1, ht2⟩ := h {0, 2} {1, 2} pair02 pair12 diff01 diff10
  unfold faithfulJ at ht1 ht2
  rw [img02, csInf_singleton, csSup_singleton] at ht1
  rw [img12, csInf_singleton, csSup_singleton] at ht2
  linarith [ht1.1, ht1.2, ht2.1, ht2.2]


end BalancedFairDivision.Addendum.IdenticalHeadlineAdjacentJ
