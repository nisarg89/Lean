import SantaClaus.Gap.SparseLayout
import SantaClaus.Gap.SteinerCosts

/-! A matrix plan is indexed by naturals so that a single program can
address every payload entry before the dimension bounds are known. -/
noncomputable section
namespace SantaClaus

structure MatrixPlan where
  J : ℕ
  d : ℕ
  P : ℕ
  count : ℕ → ℕ
  row : ℕ → ℕ → ℕ
  col : ℕ → ℕ → ℕ
  cell : ℕ → ℕ → ℕ → ℕ → ℕ → CodeField

namespace MatrixPlan
variable (A : MatrixPlan)

structure Axis (u : ℕ → ℕ → ℕ) : Prop where
  bound : ∀ i < A.J, ∀ j < A.d, u i j < A.P
  inj : ∀ i < A.J, ∀ j < A.d, ∀ k < A.d, u i j = u i k → j = k

structure Correct : Prop where
  upper : A.P ≤ A.J*(A.d+2)
  rows : A.Axis A.row
  cols : A.Axis A.col
  support : ∀ i < A.J, ∀ k < A.count i, ∀ x < A.P, ∀ y < A.P,
    ∀ t, A.cell i k x y t ≠ 0 → (∃ j < A.d, A.row i j = x) ∧ (∃ j < A.d, A.col i j = y)

def Satisfiable (k : ℕ) := ∃ f : ℕ → ℕ, (∀ i < A.J, f i < A.count i) ∧
  ∀ x < A.P, ∀ y < A.P, ∀ t < k,
    (∑ i ∈ Finset.range A.J, A.cell i (f i) x y t) = 0

variable {A}
def Axis.coord {u : ℕ → ℕ → ℕ} (hu : A.Axis u) (i : Fin A.J) (j : Fin A.d) : Fin A.P :=
  ⟨u i j,hu.bound i i.isLt j j.isLt⟩

theorem Axis.injective {u : ℕ → ℕ → ℕ} (hu : A.Axis u) (i : Fin A.J) :
    Function.Injective (hu.coord i) := by
  intro j k he
  exact Fin.ext (hu.inj i i.isLt j j.isLt k k.isLt (congrArg Fin.val he))

variable (p : CodePair) (h : A.Correct)

def value (A : MatrixPlan) (i k x y : ℕ) : Symbols p.r :=
  p.encodeLinear (fun t => A.cell i k x y t)

private theorem restrictValue (i : Fin A.J) (k : Fin (A.count i)) (x y : Fin A.P)
    (hv : A.value p i k x y ≠ 0) :
    x ∈ Set.range (h.rows.coord i) ∧ y ∈ Set.range (h.cols.coord i) := by
  have ht : ∃ t : Fin p.k, A.cell i k x y t ≠ 0 := by
    by_contra! hzero
    apply hv
    unfold value
    rw [show (fun t : Fin p.k => A.cell i k x y t) = 0 from funext hzero, map_zero]
  obtain ⟨t,ht⟩ := ht
  obtain ⟨⟨j,hj,ej⟩,⟨l,hl,el⟩⟩ := h.support i i.isLt k k.isLt x x.isLt y y.isLt t ht
  exact ⟨⟨⟨j,hj⟩, Fin.ext ej⟩, ⟨⟨l,hl⟩, Fin.ext el⟩⟩

def layout : SparseLayout p A.J A.d A.P where
  count := fun i => A.count i
  row := h.rows.coord
  col := h.cols.coord
  rowInj := h.rows.injective
  colInj := h.cols.injective
  matrix := fun i k x y => A.value p i k x y
  coded := fun _ _ _ _ => p.encode_mem _
  support := restrictValue p h
  bound := h.upper

private theorem sum_iff (hp : p.Good) (f : ℕ → ℕ) (x y : Fin A.P) :
    (∑ i : Fin A.J, A.value p i (f i) x y) = 0 ↔
       ∀ t < p.k, (∑ i ∈ Finset.range A.J, A.cell i (f i) x y t) = 0 := by
  unfold value
  rw [← map_sum]
  have hi (v : Symbols p.k) : p.encodeLinear v = 0 ↔ v = 0 :=
    ⟨fun he => p.encode_injective hp (he.trans (map_zero _).symm),
      fun he => by rw [he,map_zero]⟩
  rw [hi,funext_iff]
  simp only [Finset.sum_apply,Pi.zero_apply]
  constructor
  · intro he t ht
    rw [← Fin.sum_univ_eq_sum_range]
    exact he ⟨t,ht⟩
  · intro he t
    simpa only [← Fin.sum_univ_eq_sum_range] using he t t.isLt

theorem satisfiable_iff (hp : p.Good) :
    A.Satisfiable p.k ↔ ((layout p h).network hp).hasZero := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨fun i => ⟨f i,hf i i.isLt⟩,?_⟩
    funext x y
    rw [Finset.sum_apply,Finset.sum_apply]
    exact (sum_iff p hp f x y).mpr (he x x.isLt y y.isLt)
  · rintro ⟨u,hu⟩
    let f (i : ℕ) := if hi : i < A.J then (u ⟨i,hi⟩).val else 0
    have he (i : Fin A.J) : f i = (u i).val := dite_eq_left i.isLt
    refine ⟨f,?_,?_⟩
    · intro i hi
      rw [show f i = (u ⟨i,hi⟩).val from he ⟨i,hi⟩]
      exact (u ⟨i,hi⟩).isLt
    · intro a ha b hb
      let x : Fin A.P := ⟨a,ha⟩
      let y : Fin A.P := ⟨b,hb⟩
      apply (sum_iff p hp f x y).mp
      have eq := congrFun (congrFun hu x) y
      rw [Finset.sum_apply,Finset.sum_apply] at eq
      simp_rw [he]
      exact eq

end MatrixPlan
end SantaClaus
