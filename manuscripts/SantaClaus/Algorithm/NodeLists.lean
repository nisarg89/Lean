import SantaClaus.Algorithm.ExpectedTree

/-! Enumerate selected occurrences in depth-first order. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

variable {α β : Type*} {n : ℕ} {s : ExchangeInput}

def branches (f : Fin n → List α) : List α := (List.ofFn f).flatten

theorem mem_branches (f : Fin n → List α) (a : α) : a ∈ branches f ↔ ∃ i, a ∈ f i := by
  rw [branches, List.mem_flatten]
  constructor
  · rintro ⟨v,hv,ha⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨i,ha⟩
  · rintro ⟨i,hi⟩
    exact ⟨f i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩

theorem branches_sum [AddCommMonoid β] (f : Fin n → List α) (q : α → β) :
    ((branches f).map q).sum = ∑ i, ((f i).map q).sum := by
  simp only [branches, List.map_flatten, List.sum_flatten, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]

theorem branches_prod [CommMonoid β] (f : Fin n → List α) (q : α → β) :
    ((branches f).map q).prod = ∏ i, ((f i).map q).prod := by
  simp only [branches, List.map_flatten, List.prod_flatten, List.map_ofFn,
    List.prod_ofFn, Function.comp_apply]

def enabled (x : ℝ) (L : List α) : List α := if x = 1 then L else []

def subtreeNodes (p : CoinPlan s) (u : History s) : ℕ → List (History s)
  | 0 => [u]
  | k+1 => u :: branches (fun j => enabled (p u j) (subtreeNodes p (j :: u) k))

def forestNodes (x : Agent s → ℝ) (p : CoinPlan s) : List (History s) :=
  branches fun i => enabled (x i) (subtreeNodes p [i] (s.h-1))

end SantaClaus
