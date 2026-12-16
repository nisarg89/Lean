import SantaClaus.Appendix.Capped
import Lax109476.LinearProgram

/-! The feasibility test at threshold T as a bounded, always feasible
rational LP. Variable zero is the common level. The remaining variables
are shares in row-major order. Row zero caps the common level by T.
The next m rows are capacities and the final n rows are utilities. -/
noncomputable section
namespace SantaClaus.Capped
open Lax109476.LinearProgram

abbrev Primal (I : Inst) := Fin (I.n * I.m + 1) → ℚ

variable (I : Inst) (T : ℚ)

def cell (i : Fin I.n) (g : Fin I.m) : Fin (I.n * I.m + 1) :=
  (finProdFinEquiv (i, g)).succ

def readShares (y : Primal I) : SharesSC I := fun i g => y (cell I i g)

def vector (z : ℚ) (x : SharesSC I) : Primal I :=
  Fin.cases z fun j =>
    let a := finProdFinEquiv.symm j
    x a.1 a.2

def coefficients (r : Fin I.m ⊕ Fin I.n) : Primal I :=
  Sum.elim
    (fun g => vector I 0 (fun _ h => if h = g then 1 else 0))
    (fun i => vector I 1 (fun j g => if j = i then -min T (I.v i g) else 0)) r

def program : Lax109476.LinearProgram.Program ℚ (I.m + I.n + 1) (I.n * I.m + 1) where
  A := Fin.cases (vector I 1 (fun _ _ => 0))
    (fun r => coefficients I T (finSumFinEquiv.symm r))
  b := Fin.cases T (fun r => Sum.elim (fun _ => 1) (fun _ => 0) (finSumFinEquiv.symm r))
  c := vector I 1 (fun _ _ => 0)

theorem read_vector (z : ℚ) (x : SharesSC I) :
    (vector I z x) 0 = z ∧ readShares I (vector I z x) = x := by
  refine ⟨Fin.cases_zero, ?_⟩
  funext i g
  simp only [readShares, vector, cell, Fin.cases_succ, Equiv.symm_apply_apply]

theorem sum_vector (z : ℚ) (x : SharesSC I) (y : Primal I) :
    (∑ j, vector I z x j * y j) =
      z * y 0 + ∑ i, ∑ g, x i g * readShares I y i g := by
  rw [Fin.sum_univ_succ]
  simp only [vector, Fin.cases_succ, Fin.cases_zero]
  congr 1
  rw [← Equiv.sum_comp (finProdFinEquiv (m := I.n) (n := I.m)), Fintype.sum_prod_type]
  simp [readShares, cell]

theorem nonneg_vector (y : Primal I) :
    (∀ j, 0 ≤ y j) ↔ 0 ≤ y 0 ∧ ∀ i g, 0 ≤ readShares I y i g := by
  refine ⟨fun h => ⟨h 0, fun _ _ => h _⟩, fun h j => ?_⟩
  cases j using Fin.cases with
  | zero => exact h.1
  | succ j =>
    let a := (finProdFinEquiv (m := I.n) (n := I.m)).symm j
    simpa only [readShares, cell, a, Prod.mk.eta, Equiv.apply_symm_apply] using h.2 a.1 a.2

theorem objective (y : Primal I) : primalValue (program I T) y = y 0 := by
  simp [primalValue, program, vector, Fin.sum_univ_succ]

theorem constraints (y : Primal I) : PrimalFeasible (program I T) y ↔
    0 ≤ y 0 ∧ y 0 ≤ T ∧ fractionalSC I (readShares I y) ∧
      ∀ i, y 0 ≤ ∑ g, readShares I y i g * min T (I.v i g) := by
  let H (r : Fin (I.m + I.n + 1)) :=
    rowValue (program I T) y r ≤ (program I T).b r
  have h0 : H 0 ↔ y 0 ≤ T := by
    change primalValue (program I T) y ≤ T ↔ _
    rw [objective]
  let idx (r : Fin I.m ⊕ Fin I.n) := (finSumFinEquiv r).succ
  have hg (g : Fin I.m) : H (idx (.inl g)) ↔ ∑ i, readShares I y i g ≤ 1 := by
    simp only [H, idx, rowValue, program, Fin.cases_succ, Equiv.symm_apply_apply,
      coefficients, Sum.elim_inl, sum_vector]
    simp [ite_mul]
  have hi (i : Fin I.n) : H (idx (.inr i)) ↔
      y 0 ≤ ∑ g, readShares I y i g * min T (I.v i g) := by
    simp only [H, idx, rowValue, program, Fin.cases_succ, Equiv.symm_apply_apply,
      coefficients, Sum.elim_inr, sum_vector]
    rw [Finset.sum_comm (f := fun j g =>
      (if j = i then -min T (I.v i g) else 0) * readShares I y j g)]
    simp [mul_comm, ← sub_eq_add_neg]
  rw [PrimalFeasible, nonneg_vector]
  constructor
  · rintro ⟨⟨hz, hy⟩, hr⟩
    exact ⟨hz, h0.mp (hr 0), ⟨hy, fun g => (hg g).mp (hr _)⟩, fun i => (hi i).mp (hr _)⟩
  · rintro ⟨hz, ht, ⟨hxy, hcol⟩, hu⟩
    refine ⟨⟨hz, hxy⟩, ?_⟩
    intro r
    cases r using Fin.cases with
    | zero => exact h0.mpr ht
    | succ j =>
      obtain ⟨g | i, rfl⟩ := (finSumFinEquiv (m := I.m) (n := I.n)).surjective j
      · exact (hg g).mpr (hcol g)
      · exact (hi i).mpr (hu i)

theorem valid_input (hT : 0 ≤ T) :
    (∃ x, PrimalFeasible (program I T) x) ∧
    (∃ B : ℚ, ∀ x, PrimalFeasible (program I T) x → primalValue (program I T) x ≤ B) := by
  constructor
  · refine ⟨fun _ => 0, (constraints I T _).mpr ?_⟩
    exact ⟨le_rfl, hT, by simp [fractionalSC, readShares], by simp [readShares]⟩
  · refine ⟨T, fun y hy => ?_⟩
    rw [objective]
    exact ((constraints I T y).mp hy).2.1

theorem reaches_iff (hT : 0 ≤ T) (y : Primal I) (hy : IsPrimalOptimal (program I T) y) :
    y 0 = T ↔ feasible I T := by
  obtain ⟨_, hz, hx, hu⟩ := (constraints I T y).mp hy.1
  constructor
  · intro he
    exact ⟨readShares I y, hx, he ▸ hu⟩
  · rintro ⟨x, hfrac, hutil⟩
    obtain ⟨hzero, hread⟩ := read_vector I T x
    have hv : PrimalFeasible (program I T) (vector I T x) := by
      rw [constraints, hzero, hread]
      exact ⟨hT, le_rfl, hfrac, hutil⟩
    have hle := hy.2 _ hv
    rw [objective, objective, hzero] at hle
    exact le_antisymm hz hle

/-- A single solver for every trial threshold supplies both comparison
bits and a final feasible rational table. -/
theorem solve_grid (solve : ℕ → Primal I)
    (hs : ∀ k, IsPrimalOptimal (program I (grid I k)) (solve k)) :
    let test := fun k => decide (grid I k ≤ solve k 0)
    let k := search test (limit I).size 0 (limit I)
    let T := grid I k
    let x := readShares I (solve k)
    opt I ≤ T ∧ 0 ≤ T ∧ fractionalSC I x ∧ ∀ i, T ≤ ∑ g, x i g * min T (I.v i g) := by
  let test := fun k => decide (grid I k ≤ solve k 0)
  have htest (k : ℕ) : test k = true ↔ feasible I (grid I k) := by
    have hz := ((constraints I _ _).mp (hs k).1).2.1
    rw [← reaches_iff I _ ((grid_properties I).1 k) _ (hs k)]
    exact decide_eq_true_iff.trans ⟨fun h => le_antisymm hz h, fun h => h.ge⟩
  obtain ⟨hle, hn, hf⟩ := target_spec I test htest
  let k := search test (limit I).size 0 (limit I)
  have he := (reaches_iff I (grid I k) hn _ (hs k)).mpr hf
  obtain ⟨_, _, hx, hu⟩ := (constraints I _ _).mp (hs k).1
  rw [he] at hu
  exact ⟨hle, hn, hx, hu⟩

/-- Zero-based table entries for a word writer. The nonconstant branch
reads the already negated, capped value at the cell's two indices. -/
def tableA {β : Type} (zero one : β) (value : ℕ → ℕ → β) (m i j : ℕ) : β :=
  if i = 0 then (if j = 0 then one else zero)
  else if i-1 < m then
    if j = 0 then zero else if (j-1) % m = i-1 then one else zero
  else if j = 0 then one
  else if (j-1) / m = i-1-m then value ((j-1)/m) ((j-1)%m) else zero

def tableB {β : Type} (zero one t : β) (m i : ℕ) : β :=
  if i = 0 then t else if i-1 < m then one else zero

theorem table_entries {β : Type} (encode : ℚ → β) (f : ℕ → ℕ → β)
    (hf : ∀ (i : Fin I.n) (g : Fin I.m), f i.val g.val = encode (-min T (I.v i g))) :
    (∀ (i : Fin (I.m + I.n + 1)) (j : Fin (I.n * I.m + 1)),
      tableA (encode 0) (encode 1) f I.m i.val j.val = encode ((program I T).A i j)) ∧
    (∀ i : Fin (I.m + I.n + 1),
      tableB (encode 0) (encode 1) (encode T) I.m i.val = encode ((program I T).b i)) ∧
    ∀ j : Fin (I.n * I.m + 1),
      (if j.val = 0 then encode 1 else encode 0) = encode ((program I T).c j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp [tableA, program, vector]
    | succ r =>
      obtain ⟨g | i, rfl⟩ := (finSumFinEquiv (m := I.m) (n := I.n)).surjective r
      · cases j using Fin.cases with
        | zero => simp [tableA, program, coefficients, vector, g.isLt]
        | succ j =>
          simp [tableA, program, coefficients, vector, g.isLt, Fin.ext_iff, apply_ite encode]
      · cases j using Fin.cases with
        | zero => simp [tableA, program, coefficients, vector]
        | succ j =>
          have h : j.divNat.val = j.val / I.m := rfl
          have hh : j.modNat.val = j.val % I.m := rfl
          have he := hf j.divNat j.modNat
          rw [h, hh] at he
          simp [tableA, program, coefficients, vector, Fin.ext_iff, he, apply_ite encode]
          split
          · next heq =>
            have : j.divNat = i := Fin.ext (h.trans heq)
            rw [this]
          · rfl
  · intro i
    cases i using Fin.cases with
    | zero => simp [tableB, program]
    | succ r =>
      obtain ⟨g | i, rfl⟩ := (finSumFinEquiv (m := I.m) (n := I.n)).surjective r
      · simp [tableB, program, g.isLt]
      · simp [tableB, program]
  · intro j
    cases j using Fin.cases <;> simp [program, vector]

end SantaClaus.Capped
