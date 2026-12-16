import Algorithms.SC.Codes

/-! Elimination for the image of a kernel. Start with the coordinate vectors.
A pivot removes one linear functional by projecting all current vectors along
the pivot, including the pivot itself. The first block imposes the constraints.
The nonzero pivots in the second block give a triangular basis of the image. -/
noncomputable section
namespace SantaClaus.FFE
open scoped Classical

abbrev Row (n : ℕ) := Symbols n
abbrev Form (n : ℕ) := Row n →ₗ[CodeField] CodeField
abbrev Table := ℕ → ℕ → CodeField

def pivot (n : ℕ) (t : Table) (j : ℕ) : ℕ :=
  (List.range n).findIdx fun i => decide (t i j ≠ 0)

def reduce (n : ℕ) (t : Table) (j : ℕ) : Table :=
  let p := pivot n t j
  fun i q => t i q - (t i j / t p j) * t p q

variable {n m r : ℕ}

def project (f : Form n) (v : Row n) : Row n →ₗ[CodeField] Row n :=
  LinearMap.id - f.smulRight ((f v)⁻¹ • v)

def readTable (f : ℕ → Form n) (w : ℕ → Row n) : Table := fun i j => f j (w i)

def rows (f : ℕ → Form n) : ℕ → ℕ → Row n
  | 0, i => if h : i < n then Pi.basisFun CodeField (Fin n) ⟨i,h⟩ else 0
  | j+1, i =>
    let w := rows f j
    project (f j) (w (pivot n (readTable f w) j)) (w i)

def lead (f : ℕ → Form n) (j : ℕ) := rows f j (pivot n (readTable f (rows f j)) j)

def atRow (A : Matrix (Fin m) (Fin n) CodeField) (j : ℕ) : Form n :=
  if h : j < m then
    (LinearMap.proj (R := CodeField) (φ := fun _ : Fin m => CodeField) ⟨j,h⟩).comp A.mulVecLin
  else 0

variable (A : Matrix (Fin m) (Fin n) CodeField) (B : Matrix (Fin r) (Fin n) CodeField)

def columns (j : ℕ) : Form n :=
  if j < m then atRow A j else atRow B (j-m)

def snapshot (j : ℕ) := readTable (columns A B) (rows (columns A B) j)

def chosen (j : ℕ) := lead (columns A B) (m+j)

def indices := (List.range r).filter fun j =>
  decide (columns A B (m+j) (chosen A B j) ≠ 0)

def outputRows : Fin (indices A B).length → Row r :=
  fun i => B.mulVecLin (chosen A B ((indices A B).get i))

-- uses:
theorem project_apply (f : Form n) (v x : Row n) :
    project f v x = x - (f x / f v) • v := by
  simp only [project, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    smul_smul, div_eq_mul_inv]

-- uses:
theorem pivot_zero (t : Table) (j : ℕ) (hz : t (pivot n t j) j = 0) :
    ∀ i < n, t i j = 0 := by
  intro i hi
  by_contra h
  have e : ∃ k ∈ List.range n, decide (t k j ≠ 0) = true :=
    ⟨i, List.mem_range.mpr hi, decide_eq_true h⟩
  have htest := List.findIdx_getElem (w := List.findIdx_lt_length_of_exists e)
  rw [List.getElem_range] at htest
  exact of_decide_eq_true htest hz

-- uses:
theorem rows_out (f : ℕ → Form n) (k i : ℕ) (hi : n ≤ i) : rows f k i = 0 := by
  induction k with
  | zero => simp [rows, Nat.not_lt.mpr hi]
  | succ k ih =>
    rw [rows]
    simp only [ih, map_zero]

-- uses:
theorem rows_zero_span (f : ℕ → Form n) :
    Submodule.span CodeField (Set.range (rows f 0)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun CodeField (Fin n)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, by simp [rows, i.isLt]⟩

-- uses: pivot_zero rows_out
theorem lead_zero (f : ℕ → Form n) (j : ℕ) (h : f j (lead f j) = 0) :
    Submodule.span CodeField (Set.range (rows f j)) ≤ LinearMap.ker (f j) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply LinearMap.mem_ker.mpr
  by_cases hi : i < n
  · exact pivot_zero (n := n) (readTable f (rows f j)) j h i hi
  rw [rows_out f j i (Nat.le_of_not_lt hi), map_zero]

-- uses: rows_zero_span lead_zero project_apply
theorem span_rows (f : ℕ → Form n) (j : ℕ) (x : Row n) :
    x ∈ Submodule.span CodeField (Set.range (rows f j)) ↔ ∀ l < j, f l x = 0 := by
  induction j generalizing x with
  | zero => simp [rows_zero_span]
  | succ j ih =>
    let v := lead f j
    have hv : v ∈ Submodule.span CodeField (Set.range (rows f j)) :=
      Submodule.subset_span ⟨_,rfl⟩
    have eq : rows f (j+1) = project (f j) v ∘ rows f j := by
      funext i
      rw [rows]
      rfl
    rw [eq, Set.range_comp, ← Submodule.map_span, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩ l hl
      rw [project_apply, map_sub, map_smul, smul_eq_mul]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | heq
      · rw [(ih y).mp hy l hlt, (ih v).mp hv l hlt, mul_zero, sub_zero]
      subst l
      by_cases hz : f j v = 0
      · have h := LinearMap.mem_ker.mp (lead_zero f j hz hy)
        rw [h, zero_div, zero_mul, sub_zero]
      rw [div_mul_cancel₀ _ hz, sub_self]
    · intro h
      refine ⟨x, (ih x).mpr (fun l hl => h l (Nat.lt_succ_of_lt hl)), ?_⟩
      rw [project_apply, h j (Nat.lt_succ_self _), zero_div, zero_smul, sub_zero]

-- uses:
theorem columns_left (j : Fin m) (x : Row n) : columns A B j.val x = A.mulVecLin x j := by
  simp [columns, atRow, j.isLt]

-- uses:
theorem columns_right (j : Fin r) (x : Row n) : columns A B (m+j.val) x = B.mulVecLin x j := by
  simp [columns, atRow, j.isLt]

-- uses: project_apply
theorem snapshot_succ (j : ℕ) : snapshot A B (j+1) = reduce n (snapshot A B j) j := by
  funext i q
  let f := columns A B
  let u := rows f j
  let v := lead f j
  change f q (project (f j) v (u i)) = f q (u i) - (f j (u i) / f j v) * f q v
  rw [project_apply, map_sub, map_smul, smul_eq_mul]

-- uses: span_rows
theorem chosen_zero (j l : ℕ) (hl : l < m+j) : columns A B l (chosen A B j) = 0 := by
  apply (span_rows (columns A B) (m+j) (chosen A B j)).mp _ l hl
  exact Submodule.subset_span ⟨_,rfl⟩

-- uses: chosen_zero columns_right
theorem independent : LinearIndependent CodeField (outputRows A B) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter fun k => c k ≠ 0
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image s (indices A B).get hs
  let j := (indices A B).get k
  have hmem : j ∈ indices A B := List.get_mem _ _
  have hj := List.mem_filter.mp hmem
  let l : Fin r := ⟨j, List.mem_range.mp hj.1⟩
  have hp : outputRows A B k l ≠ 0 := by
    change B.mulVecLin (chosen A B j) l ≠ 0
    rw [← columns_right A B]
    exact of_decide_eq_true hj.2
  have he := congrFun hc l
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at he
  · exact mul_ne_zero (Finset.mem_filter.mp hk).2 hp he
  intro a _ ha
  by_cases hz : c a = 0
  · simp [hz]
  have hn : (indices A B).Nodup := List.nodup_range.filter _
  have hlt : j < (indices A B).get a := lt_of_le_of_ne
    (hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
    (fun eq => ha (hn.get_inj_iff.mp eq.symm))
  have hz' : outputRows A B a l = 0 := by
    rw [outputRows, ← columns_right A B]
    exact chosen_zero A B _ _ (Nat.add_lt_add_left hlt m)
  rw [Pi.smul_apply, hz', smul_zero]

-- uses: columns_left columns_right project_apply span_rows
theorem span_contains (x : Row n) (hx : x ∈ LinearMap.ker A.mulVecLin) :
    B.mulVecLin x ∈ Submodule.span CodeField (Set.range (outputRows A B)) := by
  let f := columns A B
  let S := Submodule.span CodeField (Set.range (outputRows A B))
  let R (j : ℕ) := Submodule.span CodeField (Set.range (rows f (m+j)))
  have cover (j : ℕ) (hj : j ≤ r) : ∀ u ∈ R j, B.mulVecLin u ∈ S := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro u hu
      have hb : B.mulVecLin u = 0 := by
        funext i
        rw [← columns_right A B]
        exact (span_rows f _ _).mp hu (m+i.val) (Nat.add_lt_add_left i.isLt m)
      rw [hb]
      exact S.zero_mem
    | of_succ j hj ih =>
      intro u hu
      let v := chosen A B j
      let P := project (f (m+j)) v
      have hp : P u ∈ R (j+1) := by
        have he : rows f (m+(j+1)) = P ∘ rows f (m+j) := by
          funext i
          rw [← Nat.add_assoc, rows]
          rfl
        unfold R
        rw [he, Set.range_comp, ← Submodule.map_span]
        exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩
      have hs := ih _ hp
      let c := f (m+j) u / f (m+j) v
      have hterm : c • (B.mulVecLin v) ∈ S := by
        by_cases hz : f (m+j) v = 0
        · simp [c, hz]
        apply S.smul_mem
        have hsel : j ∈ indices A B :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hz⟩
        obtain ⟨k,hk⟩ := List.mem_iff_get.mp hsel
        apply Submodule.subset_span
        exact ⟨k, by rw [outputRows, hk]⟩
      have he : B.mulVecLin (P u) + c • B.mulVecLin v = B.mulVecLin u := by
        rw [show P u = u - c • v from project_apply _ _ _, map_sub, map_smul, sub_add_cancel]
      exact he ▸ S.add_mem hs hterm
  apply cover 0 (Nat.zero_le _) x
  apply (span_rows f _ _).mpr
  intro j hj
  change j < m at hj
  rw [show f j x = A.mulVecLin x ⟨j,hj⟩ from columns_left A B ⟨j,hj⟩ x,
    LinearMap.mem_ker.mp hx]
  rfl

-- uses: span_contains chosen_zero columns_left
theorem span_output :
    Submodule.span CodeField (Set.range (outputRows A B)) =
      (LinearMap.ker A.mulVecLin).map B.mulVecLin := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.mem_map.mpr
    refine ⟨chosen A B ((indices A B).get i), LinearMap.mem_ker.mpr ?_, rfl⟩
    funext j
    rw [← columns_left A B]
    exact chosen_zero A B _ _ (lt_of_lt_of_le j.isLt (Nat.le_add_right _ _))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  exact span_contains A B x hx

end SantaClaus.FFE
