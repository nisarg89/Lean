import Mathlib.Tactic

/-! Bounded integer replacements for the rational row intercepts used by the bivalued flow. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedCostCompression

variable {n : ℕ}

def shifts (m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) m

def bound (n m : ℕ) : ℕ := (n+1) * (n*(m+1)) + n

def edge (t : Fin n → ℚ) (i j : Fin n) (k : ℤ) : ℤ :=
  ((n+1 : ℕ) : ℤ)*k + if t i + (k : ℚ) < t j then 1 else 0

def feasible (t : Fin n → ℚ) (m : ℕ) (x : Fin n → ℕ) : Prop :=
  ∀ i j k, k ∈ shifts m → t i + (k : ℚ) ≤ t j →
    (x i : ℤ) + edge t i j k ≤ (x j : ℤ)

def relax (t : Fin n → ℚ) (m : ℕ) (x : Fin n → ℕ) (j : Fin n) : ℕ :=
  max (x j) (Finset.univ.sup fun i =>
    (shifts m).sup fun k => if t i + (k : ℚ) ≤ t j then ((x i : ℤ) + edge t i j k).toNat else 0)

def iterates (t : Fin n → ℚ) (m : ℕ) : ℕ → (Fin n → ℕ)
  | 0 => fun _ => 0
  | s+1 => relax t m (iterates t m s)

def compress (t : Fin n → ℚ) (m : ℕ) : Fin n → ℕ := iterates t m (n * bound n m)

private def levels (t : Fin n → ℚ) (m : ℕ) : Finset ℤ :=
  Finset.univ.biUnion fun i => Finset.Ico ⌊t i⌋ (⌊t i⌋ + (m : ℤ) + 1)

private def below (S : Finset ℤ) (a : ℤ) : ℕ := (S.filter (· < a)).card

private theorem below_mono (S : Finset ℤ) : Monotone (below S) := by
  intro a b hab
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hx => lt_of_lt_of_le hx hab))

private theorem below_succ (S : Finset ℤ) (z : ℤ) :
    below S (z+1) = below S z + if z ∈ S then 1 else 0 := by
  by_cases hz : z ∈ S
  · have hf : S.filter (· < z+1) = insert z (S.filter (· < z)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx,h⟩
        by_cases e : x = z
        · exact Or.inl e
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx,h⟩) <;> exact ⟨by assumption, by omega⟩
    unfold below
    rw [hf]
    simp [hz]
  · have hf : S.filter (· < z+1) = S.filter (· < z) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx,h⟩
        have : x ≠ z := fun e => hz (e ▸ hx)
        exact ⟨hx, by omega⟩
      · rintro ⟨hx,h⟩
        exact ⟨hx, by omega⟩
    unfold below
    rw [hf]
    simp [hz]

private theorem below_increment (S : Finset ℤ) (a : ℤ) (k : ℕ) :
    below S (a+k) ≤ below S a+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, below_succ]
    split <;> omega

private theorem below_levels (t : Fin n → ℚ) (m : ℕ) (i : Fin n) (k : ℕ) (hk : k ≤ m+1) :
    below (levels t m) (⌊t i⌋+k) = below (levels t m) ⌊t i⌋ + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : ⌊t i⌋ + (k : ℤ) ∈ levels t m :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    rw [Nat.cast_succ, ← add_assoc, below_succ, ite_eq_left hmem, ih (by omega)]
    omega

private theorem below_signed (t : Fin n → ℚ) (m : ℕ) (i j : Fin n) (k : ℤ)
    (hk : k ≤ (m : ℤ)+1) (hij : ⌊t i⌋ + k ≤ ⌊t j⌋) :
    (below (levels t m) ⌊t i⌋ : ℤ)+k ≤ (below (levels t m) ⌊t j⌋ : ℤ) := by
  let S := levels t m
  by_cases nonneg : 0 ≤ k
  · have h := below_levels t m i k.toNat (by omega)
    rw [Int.toNat_of_nonneg nonneg] at h
    have mono := below_mono S hij
    change below (levels t m) _ ≤ below (levels t m) _ at mono
    omega
  by_cases ord : ⌊t i⌋ ≤ ⌊t j⌋
  · have h := below_mono (levels t m) ord
    omega
  · let d := (⌊t i⌋-⌊t j⌋).toNat
    have eq : ⌊t j⌋+(d:ℤ) = ⌊t i⌋ := by dsimp [d]; omega
    have h := below_increment (levels t m) ⌊t j⌋ d
    rw [eq] at h
    omega

private def grade (t : Fin n → ℚ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => Int.fract (t j) < Int.fract (t i)).card

private theorem grade_mono (t : Fin n → ℚ) (i j : Fin n) (h : Int.fract (t i) ≤ Int.fract (t j)) :
    grade t i ≤ grade t j :=
  Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hb => lt_of_lt_of_le hb h))

private theorem grade_strict (t : Fin n → ℚ) (i j : Fin n) (h : Int.fract (t i) < Int.fract (t j)) :
    grade t i < grade t j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.monotone_filter_right _ (fun _ _ hb => lt_trans hb h), ?_⟩
  intro eq
  have hmem : i ∈ (Finset.univ.filter fun k => Int.fract (t k) < Int.fract (t j)) := by simpa
  simp [← eq] at hmem

private theorem grade_le (t : Fin n → ℚ) (i : Fin n) : grade t i ≤ n := by
  simpa only [grade, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_le_card (Finset.filter_subset (fun j => Int.fract (t j) < Int.fract (t i)) Finset.univ))

private theorem levels_card (t : Fin n → ℚ) (m : ℕ) : (levels t m).card ≤ n*(m+1) := by
  apply (Finset.card_biUnion_le_card_mul _ _ (m+1) ?_).trans_eq
  · simp
  · intro i _
    rw [Int.card_Ico]
    omega

/-- A mathematical bounded witness, independent of the input bit lengths. -/
theorem bounded_witness (t : Fin n → ℚ) (m : ℕ) :
    ∃ x : Fin n → ℕ, feasible t m x ∧ ∀ i, x i ≤ bound n m := by
  let r := fun i : Fin n => below (levels t m) ⌊t i⌋
  let x := fun i : Fin n => (n+1)*r i + grade t i
  refine ⟨x, ?_, ?_⟩
  · intro i j k hk comp
    have hmax := (Finset.mem_Icc.mp hk).2
    have order := Int.floor_mono comp
    rw [Int.floor_add_intCast] at order
    have scale : (0 : ℤ) ≤ ((n+1 : ℕ) : ℤ) := by positivity
    have step (q : ℤ) (hq : q ≤ (m : ℤ)+1) (ho : ⌊t i⌋+q ≤ ⌊t j⌋) :
        ((n+1 : ℕ) : ℤ)*((r i : ℤ)+q) ≤ ((n+1 : ℕ) : ℤ)*(r j : ℤ) :=
      mul_le_mul_of_nonneg_left (below_signed t m i j q hq ho) scale
    simp only [x, edge, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    by_cases equal : ⌊t i⌋+k = ⌊t j⌋
    · have eqQ : (⌊t i⌋ : ℚ) + k = ⌊t j⌋ := by exact_mod_cast equal
      have scaled := step k (by omega) order
      push_cast at scaled
      by_cases strict : t i + k < t j
      · have hfr : Int.fract (t i) < Int.fract (t j) := by
          unfold Int.fract
          linarith
        have grade' : (grade t i : ℤ) < grade t j := by exact_mod_cast grade_strict t i j hfr
        rw [ite_eq_left strict]
        nlinarith only [scaled, grade']
      · have hfr : Int.fract (t i) ≤ Int.fract (t j) := by
          unfold Int.fract
          linarith
        have grade' : (grade t i : ℤ) ≤ grade t j := by exact_mod_cast grade_mono t i j hfr
        rw [ite_eq_right strict]
        nlinarith only [scaled, grade']
    · have scaled := step (k+1) (by omega) (by omega)
      have gi : (grade t i : ℤ) ≤ (n : ℤ) := by exact_mod_cast grade_le t i
      have gj : (0 : ℤ) ≤ grade t j := by positivity
      push_cast at scaled
      split <;> nlinarith only [scaled,gi,gj]
  · intro i
    have hr : r i ≤ n*(m+1) := (Finset.card_le_card (Finset.filter_subset _ _)).trans (levels_card t m)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hr) (grade_le t i)

private theorem monotone_step (t : Fin n → ℚ) (m : ℕ) (x : Fin n → ℕ) (i : Fin n) :
    x i ≤ relax t m x i := le_max_left _ _

private theorem relax_le_witness (t : Fin n → ℚ) (m : ℕ) (x y : Fin n → ℕ)
    (h : feasible t m y) (xy : ∀ i, x i ≤ y i) (j : Fin n) : relax t m x j ≤ y j := by
  apply max_le (xy j)
  apply Finset.sup_le
  intro i _
  apply Finset.sup_le
  intro k hk
  split
  · rename_i test
    have c := h i j k hk test
    have v := xy i
    omega
  · omega

private theorem stationary_feasible (t : Fin n → ℚ) (m : ℕ) (x : Fin n → ℕ)
    (fixed : relax t m x = x) : feasible t m x := by
  intro i j k hk test
  let f := fun (a : Fin n) (s : ℤ) => if t a + (s:ℚ) ≤ t j then ((x a : ℤ) + edge t a j s).toNat else 0
  have h := Finset.le_sup (f := f i) hk
  have h' := Finset.le_sup (f := fun a : Fin n => (shifts m).sup (f a)) (Finset.mem_univ i)
  have finish : Finset.univ.sup (fun a : Fin n => (shifts m).sup (f a)) ≤ x j := by
    rw [← congrFun fixed j]
    exact le_max_right _ _
  have hfinal := (h.trans h').trans finish
  simp only [f, ite_eq_left test] at hfinal
  omega

private theorem sum_rises (t : Fin n → ℚ) (m : ℕ) (x : Fin n → ℕ) (h : relax t m x ≠ x) :
    (∑ i, x i) < ∑ i, relax t m x i := by
  apply Finset.sum_lt_sum (fun i _ => monotone_step t m x i)
  by_contra! hn
  exact h (funext fun i => le_antisymm (hn i (Finset.mem_univ i)) (monotone_step t m x i))

/-- At the indicated dimension-only clock the computed vector is feasible and bounded. -/
theorem compress_feasible (t : Fin n → ℚ) (m : ℕ) :
    feasible t m (compress t m) ∧ ∀ i, compress t m i ≤ bound n m := by
  obtain ⟨y, hy, ybound⟩ := bounded_witness t m
  let s := iterates t m
  have dominates (k : ℕ) : ∀ i, s k i ≤ y i := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih => exact relax_le_witness t m (s k) y hy ih
  have sum_bound (k : ℕ) : (∑ i, s k i) ≤ n * bound n m := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n => bound n m)
      (fun i _ => (dominates k i).trans (ybound i))
  have progress (k : ℕ) : relax t m (s k) = s k ∨ k ≤ ∑ i, s k i := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      by_cases eq : relax t m (s k) = s k
      · exact Or.inl (by change relax t m (relax t m (s k)) = relax t m (s k); exact congrArg (relax t m) eq)
      · have prev := ih.resolve_left eq
        have increase := sum_rises t m (s k) eq
        change _ ∨ k+1 ≤ ∑ i, relax t m (s k) i
        exact Or.inr (by omega)
  let clock := n * bound n m
  have fixed : relax t m (s clock) = s clock := by
    by_contra fail
    have lower := (progress clock).resolve_left fail
    have increase := sum_rises t m (s clock) fail
    have limit := sum_bound (clock+1)
    change (∑ i, relax t m (s clock) i) ≤ clock at limit
    omega
  exact ⟨stationary_feasible t m (s clock) fixed, fun i => (dominates clock i).trans (ybound i)⟩

/-- Both the strict and the weak comparisons agree, so ties are preserved. -/
theorem compress_comparisons (t : Fin n → ℚ) (m : ℕ) (i j : Fin n) (k : ℤ) (hk : k ∈ shifts m) :
    ((t i + (k : ℚ) ≤ t j) ↔
      (compress t m i : ℤ) + ((n+1 : ℕ) : ℤ)*k ≤ (compress t m j : ℤ)) ∧
    ((t i + (k : ℚ) < t j) ↔
      (compress t m i : ℤ) + ((n+1 : ℕ) : ℤ)*k < (compress t m j : ℤ)) := by
  have f := (compress_feasible t m).1
  have rev : -k ∈ shifts m := by
    apply Finset.mem_Icc.mpr
    obtain ⟨l,h⟩ := Finset.mem_Icc.mp hk
    omega
  have direct (a b : Fin n) (r : ℤ) (hr : r ∈ shifts m) :
      (t a + (r : ℚ) ≤ t b →
        (compress t m a : ℤ) + ((n+1 : ℕ) : ℤ)*r ≤ (compress t m b : ℤ)) ∧
      (t a + (r : ℚ) < t b →
        (compress t m a : ℤ) + ((n+1 : ℕ) : ℤ)*r < (compress t m b : ℤ)) := by
    constructor
    · intro h
      have q := f a b r hr h
      unfold edge at q
      split at q <;> omega
    · intro h
      have q := f a b r hr h.le
      simp only [edge, ite_eq_left h] at q
      omega
  obtain ⟨leForward,ltForward⟩ := direct i j k hk
  obtain ⟨leBack,ltBack⟩ := direct j i (-k) rev
  refine ⟨⟨leForward, ?_⟩, ⟨ltForward, ?_⟩⟩
  · intro bound
    by_contra! h
    have contradiction := ltBack (by push_cast; linarith)
    rw [mul_neg] at contradiction
    omega
  · intro bound
    by_contra! h
    have contradiction := leBack (by push_cast; linarith)
    rw [mul_neg] at contradiction
    omega

end FairDivision.FE.MixedManna.Interval.BivaluedCostCompression

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedCostCompression.bounded_witness

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedCostCompression.compress_feasible

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedCostCompression.compress_comparisons
