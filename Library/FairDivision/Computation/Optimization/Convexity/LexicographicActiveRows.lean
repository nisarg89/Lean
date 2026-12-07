import Mathlib.Order.PiLex
import Mathlib.Tactic

/-! Lexicographic optimization over a fixed matrix and a variable right-hand side.
Tight rows at one optimizer identify a set of linear equalities which transports
optimality to every other right-hand side. Both rational and real data are allowed. -/

set_option autoImplicit false

namespace FairDivision.Optimization.LexicographicActiveRows

variable {K E ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [Fintype ι] {k : ℕ}

/-- All rows are written in the same weak inequality direction. -/
def Feasible (rows : ι → E →ₗ[K] K) (rhs : ι → K) (x : E) : Prop :=
  ∀ i, rows i x ≤ rhs i

/-- Minimize the list of linear objective values in increasing coordinate order. -/
def Minimizes (rows : ι → E →ₗ[K] K) (rhs : ι → K)
    (objectives : Fin k → E →ₗ[K] K) (x : E) : Prop :=
  Feasible rows rhs x ∧ ∀ z, Feasible rows rhs z →
    toLex (fun i => objectives i x) ≤ toLex (fun i => objectives i z)

/-- A direction respecting all tight rows admits a strictly positive feasible step. -/
theorem exists_feasible_step {rows : ι → E →ₗ[K] K} {rhs : ι → K} {x d : E}
    (hx : Feasible rows rhs x) (hd : ∀ i, rows i x = rhs i → rows i d ≤ 0) :
    ∃ t : K, 0 < t ∧ Feasible rows rhs (x + t • d) := by
  classical
  have interval (i : ι) : ∃ u : K, 0 < u ∧ ∀ t : K, 0 < t → t ≤ u →
      rows i (x + t • d) ≤ rhs i := by
    by_cases hpos : 0 < rows i d
    · have hstrict : rows i x < rhs i :=
        lt_of_le_of_ne (hx i) (fun he => (not_lt_of_ge (hd i he)) hpos)
      refine ⟨(rhs i - rows i x) / rows i d, div_pos (sub_pos.mpr hstrict) hpos, ?_⟩
      intro t _ htu
      simpa [map_add, map_smul, smul_eq_mul] using
        (show rows i x + t * rows i d ≤ rhs i from by
          linarith [(le_div_iff₀ hpos).mp htu])
    · refine ⟨1, zero_lt_one, ?_⟩
      intro t ht _
      simpa [map_add, map_smul, smul_eq_mul] using
        (show rows i x + t * rows i d ≤ rhs i from by
          linarith [hx i, mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hpos)])
  choose u hu hrow using interval
  let radii : Finset K := insert 1 (Finset.univ.image u)
  have hne : radii.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let t := radii.min' hne
  have ht : 0 < t := by
    obtain hi | hi := Finset.mem_insert.mp (Finset.min'_mem radii hne)
    · change 0 < radii.min' hne
      simp [hi]
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hi
      change 0 < radii.min' hne
      rw [← hi]
      exact hu i
  refine ⟨t, ht, fun i => hrow i t ht ?_⟩
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_univ i)))

/-- Retaining every previously tight row suffices even when additional rows become tight. -/
theorem transport {rows : ι → E →ₗ[K] K} {b b' : ι → K}
    {objectives : Fin k → E →ₗ[K] K} {x y : E}
    (hx : Minimizes rows b objectives x) (hy : Feasible rows b' y)
    (tight : ∀ i, rows i x = b i → rows i y = b' i) :
    Minimizes rows b' objectives y := by
  refine ⟨hy, ?_⟩
  intro z hz
  apply le_of_not_gt
  intro himproves
  obtain ⟨j, hprev, hj⟩ := himproves
  have hd (i : ι) (hi : rows i x = b i) : rows i (z - y) ≤ 0 := by
    rw [map_sub, sub_nonpos, tight i hi]
    exact hz i
  obtain ⟨t, ht, hfeas⟩ := exists_feasible_step hx.1 hd
  apply (not_lt_of_ge (hx.2 _ hfeas))
  refine ⟨j, ?_, ?_⟩
  · intro i hi
    have he : objectives i z = objectives i y := hprev i hi
    change objectives i (x + t • (z - y)) = objectives i x
    simp [he]
  · change objectives j (x + t • (z - y)) < objectives j x
    have he : objectives j z < objectives j y := hj
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    linarith [mul_neg_of_pos_of_neg ht (sub_neg.mpr he)]

/-- Including all coordinates among the objectives makes the selected point unique. -/
theorem unique {rows : ι → E →ₗ[K] K} {b : ι → K}
    {objectives : Fin k → E →ₗ[K] K} {x y : E}
    (hinj : Function.Injective (fun z : E => fun i => objectives i z))
    (hx : Minimizes rows b objectives x) (hy : Minimizes rows b objectives y) :
    x = y := by
  apply hinj
  exact toLex_inj.mp (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

end FairDivision.Optimization.LexicographicActiveRows
