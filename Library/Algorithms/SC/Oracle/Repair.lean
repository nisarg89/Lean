import Algorithms.SC.Oracle.SearchSpec
import ArithmeticPrograms.RAM.RationalHeight
import Lax109476Proofs.SmallFeasiblePoint
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! S8. Repair an ellipsoid center with accumulating equalities.
Every callback point is an exact rational point. -/
noncomputable section

namespace SantaClaus.Oracle

open scoped Matrix

def gramBound {d : ℕ} (sys : ShortSystem d) : ℕ :=
  d.factorial * (d * sys.magnitude ^ 2) ^ d

def repairGrowth {d : ℕ} (sys : ShortSystem d) : ℕ :=
  1 + d ^ 3 * sys.magnitude ^ 2 * gramBound sys

def repairDenominator {d : ℕ} (sys : ShortSystem d) : ℕ :=
  2 * repairGrowth sys ^ (d + 1) * (1 + d * gramBound sys) * gramBound sys ^ d

def repairEps {d : ℕ} (sys : ShortSystem d) : ℚ :=
  1 / (repairDenominator sys : ℚ)

def ShortSystem.Thickened {d : ℕ} (sys : ShortSystem d) (x : Fin d → ℝ) : Prop :=
  ∀ row, sys.ValidRow row → row.realValue x ≤ (row.rhs : ℝ) + (repairEps sys : ℝ)

def ShortRow.CentralContains {d : ℕ} (row : ShortRow d) (center : Point d)
    (x : Fin d → ℝ) : Prop :=
  ∑ i, (row.coeff i : ℝ) * (x i - (center i : ℝ)) ≤ 0

def repairMatrix {d : ℕ} (rows : List (ShortRow d)) :
    Matrix (Fin rows.length) (Fin d) ℚ :=
  fun i j => ((rows.get i).coeff j : ℚ)

def repairResidual {d : ℕ} (z : Point d) (rows : List (ShortRow d)) :
    Fin rows.length → ℚ :=
  fun i => ((rows.get i).rhs : ℚ) - (rows.get i).value z

/-- Unique orthogonal correction to the accumulated affine equalities
when the selected rows are independent. -/
def repairPoint {d : ℕ} (z : Point d) (rows : List (ShortRow d)) : Point d :=
  let A := repairMatrix rows
  z + A.transpose *ᵥ ((A * A.transpose)⁻¹ *ᵥ repairResidual z rows)

def RepairIndependent {d : ℕ} (rows : List (ShortRow d)) : Prop :=
  LinearIndependent ℚ (repairMatrix rows)

def RepairInvariant {d : ℕ} (sys : ShortSystem d) (z : Point d)
    (rows : List (ShortRow d)) : Prop :=
  RepairIndependent rows ∧ rows.length ≤ d ∧
    ∀ row ∈ rows, sys.ValidRow row ∧
      |row.value z - (row.rhs : ℚ)| ≤ (repairGrowth sys : ℚ) ^ rows.length * repairEps sys

inductive RepairStop (d : ℕ) (Output : Type) where
  | output (out : Output)
  | centralCut (row : ShortRow d)
  | infeasible
  | exhausted

open Classical in
def repairLoop {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (z : Point d) :
    ℕ → List (ShortRow d) → RepairStop d Output × List (Point d)
  | 0, _ => (.exhausted, [])
  | fuel + 1, rows =>
    let y := repairPoint z rows
    match callback y with
    | .output out => (.output out, [y])
    | .cut row _ _ =>
      if row.coeff = 0 then
        (.infeasible, [y])
      else if (row.rhs : ℚ) + repairEps sys < row.value z then
        (.centralCut row, [y])
      else
        let report := repairLoop callback z fuel (row :: rows)
        (report.1, y :: report.2)

def repairCenter {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (z : Point d) :
    RepairStop d Output × List (Point d) :=
  repairLoop callback z (d + 1) []

def RepairValid {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (z : Point d)
    (report : RepairStop d Output × List (Point d)) : Prop :=
  report.2.length ≤ d + 1 ∧
    match report.1 with
    | .output out => ∃ x ∈ report.2, callback x = .output out
    | .centralCut row =>
      sys.ValidRow row ∧ row.coeff ≠ 0 ∧
        ∀ x, sys.Thickened x → row.CentralContains z x
    | .infeasible => ¬ ∃ x, sys.Feasible x
    | .exhausted => False

theorem repairEps_pos {d : ℕ} (sys : ShortSystem d) : 0 < repairEps sys := by
  have hm : 0 < sys.magnitude := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hg : 0 < gramBound sys := by
    cases d with
    | zero => simp [gramBound]
    | succ d => unfold gramBound; positivity
  have hK : 0 < repairGrowth sys := by
    unfold repairGrowth
    positivity
  have hden : 0 < repairDenominator sys := by
    unfold repairDenominator
    positivity
  have hr : (0 : ℚ) < (repairDenominator sys : ℚ) := by exact_mod_cast hden
  exact div_pos zero_lt_one hr

-- uses: Lax109476Proofs.StandardForm.gram_det_ne_zero
theorem repairPoint_equations {d : ℕ} {rows : List (ShortRow d)}
    (h : RepairIndependent rows) (z : Point d) :
    ∀ row ∈ rows, row.value (repairPoint z rows) = (row.rhs : ℚ) := by
  let A := repairMatrix rows
  change LinearIndependent ℚ A.transpose.col at h
  have hdet : IsUnit (A * A.transpose).det := isUnit_iff_ne_zero.mpr (by
    simpa using Lax109476Proofs.StandardForm.gram_det_ne_zero A.transpose h)
  have heq : A *ᵥ repairPoint z rows = fun i => ((rows.get i).rhs : ℚ) := by
    change A *ᵥ (z + A.transpose *ᵥ ((A * A.transpose)⁻¹ *ᵥ repairResidual z rows)) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    funext i
    change (rows.get i).value z + (((rows.get i).rhs : ℚ) - (rows.get i).value z) = _
    ring
  intro row hrow
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
  exact congrFun heq i

private theorem repairGramInverse_short {d : ℕ} {sys : ShortSystem d}
    {rows : List (ShortRow d)} (hindependent : RepairIndependent rows)
    (hsize : rows.length ≤ d) (hrows : ∀ row ∈ rows, sys.ValidRow row)
    (p q : Fin rows.length) :
    let A := repairMatrix rows
    let a := ((A * A.transpose)⁻¹ : Matrix (Fin rows.length) (Fin rows.length) ℚ) p q
    a.num.natAbs ≤ gramBound sys ∧ a.den ≤ gramBound sys := by
  let k := rows.length
  let C : Matrix (Fin d) (Fin k) ℤ := fun i j => (rows.get j).coeff i
  let G := C.transpose * C
  let A := repairMatrix rows
  let H := d * sys.magnitude ^ 2
  have hA : ∀ i j, (C i j).natAbs ≤ sys.magnitude := fun i j =>
    (sys.validRow_short (hrows (rows.get j) (List.get_mem rows j))).2 i
  have hG : G.map (fun a : ℤ => (a : ℚ)) = A * A.transpose := by
    ext p q
    change ((∑ j, C j p * C j q : ℤ) : ℚ) = ∑ j, (C j p : ℚ) * (C j q : ℚ)
    simp only [Int.cast_sum, Int.cast_mul]
  change LinearIndependent ℚ A.transpose.col at hindependent
  have hdet : (A * A.transpose).det ≠ 0 := by
    simpa using Lax109476Proofs.StandardForm.gram_det_ne_zero A.transpose hindependent
  have hdetG : G.det ≠ 0 := by
    intro hzero
    apply hdet
    rw [← hG, ← Int.cast_det, hzero]
    simp
  have hH : 1 ≤ H := by
    have hM : 1 ≤ sys.magnitude := le_max_left 1 _
    have hd : 1 ≤ d := Nat.succ_le_of_lt ((Nat.zero_lt_of_lt p.isLt).trans_le hsize)
    unfold H
    exact one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hM)
  have hentry := (Lax109476Proofs.SmallFeasiblePoint.integer_gram_entry_bound C
    0 sys.magnitude hA (by simp)).1
  have hbound : k.factorial * H ^ k ≤ gramBound sys :=
    Nat.mul_le_mul (Nat.factorial_le hsize) (Nat.pow_le_pow_right hH hsize)
  let V := (A * A.transpose)⁻¹
  let e : Fin k → ℤ := Pi.single q 1
  have he : ∀ j, (e j).natAbs ≤ H := by
    intro j
    by_cases hj : j = q <;> simp [e, hj, hH]
  have heq : G.map (fun a : ℤ => (a : ℚ)) *ᵥ V.col q = fun p => (e p : ℚ) := by
    rw [hG]
    funext p
    change ((A * A.transpose) * V) p q = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    simp [Matrix.one_apply, e, Pi.single_apply, eq_comm]
  obtain ⟨hn, hd⟩ := Lax109476Proofs.SmallFeasiblePoint.integer_system_coordinate_bound G e
    (V.col q) H (by simpa [H] using hentry) he hdetG heq p
  simp only [Matrix.col, Matrix.transpose_apply, Fintype.card_fin] at hn hd
  exact ⟨hn.trans hbound, hd.trans hbound⟩

-- uses: ShortSystem.validRow_short Lax109476Proofs.SmallFeasiblePoint.integer_system_coordinate_bound
theorem repairPoint_displacement {d : ℕ} {sys : ShortSystem d}
    {rows : List (ShortRow d)} {z : Point d} {r : ℚ}
    (hindependent : RepairIndependent rows) (hr : 0 ≤ r) (hsize : rows.length ≤ d)
    (hrows : ∀ row ∈ rows, sys.ValidRow row ∧ |row.value z - (row.rhs : ℚ)| ≤ r) :
    ∀ i, |repairPoint z rows i - z i| ≤ (d : ℚ) ^ 2 * sys.magnitude * gramBound sys * r := by
  intro i
  let k := rows.length
  let C : Matrix (Fin d) (Fin k) ℤ := fun i j => (rows.get j).coeff i
  let A := repairMatrix rows
  let V := (A * A.transpose)⁻¹
  have hA : ∀ i j, (C i j).natAbs ≤ sys.magnitude := fun i j =>
    (sys.validRow_short (hrows (rows.get j) (List.get_mem rows j)).1).2 i
  have hV (p q : Fin k) : |V p q| ≤ (gramBound sys : ℚ) := by
    have hn := (repairGramInverse_short hindependent hsize
      (fun row hrow => (hrows row hrow).1) p q).1
    let a := V p q
    have hnum : |(a.num : ℚ)| = (a.num.natAbs : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hden : (1 : ℚ) ≤ a.den := by exact_mod_cast Nat.succ_le_of_lt a.den_pos
    calc
      |a| = |(a.num : ℚ) / a.den| := congrArg abs a.num_div_den.symm
      _ = (a.num.natAbs : ℚ) / a.den := by rw [abs_div, hnum, Nat.abs_cast]
      _ ≤ (a.num.natAbs : ℚ) := div_le_self (by positivity) hden
      _ ≤ (gramBound sys : ℚ) := by exact_mod_cast hn
  let u := V *ᵥ repairResidual z rows
  have hres (j : Fin k) : |repairResidual z rows j| ≤ r := by
    rw [repairResidual, abs_sub_comm]
    exact (hrows (rows.get j) (List.get_mem rows j)).2
  have hu (j : Fin k) : |u j| ≤ (k : ℚ) * gramBound sys * r := by
    change |∑ p, V j p * repairResidual z rows p| ≤ _
    calc
      _ ≤ ∑ p, |V j p * repairResidual z rows p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, (gramBound sys : ℚ) * r := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hV j p) (hres p) (abs_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul, mul_assoc, k]
  change |z i + (A.transpose *ᵥ u) i - z i| ≤ _
  rw [add_sub_cancel_left]
  change |∑ j, (C i j : ℚ) * u j| ≤ _
  calc
    _ ≤ ∑ j, |(C i j : ℚ) * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, (sys.magnitude : ℚ) * ((k : ℚ) * gramBound sys * r) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      have hj : |(C i j : ℚ)| ≤ (sys.magnitude : ℚ) := by
        have hj' : ((C i j).natAbs : ℤ) ≤ sys.magnitude := Int.ofNat_le.mpr (hA i j)
        rw [Int.natCast_natAbs] at hj'
        exact_mod_cast hj'
      exact mul_le_mul hj (hu j) (abs_nonneg _) (by positivity)
    _ = (k : ℚ) ^ 2 * sys.magnitude * gramBound sys * r := by
      simp [nsmul_eq_mul, k]
      ring
    _ ≤ _ := by gcongr

-- uses: ShortSystem.validRow_short Lax109476Proofs.SmallFeasiblePoint.independent_integer_coordinate_bound
theorem repairDependent_coefficients {d : ℕ} {sys : ShortSystem d}
    {rows : List (ShortRow d)} {row : ShortRow d}
    (hind : RepairIndependent rows) (hsize : rows.length ≤ d)
    (hrows : ∀ r ∈ rows, sys.ValidRow r) (hrow : sys.ValidRow row)
    (hdep : ¬ RepairIndependent (row :: rows)) :
    ∃ c : Fin rows.length → ℚ,
      (∀ j, (row.coeff j : ℚ) = ∑ i, c i * ((rows.get i).coeff j : ℚ)) ∧
      ∀ i, (c i).num.natAbs ≤ gramBound sys ∧ (c i).den ≤ gramBound sys := by
  let hrowVec : Fin d → ℚ := fun j => (row.coeff j : ℚ)
  have hspan : hrowVec ∈ Submodule.span ℚ (Set.range (repairMatrix rows)) := by
    by_contra hnot
    apply hdep
    change LinearIndependent ℚ (repairMatrix (row :: rows))
    apply linearIndependent_finSucc.mpr
    have htail : Fin.tail (repairMatrix (row :: rows)) = repairMatrix rows := by
      funext i j
      rfl
    rw [htail]
    exact ⟨hind, hnot⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hspan
  have heq (j : Fin d) : (row.coeff j : ℚ) = ∑ i, c i * ((rows.get i).coeff j : ℚ) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, repairMatrix, hrowVec]
      using (congrFun hc j).symm
  refine ⟨c, heq, ?_⟩
  let C : Matrix (Fin d) (Fin rows.length) ℤ := fun j i => (rows.get i).coeff j
  have hA : ∀ j i, (C j i).natAbs ≤ sys.magnitude := fun j i =>
    (sys.validRow_short (hrows (rows.get i) (List.get_mem rows i))).2 j
  have hi : LinearIndependent ℚ (C.map (fun a : ℤ => (a : ℚ))).col := hind
  have hs : (C.map (fun a : ℤ => (a : ℚ))) *ᵥ c = fun j => (row.coeff j : ℚ) := by
    funext j
    change (∑ i, ((rows.get i).coeff j : ℚ) * c i) = _
    simpa only [mul_comm] using (heq j).symm
  have hsmall := Lax109476Proofs.SmallFeasiblePoint.independent_integer_coordinate_bound C
    row.coeff c sys.magnitude hA (sys.validRow_short hrow).2 hi hs
  intro i
  have hm : 1 ≤ sys.magnitude := le_max_left 1 _
  have hD : rows.length.factorial * (d * sys.magnitude ^ 2) ^ rows.length ≤ gramBound sys := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hz : rows.length = 0 := by omega
      simp [gramBound, hz]
    · have hM : 1 ≤ d * sys.magnitude ^ 2 :=
        one_le_mul_of_one_le_of_one_le (Nat.succ_le_of_lt hd) (one_le_pow₀ hm)
      exact Nat.mul_le_mul (Nat.factorial_le hsize) (Nat.pow_le_pow_right hM hsize)
  obtain ⟨hn, hd⟩ := hsmall i
  simp only [Fintype.card_fin] at hn hd
  exact ⟨hn.trans hD, hd.trans hD⟩

-- uses: repairPoint_equations repairPoint_displacement repairDependent_coefficients
theorem repairInvariant_extend {d : ℕ} {sys : ShortSystem d} {z : Point d}
    {rows : List (ShortRow d)} {row : ShortRow d}
    (h : RepairInvariant sys z rows) (hvalid : sys.ValidRow row)
    (hcut : row.Violated (repairPoint z rows))
    (hcenter : row.value z ≤ (row.rhs : ℚ) + repairEps sys) :
    RepairInvariant sys z (row :: rows) := by
  obtain ⟨hind, hlen, hrows⟩ := h
  let M : ℚ := sys.magnitude
  let D : ℚ := gramBound sys
  let K : ℚ := repairGrowth sys
  let δ := repairEps sys
  let r := K ^ rows.length * δ
  let r' := K ^ (rows.length + 1) * δ
  let y := repairPoint z rows
  have hM : 0 ≤ M := by exact Nat.cast_nonneg _
  have hDnat : 0 < gramBound sys := by
    have hm : 0 < sys.magnitude := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    cases d with
    | zero => simp [gramBound]
    | succ d => unfold gramBound; positivity
  have hD : 0 < D := by
    dsimp only [D]
    exact_mod_cast hDnat
  have hδ : 0 < δ := repairEps_pos sys
  have hKform : K = 1 + (d : ℚ) ^ 3 * M ^ 2 * D := by
    simp [K, M, D, repairGrowth]
  have hKprod : 0 ≤ (d : ℚ) ^ 3 * M ^ 2 * D := by positivity
  have hK : 1 ≤ K := by rw [hKform]; linarith only [hKprod]
  have hr : 0 ≤ r := mul_nonneg (pow_nonneg (by linarith only [hK]) _) hδ.le
  have hδr : δ ≤ r := by
    simpa only [r, one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hK) hδ.le
  have hrform : r' = r + (d : ℚ) ^ 3 * M ^ 2 * D * r := by
    dsimp only [r', r]
    calc
      _ = (K ^ rows.length * δ) * K := by rw [pow_succ]; ring
      _ = _ := by rw [hKform]; ring
  have hrr' : r ≤ r' := by rw [hrform]; exact le_add_of_nonneg_right (by positivity)
  have hmove : |row.value y - row.value z| ≤ (d : ℚ) ^ 3 * M ^ 2 * D * r := by
    have hcoord := repairPoint_displacement hind hr hlen hrows
    have hcoeff (i : Fin d) : |(row.coeff i : ℚ)| ≤ M := by
      have hi := (sys.validRow_short hvalid).2 i
      have hi' : ((row.coeff i).natAbs : ℚ) ≤ M := by
        dsimp only [M]
        exact_mod_cast hi
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hi'
    simp only [ShortRow.value, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      _ ≤ ∑ i, |(row.coeff i : ℚ) * (y i - z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, M * ((d : ℚ) ^ 2 * M * D * r) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hcoeff i) (hcoord i) (abs_nonneg _) hM
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hres : |row.value z - (row.rhs : ℚ)| ≤ r' := by
    have hb : (row.rhs : ℚ) < row.value y := hcut
    have hsub := (le_abs_self (row.value y - row.value z)).trans hmove
    exact abs_le.mpr ⟨by linarith only [hb, hsub, hrform, hr],
      by linarith only [hcenter, hδr, hrr']⟩
  have hind' : RepairIndependent (row :: rows) := by
    by_contra hdep
    obtain ⟨c, hcoeff, hc⟩ := repairDependent_coefficients hind hlen
      (fun old hold => (hrows old hold).1) hvalid hdep
    have hvalue (x : Point d) : row.value x = ∑ j, c j * (rows.get j).value x := by
      unfold ShortRow.value
      simp_rw [hcoeff, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    let f (j : Fin rows.length) := c j * ((rows.get j).rhs : ℚ)
    let discrepancy : ℚ := (row.rhs : ℚ) - ∑ j, f j
    have hc_eq : row.value y = ∑ j, f j := by
      rw [hvalue]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [repairPoint_equations hind z _ (List.get_mem rows j)]
    have hstrict : discrepancy < 0 := by
      change (row.rhs : ℚ) - ∑ j, f j < 0
      rw [← hc_eq]
      exact sub_neg.mpr hcut
    have hden : discrepancy.den ≤ gramBound sys ^ d := by
      have hdvd : discrepancy.den ∣ (∑ j, f j).den := by simp [discrepancy]
      have sum_to_prod := Finset.Rat.den_sum_dvd_prod_den Finset.univ f
      have hprod : 0 < ∏ j, (f j).den := Finset.prod_pos (fun j _ => (f j).den_pos)
      calc
        discrepancy.den ≤ ∏ j, (f j).den := Nat.le_of_dvd hprod (hdvd.trans sum_to_prod)
        _ ≤ ∏ _ : Fin rows.length, gramBound sys := by
          refine Finset.prod_le_prod fun j _ => ?_
          have hj : (f j).den ∣ (c j).den := by
            simpa [f] using Rat.mul_den_dvd (c j) ((rows.get j).rhs : ℚ)
          exact (Nat.le_of_dvd (c j).den_pos hj).trans (hc j).2
        _ = gramBound sys ^ rows.length := by simp
        _ ≤ gramBound sys ^ d := Nat.pow_le_pow_right hDnat hlen
    have hlow : 1 / D ^ d ≤ |discrepancy| := by
      have hnum₀ := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hstrict.ne)
      have hnum : (1 : ℚ) ≤ |(discrepancy.num : ℚ)| := by
        have hnum' : (1 : ℚ) ≤ (discrepancy.num.natAbs : ℚ) := by exact_mod_cast hnum₀
        simpa only [Nat.cast_natAbs, Int.cast_abs] using hnum'
      have hdenpos : (0 : ℚ) < discrepancy.den := by exact_mod_cast discrepancy.den_pos
      have hden' : (discrepancy.den : ℚ) ≤ D ^ d := by
        dsimp only [D]
        exact_mod_cast hden
      calc
        _ ≤ 1 / (discrepancy.den : ℚ) := one_div_le_one_div_of_le hdenpos hden'
        _ ≤ |(discrepancy.num : ℚ)| / discrepancy.den := div_le_div_of_nonneg_right hnum hdenpos.le
        _ = |discrepancy| := by rw [← abs_of_pos hdenpos, ← abs_div, Rat.num_div_den]
    have hcabs (j : Fin rows.length) : |c j| ≤ D := by
      have hnum : |((c j).num : ℚ)| ≤ D := by
        have hn : ((c j).num.natAbs : ℚ) ≤ D := by
          dsimp only [D]
          exact_mod_cast (hc j).1
        simpa only [Nat.cast_natAbs, Int.cast_abs] using hn
      have hden : (1 : ℚ) ≤ (c j).den := by exact_mod_cast (c j).den_pos
      calc
        _ = |((c j).num : ℚ)| / (c j).den := by
          conv_lhs => rw [← (c j).num_div_den]
          rw [abs_div, Nat.abs_cast]
        _ ≤ |((c j).num : ℚ)| := div_le_self (abs_nonneg _) hden
        _ ≤ _ := hnum
    have hrewrite : discrepancy = (row.rhs : ℚ) - row.value z +
        ∑ j, c j * ((rows.get j).value z - ((rows.get j).rhs : ℚ)) := by
      dsimp only [discrepancy, f]
      simp only [mul_sub, Finset.sum_sub_distrib, ← hvalue z]
      ring
    have hsum : |∑ j, c j * ((rows.get j).value z - ((rows.get j).rhs : ℚ))| ≤
        (d : ℚ) * D * r' := by
      calc
        _ ≤ ∑ j, |c j * ((rows.get j).value z - ((rows.get j).rhs : ℚ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin rows.length, D * r' := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hcabs j) ((hrows _ (List.get_mem rows j)).2.trans hrr')
            (abs_nonneg _) hD.le
        _ = (rows.length : ℚ) * D * r' := by simp [nsmul_eq_mul, mul_assoc]
        _ ≤ _ := by gcongr
    have hdecay : (1 + (d : ℚ) * D) * (K ^ (d + 1) * δ) = 1 / (2 * D ^ d) := by
      have hδeq : δ = 1 / (2 * K ^ (d + 1) * (1 + (d : ℚ) * D) * D ^ d) := by
        simp [δ, repairEps, repairDenominator, K, D]
      have hKpos : 0 < K := zero_lt_one.trans_le hK
      have hblock : 0 < 1 + (d : ℚ) * D := by positivity
      rw [hδeq]
      field_simp [hKpos.ne', hD.ne', hblock.ne']
    have hhigh : |discrepancy| ≤ 1 / (2 * D ^ d) := by
      rw [hrewrite]
      calc
        _ ≤ r' + (d : ℚ) * D * r' := by
          refine (abs_add_le _ _).trans (add_le_add ?_ hsum)
          rwa [abs_sub_comm]
        _ = (1 + (d : ℚ) * D) * r' := by ring
        _ ≤ (1 + (d : ℚ) * D) * (K ^ (d + 1) * δ) := by
          dsimp only [r']
          gcongr
        _ = _ := hdecay
    have hpow : 0 < D ^ d := pow_pos hD _
    have hb : 1 / (2 * D ^ d) < 1 / D ^ d :=
      one_div_lt_one_div_of_lt hpow (by linarith only [hpow])
    exact (not_le_of_gt hb) (hlow.trans hhigh)
  refine ⟨hind', ?_, fun old hold => ?_⟩
  · simpa using hind'.fintype_card_le_finrank
  · rcases List.mem_cons.mp hold with rfl | hold
    · exact ⟨hvalid, hres⟩
    · exact ⟨(hrows old hold).1, (hrows old hold).2.trans hrr'⟩

-- uses: repairEps_pos repairInvariant_extend
theorem repairCenter_spec {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (z : Point d) :
    RepairValid callback z (repairCenter callback z) := by
  have hloop (fuel : ℕ) : ∀ rows : List (ShortRow d),
      RepairInvariant sys z rows → rows.length + fuel = d + 1 →
      (repairLoop callback z fuel rows).2.length ≤ fuel ∧
      RepairValid callback z (repairLoop callback z fuel rows) := by
    induction fuel with
    | zero =>
      intro rows hinv hsum
      have hsize := hinv.2.1
      omega
    | succ fuel ih =>
      intro rows hinv hsum
      cases ha : callback (repairPoint z rows) with
      | output out =>
        simp only [repairLoop, ha, RepairValid, List.length_singleton]
        exact ⟨by omega, by omega, repairPoint z rows, by simp, ha⟩
      | cut row hvalid hviol =>
        by_cases hzero : row.coeff = 0
        · simp only [repairLoop, ha, hzero, ite_true, RepairValid, List.length_singleton]
          refine ⟨by omega, by omega, ?_⟩
          rintro ⟨x, hx⟩
          have hh := hx row hvalid
          simp [ShortRow.Violated, ShortRow.Holds, ShortRow.value, hzero] at hviol hh
          exact (not_lt_of_ge hh) hviol
        · by_cases hlarge : (row.rhs : ℚ) + repairEps sys < row.value z
          · simp only [repairLoop, ha, hzero, hlarge, ite_false, ite_true, RepairValid,
              List.length_singleton]
            refine ⟨by omega, by omega, hvalid, hzero, ?_⟩
            intro x hx
            have hx' := hx row hvalid
            have hz : (((row.rhs : ℚ) + repairEps sys : ℚ) : ℝ) < (row.value z : ℝ) := by
              exact_mod_cast hlarge
            simp only [ShortRow.value, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
              Rat.cast_add] at hz
            simp only [ShortRow.CentralContains, mul_sub, Finset.sum_sub_distrib]
            unfold ShortRow.realValue at hx'
            linarith only [hx', hz]
          · simp only [repairLoop, ha, hzero, hlarge, ite_false]
            have hnext := repairInvariant_extend hinv hvalid hviol (le_of_not_gt hlarge)
            have hrec := ih (row :: rows) hnext (by simpa [Nat.succ_eq_add_one, Nat.add_assoc,
              Nat.add_comm, Nat.add_left_comm] using hsum)
            cases he : repairLoop callback z fuel (row :: rows) with
            | mk stop probes =>
              rw [he] at hrec
              obtain ⟨hcount, _, hgood⟩ := hrec
              change probes.length ≤ fuel at hcount
              refine ⟨?_, ?_⟩
              · simp only [List.length_cons]
                omega
              · unfold RepairValid
                refine ⟨?_, ?_⟩
                · simp only [List.length_cons]
                  omega
                · cases stop with
                  | output out =>
                    obtain ⟨x, hx, hxo⟩ := hgood
                    exact ⟨x, List.mem_cons_of_mem _ hx, hxo⟩
                  | centralCut _ | infeasible | exhausted => exact hgood
  have hstart : RepairInvariant sys z [] := by
    refine ⟨?_, by simp, by simp⟩
    have hs : LinearIndependent ℚ (fun i : Fin 0 => repairMatrix ([] : List (ShortRow d)) i) :=
      linearIndependent_empty_type
    exact hs
  exact (hloop (d + 1) [] hstart (by simp)).2

private theorem repairLoop_reached {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (z : Point d) (fuel : ℕ)
    (rows : List (ShortRow d)) (h : RepairInvariant sys z rows) {x : Point d}
    (hx : x ∈ (repairLoop callback z fuel rows).2) :
    ∃ equations, RepairInvariant sys z equations ∧ x = repairPoint z equations := by
  induction fuel generalizing rows with
  | zero => simp [repairLoop] at hx
  | succ fuel ih =>
    cases hc : callback (repairPoint z rows) with
    | output out =>
      simp only [repairLoop, hc, List.mem_singleton] at hx
      exact ⟨rows, h, hx⟩
    | cut row hvalid hviol =>
      by_cases hzero : row.coeff = 0
      · simp only [repairLoop, hc, hzero, ite_true, List.mem_singleton] at hx
        exact ⟨rows, h, hx⟩
      · by_cases hlarge : (row.rhs : ℚ) + repairEps sys < row.value z
        · simp only [repairLoop, hc, hzero, hlarge, ite_true, ite_false, List.mem_singleton] at hx
          exact ⟨rows, h, hx⟩
        · simp only [repairLoop, hc, hzero, hlarge, ite_false, List.mem_cons] at hx
          rcases hx with hx | hx
          · exact ⟨rows, h, hx⟩
          · exact ih (row :: rows) (repairInvariant_extend h hvalid hviol (le_of_not_gt hlarge)) hx

open EF1FPO.V5RamSize (Height)

private theorem repairHeight_sum {ι : Type} (S : Finset ι) (f : ι → ℚ) (L : ℕ)
    (h : ∀ i ∈ S, Height L (f i)) : Height ((L + 1) * S.card) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Height]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hS := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact (hi'.add hS).mono (by ring_nf; rfl)

private theorem repairPack_len (words : List Word) :
    (pack words).length = (words.map fun w => 2 * w.length + 1).sum := by
  induction words with
  | nil => rfl
  | cons w words ih =>
    change (frame w ++ pack words).length = _
    simp [List.length_append, ih, frame]
    omega

private theorem repairPack_member {words : List Word} {w : Word} (hmem : w ∈ words) :
    w.length ≤ (pack words).length := by
  rw [repairPack_len]
  have hm : 2 * w.length + 1 ∈ words.map (fun w : Word => 2 * w.length + 1) :=
    List.mem_map_of_mem hmem
  have h := List.single_le_sum (fun a _ => Nat.zero_le a) (2 * w.length + 1)
    hm
  exact (show w.length ≤ 2 * w.length + 1 by omega).trans h

private theorem repairRat_len (q : ℚ) :
    (ratBits q).length = 2 * q.num.natAbs.size + 2 * q.den.size + 5 := by
  simp [ratBits, repairPack_len, natBits, Nat.size_eq_bits_len]
  omega

private theorem repairRat_height {q : ℚ} {S : ℕ} (h : (ratBits q).length ≤ S) : Height S q := by
  rw [repairRat_len] at h
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem ratBitsBoundOfHeight {q : ℚ} {L : ℕ} (h : Height L q) :
    (ratBits q).length ≤ 4 * L + 9 := by
  have hpow : (2 : ℕ) ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L)
  have hnum := Nat.size_le.mpr (h.1.trans_lt hpow)
  have hden := Nat.size_le.mpr (h.2.trans_lt hpow)
  rw [repairRat_len]
  omega

-- uses: ShortSystem.rowWordBound repairPoint_displacement repairInvariant_extend
theorem repairCenter_pointBound :
    ∃ C k : ℕ, ∀ {d : ℕ} {sys : ShortSystem d} {Output : Type}
      (callback : Decision sys Output) (z : Point d) (x : Point d),
      x ∈ (repairCenter callback z).2 →
      (pointWord x).length ≤ C * (sys.publicSize + (pointWord z).length + 1) ^ k := by
  refine ⟨140, 5, ?_⟩
  intro d sys Output callback z x hx
  let size := sys.publicSize + (pointWord z).length + 1
  have hs : 1 ≤ size := by dsimp [size]; omega
  have hpub : sys.publicSize = 2 * d + 1 + (2 * (natBits sys.box).length + 1 +
      (2 * (natBits sys.bound).length + 1)) + 1 := by
    simp [ShortSystem.publicSize, ShortSystem.publicWord, repairPack_len]
  have hd : d ≤ size := by dsimp only [size]; omega
  have hmSize : sys.magnitude.size ≤ size := by
    simp only [← Nat.size_eq_bits_len]
    change (natBits sys.magnitude).length ≤ size
    unfold ShortSystem.magnitude
    rw [max_def, max_def]
    split_ifs <;> first | (dsimp only [size]; omega) | (simpa [natBits] using hs)
  let B := (2 : ℕ) ^ size
  have hM : sys.magnitude ≤ B :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hmSize)
  have hdB : d ≤ B := hd.trans Nat.lt_two_pow_self.le
  have hD : gramBound sys ≤ 2 ^ (4 * size ^ 2) := by
    calc
      _ ≤ B ^ d * (B * B ^ 2) ^ d := Nat.mul_le_mul
        (d.factorial_le_pow.trans (Nat.pow_le_pow_left hdB _))
        (Nat.pow_le_pow_left (Nat.mul_le_mul hdB (Nat.pow_le_pow_left hM _)) _)
      _ = B ^ (4 * d) := by rw [← mul_pow, pow_mul]; congr 1; ring
      _ = 2 ^ (4 * size * d) := by dsimp only [B]; rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        calc
          4 * size * d ≤ 4 * size * size := Nat.mul_le_mul_left _ hd
          _ = 4 * size ^ 2 := by ring)
  have hstart : RepairInvariant sys z [] := by
    refine ⟨?_, by simp, by simp⟩
    have hi : LinearIndependent ℚ (fun i : Fin 0 => repairMatrix ([] : List (ShortRow d)) i) :=
      linearIndependent_empty_type
    exact hi
  obtain ⟨rows, ⟨hind, hlen, hrows⟩, rfl⟩ :=
    repairLoop_reached callback z (d + 1) [] hstart hx
  let A := repairMatrix rows
  let V := (A * A.transpose)⁻¹
  have hz (i : Fin d) : Height size (z i) := by
    apply repairRat_height
    have hi := repairPack_member (List.mem_ofFn.mpr ⟨i, rfl⟩ :
      ratBits (z i) ∈ List.ofFn (fun i => ratBits (z i)))
    exact hi.trans (by dsimp [size, pointWord, tab]; omega)
  have hzint (a : ℤ) (ha : a.natAbs ≤ sys.magnitude) : Height size (a : ℚ) := by
    have hBpos : 0 < B := by positivity
    exact ⟨by simpa using ha.trans hM, by simpa using Nat.succ_le_of_lt hBpos⟩
  have hrow (j : Fin rows.length) := sys.validRow_short (hrows _ (List.get_mem rows j)).1
  have hA (j : Fin rows.length) (i : Fin d) : Height size (A j i) :=
    hzint _ ((hrow j).2 i)
  have hV (i j : Fin rows.length) : Height (4 * size ^ 2) (V i j) := by
    obtain ⟨hn, hd⟩ := repairGramInverse_short hind hlen (fun row hm => (hrows row hm).1) i j
    exact ⟨hn.trans hD, hd.trans hD⟩
  have hs2 : size ≤ size ^ 2 := Nat.le_self_pow (by decide) _
  have hs3 : size ≤ size ^ 3 := Nat.le_self_pow (by decide) _
  have hs4 : size ≤ size ^ 4 := Nat.le_self_pow (by decide) _
  have h1s2 : 1 ≤ size ^ 2 := hs.trans hs2
  have h1s4 : 1 ≤ size ^ 4 := hs.trans hs4
  have hres (j : Fin rows.length) : Height (5 * size ^ 2) (repairResidual z rows j) := by
    have hv := repairHeight_sum Finset.univ (fun i => A j i * z i) (2 * size) (by
      intro i _
      simpa only [two_mul] using (hA j i).mul (hz i))
    have hn := (hzint _ (hrow j).1).sub hv
    apply hn.mono
    simp only [Finset.card_univ, Fintype.card_fin]
    calc
      size + (2 * size + 1) * d + 1 ≤ size + (2 * size + 1) * size + 1 := by gcongr
      _ ≤ _ := by nlinarith only [hs2, h1s2]
  let u := V *ᵥ repairResidual z rows
  have hu (j : Fin rows.length) : Height (10 * size ^ 3) (u j) := by
    have hy := repairHeight_sum Finset.univ (fun i => V j i * repairResidual z rows i)
      (9 * size ^ 2) (by
        intro i _
        convert (hV j i).mul (hres i) using 1
        ring)
    apply hy.mono
    simp only [Finset.card_univ, Fintype.card_fin]
    calc
      (9 * size ^ 2 + 1) * rows.length ≤ (9 * size ^ 2 + 1) * size := by
        gcongr
        exact hlen.trans hd
      _ ≤ _ := by nlinarith only [hs3]
  have hpoint (i : Fin d) : Height (14 * size ^ 4) (repairPoint z rows i) := by
    have hcorrection := repairHeight_sum Finset.univ (fun j => A j i * u j)
      (11 * size ^ 3) (by
        intro j _
        apply ((hA j i).mul (hu j)).mono
        nlinarith only [hs3])
    have hy := (hz i).add hcorrection
    apply hy.mono
    simp only [Finset.card_univ, Fintype.card_fin]
    calc
      size + (11 * size ^ 3 + 1) * rows.length + 1 ≤
          size + (11 * size ^ 3 + 1) * size + 1 := by
        gcongr
        exact hlen.trans hd
      _ ≤ _ := by nlinarith only [hs4, h1s4]
  change (pointWord (repairPoint z rows)).length ≤ 140 * size ^ 5
  rw [pointWord, tab, repairPack_len, List.map_ofFn, List.sum_ofFn]
  have hs5 : size ≤ size ^ 5 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ ∑ _ : Fin d, (2 * (4 * (14 * size ^ 4) + 9) + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := ratBitsBoundOfHeight (hpoint i)
      change 2 * (ratBits (repairPoint z rows i)).length + 1 ≤ _
      omega
    _ = d * (2 * (4 * (14 * size ^ 4) + 9) + 1) := by simp
    _ ≤ size * (2 * (4 * (14 * size ^ 4) + 9) + 1) := by gcongr
    _ ≤ _ := by nlinarith only [hs5]

end SantaClaus.Oracle
