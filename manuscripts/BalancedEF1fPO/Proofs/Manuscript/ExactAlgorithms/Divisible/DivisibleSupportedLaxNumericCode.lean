import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSupportedLaxProgram
import ArithmeticPrograms.LinearProgramming.LaxNumericCoefficientCode
import ArithmeticPrograms.LinearProgramming.LaxFlatProgramDatum

/-! Arithmetic coefficient classification for the divisible face LP. The
only nonliteral coefficients are signed copies of an original valuation or
the canonical equal-mass ratio. In particular, there is no determinant,
subset enumeration, or rational-arithmetic coefficient oracle. -/

set_option autoImplicit false

namespace FairDivision.FE.DivisibleSupportedLaxNumericCode

open DivisibleSupportedLaxProgram

def bank (a : Input) : List ℚ :=
  List.ofFn (fun c : Fin (columnCount a) =>
    a.values ((columnCode a).symm c).1 ((columnCode a).symm c).2) ++ [mass a]

def zero : ComparisonLaxNumericCode := ⟨0, 0, 0⟩
def one : ComparisonLaxNumericCode := ⟨1, 0, 0⟩
def minusOne : ComparisonLaxNumericCode := ⟨2, 0, 0⟩
def source (i negative : ℕ) : ComparisonLaxNumericCode := ⟨3, i, negative⟩

def afterColumns (n m : ℕ) := n * m + 2 * m

def afterRows (n m : ℕ) := afterColumns n m + 2 * n

def afterEnvy (n m : ℕ) := afterRows n m + n * n

/-- Entries of the upper-bound matrix, before the RHS/objective suffix. -/
def matrix (n m : ℕ) (allowed : List ℕ) (r c : ℕ) : ComparisonLaxNumericCode :=
  if r < n * m then
    if c = r then minusOne else zero
  else if r < n * m + m then
    if c % m = r - n * m then minusOne else zero
  else if r < afterColumns n m then
    if c % m = r - (n * m + m) then one else zero
  else if r < afterColumns n m + n then
    if c / m = r - afterColumns n m then minusOne else zero
  else if r < afterRows n m then
    if c / m = r - (afterColumns n m + n) then one else zero
  else if r < afterEnvy n m then
    let e := r - afterRows n m
    let i := e / n
    let j := e % n
    if i = j then zero else
    if c / m = i then source (i * m + c % m) 1 else
    if c / m = j then source (i * m + c % m) 0 else zero
  else if c = r - afterEnvy n m then
    if allowed.getD c 0 = 0 then one else zero
  else zero

def rhs (n m : ℕ) (r : ℕ) : ComparisonLaxNumericCode :=
  if r < n * m then zero
  else if r < n * m + m then minusOne
  else if r < afterColumns n m then one
  else if r < afterColumns n m + n then source (n * m) 1
  else if r < afterRows n m then source (n * m) 0
  else zero

def flat (a : Input) (t : ℕ) : ComparisonLaxNumericCode :=
  if t < rowCount a * columnCount a then
    matrix a.n a.m (mask a) (t / columnCount a) (t % columnCount a)
  else if t < rowCount a * columnCount a + rowCount a then
    rhs a.n a.m (t - rowCount a * columnCount a)
  else zero

theorem bank_length (a : Input) : (bank a).length = a.n * a.m + 1 := by
  simp [bank, columnCount]

/-- The private nested finite-sum equivalence has these literal row offsets.
Only values are exposed here; its inverse implementation need not be unfolded
when checking the arithmetic selector. -/
private theorem rowCode_val (a : Input) (r : DivisibleProgramRow a.n a.m) :
    (rowCode a r).val = match r with
      | .nonneg i g => (columnCode a (i, g)).val
      | .columnLower g => a.n * a.m + g.val
      | .columnUpper g => a.n * a.m + a.m + g.val
      | .rowLower i => afterColumns a.n a.m + i.val
      | .rowUpper i => afterColumns a.n a.m + a.n + i.val
      | .envy i j => afterRows a.n a.m + (j.val + a.n * i.val)
      | .supported i g => afterEnvy a.n a.m + (columnCode a (i, g)).val := by
  cases r with
  | nonneg i g => rfl
  | columnLower g => rfl
  | columnUpper g =>
      change a.n * a.m + (a.m + g.val) = a.n * a.m + a.m + g.val
      omega
  | rowLower i =>
      change a.n * a.m + (a.m + (a.m + i.val)) = _
      dsimp only [afterColumns]
      omega
  | rowUpper i =>
      change a.n * a.m + (a.m + (a.m + (a.n + i.val))) = _
      dsimp only [afterColumns]
      omega
  | envy i j =>
      change a.n * a.m + (a.m + (a.m + (a.n + (a.n +
        (j.val + a.n * i.val))))) = _
      dsimp only [afterRows, afterColumns]
      omega
  | supported i g =>
      change a.n * a.m + (a.m + (a.m + (a.n + (a.n +
        (a.n * a.n + (columnCode a (i, g)).val))))) = _
      dsimp only [afterEnvy, afterRows, afterColumns]
      omega

private theorem column_div (a : Input) (i : Fin a.n) (g : Fin a.m) :
    (columnCode a (i, g)).val / a.m = i.val := by
  have h := congrArg (fun k : Fin a.n × Fin a.m => k.1.val)
    ((columnCode a).symm_apply_apply (i, g))
  exact h

private theorem column_mod (a : Input) (i : Fin a.n) (g : Fin a.m) :
    (columnCode a (i, g)).val % a.m = g.val := by
  have h := congrArg (fun k : Fin a.n × Fin a.m => k.2.val)
    ((columnCode a).symm_apply_apply (i, g))
  exact h

private theorem column_val_eq (a : Input) (i j : Fin a.n) (g h : Fin a.m) :
    (columnCode a (i, g)).val = (columnCode a (j, h)).val ↔ i = j ∧ g = h := by
  constructor
  · intro he
    have hp := (columnCode a).injective (Fin.ext he)
    exact Prod.mk.inj hp
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem bank_column (a : Input) (i : Fin a.n) (g : Fin a.m) :
    (bank a).getD (columnCode a (i, g)).val 0 = a.values i g := by
  rw [bank, List.getD_append _ _ _ _ (by
    simpa only [List.length_ofFn] using (columnCode a (i, g)).isLt)]
  rw [List.getD_eq_getElem _ _ (by
    simpa only [List.length_ofFn] using (columnCode a (i, g)).isLt)]
  simp only [List.getElem_ofFn]
  have hIndex : (⟨(columnCode a (i, g)).val, (columnCode a (i, g)).isLt⟩ :
      Fin (columnCount a)) = columnCode a (i, g) := Fin.ext rfl
  rw [hIndex, Equiv.symm_apply_apply]

private theorem bank_source (a : Input) (i : Fin a.n) (g : Fin a.m) :
    (bank a).getD (i.val * a.m + g.val) 0 = a.values i g := by
  have hIndex : i.val * a.m + g.val = (columnCode a (i, g)).val := by
    change i.val * a.m + g.val = g.val + a.m * i.val
    ring
  rw [hIndex]
  exact bank_column a i g

private theorem bank_mass (a : Input) :
    (bank a).getD (a.n * a.m) 0 = mass a := by
  rw [bank, List.getD_append_right _ _ _ _ (by simp [columnCount])]
  simp only [List.length_ofFn, columnCount, Nat.sub_self]
  rfl

private theorem mask_column (a : Input) (i : Fin a.n) (g : Fin a.m) :
    (mask a).getD (columnCode a (i, g)).val 0 =
      if IsRationalMaximizer a.values a.beta a.zeta i g then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by
    simpa only [mask, List.length_ofFn] using (columnCode a (i, g)).isLt)]
  simp only [mask, List.getElem_ofFn]
  have hIndex : (⟨(columnCode a (i, g)).val, (columnCode a (i, g)).isLt⟩ :
      Fin (columnCount a)) = columnCode a (i, g) := Fin.ext rfl
  rw [hIndex, Equiv.symm_apply_apply]

theorem words_bank (a : Input) : words a = [a.n, a.m] ++
    (bank a).flatMap Lax109476.RationalEncoding.encodeRational ++ mask a := by
  have hRows : Lax109476Proofs.WordDecoding.encodeRows a.values =
      (List.ofFn fun c : Fin (columnCount a) =>
        a.values ((columnCode a).symm c).1 ((columnCode a).symm c).2).flatMap
          Lax109476.RationalEncoding.encodeRational := by
    rw [Lax109476Proofs.RamReadMatrix.encodeRows_flat]
    rfl
  simp only [words, bank, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [hRows]

/-- First normalize the arithmetic selector to a typed row code. Keeping
this step separate from rational interpretation avoids distributing the
value interpreter over a tree of seven undecided structure-valued tests. -/
private def typedMatrix (a : Input) : DivisibleProgramRow a.n a.m →
    (Fin a.n × Fin a.m) → ComparisonLaxNumericCode
  | .nonneg i g, c => if c = (i, g) then minusOne else zero
  | .columnLower g, c => if c.2 = g then minusOne else zero
  | .columnUpper g, c => if c.2 = g then one else zero
  | .rowLower i, c => if c.1 = i then minusOne else zero
  | .rowUpper i, c => if c.1 = i then one else zero
  | .envy i j, c =>
      if i = j then zero else
      if c.1 = i then source (i.val * a.m + c.2.val) 1 else
      if c.1 = j then source (i.val * a.m + c.2.val) 0 else zero
  | .supported i g, c =>
      if c = (i, g) then
        if IsRationalMaximizer a.values a.beta a.zeta i g then zero else one
      else zero

private theorem matrix_code (a : Input) (r : DivisibleProgramRow a.n a.m)
    (c : Fin a.n × Fin a.m) :
    matrix a.n a.m (mask a) (rowCode a r) (columnCode a c) = typedMatrix a r c := by
  rcases c with ⟨i, g⟩
  have hn := a.positive
  have hm := a.nonempty
  have hc : (columnCode a (i, g)).val < a.n * a.m := (columnCode a (i, g)).isLt
  cases r with
  | nonneg j h =>
      have hr : (columnCode a (j, h)).val < a.n * a.m := (columnCode a (j, h)).isLt
      simp only [rowCode_val, matrix, if_pos hr, typedMatrix]
      congr 1
      exact propext (by simpa only [Prod.mk.injEq] using column_val_eq a i j g h)
  | columnLower h =>
      have h0 : ¬a.n * a.m + h.val < a.n * a.m := by omega
      have h1 : a.n * a.m + h.val < a.n * a.m + a.m := by omega
      have hSub : a.n * a.m + h.val - a.n * a.m = h.val := by omega
      simp only [rowCode_val, matrix, if_neg h0, if_pos h1, hSub,
        column_mod, Fin.val_inj, typedMatrix]
  | columnUpper h =>
      have h0 : ¬a.n * a.m + a.m + h.val < a.n * a.m := by omega
      have h1 : ¬a.n * a.m + a.m + h.val < a.n * a.m + a.m := by omega
      have h2 : a.n * a.m + a.m + h.val < afterColumns a.n a.m := by
        dsimp only [afterColumns]
        omega
      have hSub : a.n * a.m + a.m + h.val - (a.n * a.m + a.m) = h.val := by omega
      simp only [rowCode_val, matrix, if_neg h0, if_neg h1, if_pos h2, hSub,
        column_mod, Fin.val_inj, typedMatrix]
  | rowLower j =>
      have h0 : ¬afterColumns a.n a.m + j.val < a.n * a.m := by
        dsimp only [afterColumns]; omega
      have h1 : ¬afterColumns a.n a.m + j.val < a.n * a.m + a.m := by
        dsimp only [afterColumns]; omega
      have h2 : ¬afterColumns a.n a.m + j.val < afterColumns a.n a.m := by omega
      have h3 : afterColumns a.n a.m + j.val < afterColumns a.n a.m + a.n := by omega
      simp only [rowCode_val, matrix, if_neg h0, if_neg h1, if_neg h2, if_pos h3,
        Nat.add_sub_cancel_left, column_div, Fin.val_inj, typedMatrix]
  | rowUpper j =>
      have h0 : ¬afterColumns a.n a.m + a.n + j.val < a.n * a.m := by
        dsimp only [afterColumns]; omega
      have h1 : ¬afterColumns a.n a.m + a.n + j.val < a.n * a.m + a.m := by
        dsimp only [afterColumns]; omega
      have h2 : ¬afterColumns a.n a.m + a.n + j.val < afterColumns a.n a.m := by omega
      have h3 : ¬afterColumns a.n a.m + a.n + j.val < afterColumns a.n a.m + a.n := by omega
      have h4 : afterColumns a.n a.m + a.n + j.val < afterRows a.n a.m := by
        dsimp only [afterRows]; omega
      simp only [rowCode_val, matrix, if_neg h0, if_neg h1, if_neg h2, if_neg h3,
        if_pos h4, Nat.add_sub_cancel_left, column_div, Fin.val_inj, typedMatrix]
  | envy j k =>
      let pair := k.val + a.n * j.val
      have hPair : pair < a.n * a.n := (finProdFinEquiv (j, k)).isLt
      have hDiv : pair / a.n = j.val := by
        dsimp only [pair]
        rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt k.isLt]
        simp only [Nat.zero_add]
      have hMod : pair % a.n = k.val := by
        dsimp only [pair]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
      have h0 : ¬afterRows a.n a.m + pair < a.n * a.m := by
        dsimp only [afterRows, afterColumns]; omega
      have h1 : ¬afterRows a.n a.m + pair < a.n * a.m + a.m := by
        dsimp only [afterRows, afterColumns]; omega
      have h2 : ¬afterRows a.n a.m + pair < afterColumns a.n a.m := by
        dsimp only [afterRows]; omega
      have h3 : ¬afterRows a.n a.m + pair < afterColumns a.n a.m + a.n := by
        dsimp only [afterRows]; omega
      have h4 : ¬afterRows a.n a.m + pair < afterRows a.n a.m := by omega
      have h5 : afterRows a.n a.m + pair < afterEnvy a.n a.m := by
        dsimp only [afterEnvy]; omega
      simp only [rowCode_val]
      change matrix a.n a.m (mask a) (afterRows a.n a.m + pair)
        (columnCode a (i, g)).val = _
      simp only [matrix, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
        if_pos h5, Nat.add_sub_cancel_left, hDiv, hMod, column_div, column_mod,
        Fin.val_inj, typedMatrix]
  | supported j h =>
      let index := (columnCode a (j, h)).val
      have hr : index < a.n * a.m := (columnCode a (j, h)).isLt
      have h0 : ¬afterEnvy a.n a.m + index < a.n * a.m := by
        dsimp only [afterEnvy, afterRows, afterColumns]; omega
      have h1 : ¬afterEnvy a.n a.m + index < a.n * a.m + a.m := by
        dsimp only [afterEnvy, afterRows, afterColumns]; omega
      have h2 : ¬afterEnvy a.n a.m + index < afterColumns a.n a.m := by
        dsimp only [afterEnvy, afterRows]; omega
      have h3 : ¬afterEnvy a.n a.m + index < afterColumns a.n a.m + a.n := by
        dsimp only [afterEnvy, afterRows]; omega
      have h4 : ¬afterEnvy a.n a.m + index < afterRows a.n a.m := by
        dsimp only [afterEnvy]; omega
      have h5 : ¬afterEnvy a.n a.m + index < afterEnvy a.n a.m := by omega
      simp only [rowCode_val]
      change matrix a.n a.m (mask a) (afterEnvy a.n a.m + index)
        (columnCode a (i, g)).val = _
      simp only [matrix, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
        if_neg h5, Nat.add_sub_cancel_left, index, column_val_eq, typedMatrix,
        Prod.mk.injEq]
      by_cases hi : i = j <;> by_cases hg : g = h
      · subst i; subst g
        have hMask : (mask a).getD (columnCode a (j, h)).val 0 =
            if IsRationalMaximizer a.values a.beta a.zeta j h then 1 else 0 :=
          mask_column a j h
        rw [hMask]
        by_cases hmax : IsRationalMaximizer a.values a.beta a.zeta j h <;>
          simp [hmax]
      all_goals simp only [hi, hg, and_false, false_and, ite_false]

private def typedRhs (a : Input) : DivisibleProgramRow a.n a.m → ComparisonLaxNumericCode
  | .nonneg _ _ => zero
  | .columnLower _ => minusOne
  | .columnUpper _ => one
  | .rowLower _ => source (a.n * a.m) 1
  | .rowUpper _ => source (a.n * a.m) 0
  | .envy _ _ => zero
  | .supported _ _ => zero

private theorem rhs_code (a : Input) (r : DivisibleProgramRow a.n a.m) :
    rhs a.n a.m (rowCode a r) = typedRhs a r := by
  have hn := a.positive
  have hm := a.nonempty
  cases r with
  | nonneg i g | supported i g =>
      have hc : (columnCode a (i, g)).val < a.n * a.m := (columnCode a (i, g)).isLt
      simp only [rowCode_val, rhs, afterColumns, afterRows, afterEnvy]
      split_ifs <;> first | rfl | omega
  | columnLower g | columnUpper g | rowLower i | rowUpper i =>
      simp only [rowCode_val, rhs, afterColumns, afterRows]
      split_ifs <;> first | rfl | omega
  | envy i j =>
      have hPair : j.val + a.n * i.val < a.n * a.n := (finProdFinEquiv (i, j)).isLt
      simp only [rowCode_val, rhs, afterColumns, afterRows]
      split_ifs <;> first | rfl | omega

theorem matrix_value (a : Input) (r : DivisibleProgramRow a.n a.m)
    (c : Fin a.n × Fin a.m) :
    comparisonLaxNumericValue (bank a)
      (matrix a.n a.m (mask a) (rowCode a r) (columnCode a c)) =
        -divisibleProgramA a.values a.beta a.zeta r c := by
  rw [matrix_code]
  rcases c with ⟨i, g⟩
  cases r with
  | nonneg j h =>
      by_cases he : (i, g) = (j, h) <;>
        simp only [typedMatrix, divisibleProgramA, he, ite_true, ite_false,
          zero, minusOne, comparisonLaxNumericValue] <;> norm_num
  | columnLower h | columnUpper h =>
      by_cases he : g = h <;>
        simp only [typedMatrix, divisibleProgramA, Prod.snd, he, ite_true,
          ite_false, zero, one, minusOne, comparisonLaxNumericValue] <;> norm_num
  | rowLower j | rowUpper j =>
      by_cases he : i = j <;>
        simp only [typedMatrix, divisibleProgramA, Prod.fst, he, ite_true,
          ite_false, zero, one, minusOne, comparisonLaxNumericValue] <;> norm_num
  | envy j k =>
      by_cases he : j = k
      · subst k
        simp [typedMatrix, divisibleProgramA, zero, comparisonLaxNumericValue]
      · by_cases hij : i = j
        · subst i
          simpa [typedMatrix, divisibleProgramA, source, zero,
            comparisonLaxNumericValue, he] using
            congrArg (fun q : ℚ => -q) (bank_source a j g)
        · by_cases hik : i = k
          · subst i
            simpa [typedMatrix, divisibleProgramA, source, zero,
              comparisonLaxNumericValue, he, Ne.symm he] using bank_source a j g
          · simp [typedMatrix, divisibleProgramA, zero, comparisonLaxNumericValue,
              he, hij, hik]
  | supported j h =>
      by_cases he : (i, g) = (j, h)
      · have hi : i = j := congrArg Prod.fst he
        have hg : g = h := congrArg Prod.snd he
        subst i
        subst g
        by_cases hmax : IsRationalMaximizer a.values a.beta a.zeta j h <;>
          simp [typedMatrix, divisibleProgramA, zero, one,
            comparisonLaxNumericValue, hmax]
      · simp [typedMatrix, divisibleProgramA, zero, comparisonLaxNumericValue, he]

theorem rhs_value (a : Input) (r : DivisibleProgramRow a.n a.m) :
    comparisonLaxNumericValue (bank a) (rhs a.n a.m (rowCode a r)) =
      -divisibleProgramB a.beta a.zeta r := by
  rw [rhs_code]
  cases r with
  | rowLower i =>
      simpa [typedRhs, divisibleProgramB, source, comparisonLaxNumericValue, mass] using
        congrArg (fun q : ℚ => -q) (bank_mass a)
  | rowUpper i =>
      simpa [typedRhs, divisibleProgramB, source, comparisonLaxNumericValue, mass] using bank_mass a
  | nonneg i g | columnLower g | columnUpper g | envy i j | supported i g =>
      norm_num [typedRhs, divisibleProgramB, zero, one, minusOne, comparisonLaxNumericValue]

theorem matrix_bounds (a : Input) (r c : ℕ)
    (hr : r < rowCount a) (hc : c < columnCount a) :
    (matrix a.n a.m (mask a) r c).kind ≤ 3 ∧
      ((matrix a.n a.m (mask a) r c).kind = 3 →
        (matrix a.n a.m (mask a) r c).bankIndex < (bank a).length ∧
        (matrix a.n a.m (mask a) r c).negative ≤ 1) := by
  have hm := a.nonempty
  have hn := a.positive
  have hColumnItem := Nat.mod_lt c hm
  have hIndex (hRange : r < afterEnvy a.n a.m) :
      (r - afterRows a.n a.m) / a.n * a.m + c % a.m < a.n * a.m + 1 := by
    have hOffset : r - afterRows a.n a.m < a.n * a.n := by
      have hPositive : 0 < a.n * a.n := Nat.mul_pos hn hn
      dsimp only [afterEnvy] at hRange
      omega
    have hi : (r - afterRows a.n a.m) / a.n < a.n :=
      (Nat.div_lt_iff_lt_mul hn).2 hOffset
    have hMul := Nat.mul_le_mul_right a.m (Nat.succ_le_iff.mpr hi)
    nlinarith
  dsimp only [matrix]
  split_ifs <;> simp [zero, one, minusOne, source, bank_length]
  all_goals
    have hSource := hIndex (by assumption)
    omega

private theorem rhs_bounds (a : Input) (r : ℕ) :
    (rhs a.n a.m r).kind ≤ 3 ∧
      ((rhs a.n a.m r).kind = 3 →
        (rhs a.n a.m r).bankIndex < (bank a).length ∧
        (rhs a.n a.m r).negative ≤ 1) := by
  unfold rhs
  split_ifs <;> simp [zero, one, minusOne, source, bank_length]

theorem flat_bounds (a : Input) (t : ℕ)
    (ht : t < (FairDivision.Optimization.flatProgramData (program a)).length) :
    (flat a t).kind ≤ 3 ∧
      ((flat a t).kind = 3 → (flat a t).bankIndex < (bank a).length ∧
        (flat a t).negative ≤ 1) := by
  have hN : 0 < columnCount a := Nat.mul_pos a.positive a.nonempty
  by_cases hMatrix : t < rowCount a * columnCount a
  · simpa only [flat, if_pos hMatrix] using matrix_bounds a (t / columnCount a)
      (t % columnCount a) ((Nat.div_lt_iff_lt_mul hN).2 hMatrix)
      (Nat.mod_lt t hN)
  · by_cases hRhs : t < rowCount a * columnCount a + rowCount a
    · simpa only [flat, if_neg hMatrix, if_pos hRhs] using
        rhs_bounds a (t - rowCount a * columnCount a)
    · simp [flat, hMatrix, hRhs, zero]

theorem flat_value (a : Input) (t : ℕ)
    (ht : t < (FairDivision.Optimization.flatProgramData (program a)).length) :
    comparisonLaxNumericValue (bank a) (flat a t) =
      (FairDivision.Optimization.flatProgramData (program a)).getD t 0 := by
  have hN : 0 < columnCount a := Nat.mul_pos a.positive a.nonempty
  have ht' : t < rowCount a * columnCount a + rowCount a + columnCount a := by
    simpa only [FairDivision.Optimization.flatProgramData_length] using ht
  rw [FairDivision.Optimization.flatProgramData_getD_eq_datum (program a) ⟨t, ht'⟩]
  by_cases hMatrix : t < rowCount a * columnCount a
  · let r : Fin (rowCount a) := ⟨t / columnCount a, (Nat.div_lt_iff_lt_mul hN).2 hMatrix⟩
    let c : Fin (columnCount a) := ⟨t % columnCount a, Nat.mod_lt t hN⟩
    simpa only [flat, if_pos hMatrix, FairDivision.Optimization.flatProgramDatum,
      dif_pos hMatrix, program, r, c, Fin.divNat, Fin.modNat, Equiv.apply_symm_apply] using
      matrix_value a ((rowCode a).symm r) ((columnCode a).symm c)
  · by_cases hRhs : t < rowCount a * columnCount a + rowCount a
    · let r : Fin (rowCount a) := ⟨t - rowCount a * columnCount a, by omega⟩
      simpa only [flat, if_neg hMatrix, if_pos hRhs,
        FairDivision.Optimization.flatProgramDatum, dif_neg hMatrix,
        dif_pos hRhs, program, r, Equiv.apply_symm_apply] using
        rhs_value a ((rowCode a).symm r)
    · simp [flat, hMatrix, hRhs, zero, comparisonLaxNumericValue,
        FairDivision.Optimization.flatProgramDatum, program]

end FairDivision.FE.DivisibleSupportedLaxNumericCode
