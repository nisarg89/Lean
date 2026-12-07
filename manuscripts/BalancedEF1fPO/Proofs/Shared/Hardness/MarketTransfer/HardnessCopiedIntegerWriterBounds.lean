import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessFramedRationalTableWriterRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedIntegerWord
import Mathlib.Tactic

/-!
# Uniform RAM field bounds for physical copied-market integer entries

All physical entries in either branch are integers in `[-4T,4T]`.
Consequently the generic rational-entry writer can use one word cap and
one fixed per-entry bit-length ruler. These are bounds on the actual
canonical sign, numerator, denominator, and zigzag code, not just on the
mathematical values.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A bounded integer has a bounded canonical rational code. -/
theorem boundedIntegerRationalWriterFields
    (T B : ℕ) (z : ℤ)
    (hz : -((4 * T : ℕ) : ℤ) ≤ z ∧
      z ≤ ((4 * T : ℕ) : ℤ))
    (hB : 8 * T + 3 < B) :
    2 * (z : ℚ).num.natAbs + 1 < B ∧
      (z : ℚ).den < B := by
  have habs : z.natAbs ≤ 4 * T := by omega
  simp only [Rat.num_intCast, Rat.den_intCast]
  constructor
  · omega
  · omega

/-- One bit-size ruler works for both positive and negative integer
entries, including zero. -/
theorem boundedIntegerRationalWriterSize
    (T : ℕ) (z : ℤ)
    (hz : -((4 * T : ℕ) : ℤ) ≤ z ∧
      z ≤ ((4 * T : ℕ) : ℤ)) :
    (Equiv.intEquivNat (z : ℚ).num).size +
        (z : ℚ).den.size ≤
      Nat.size (8 * T + 1) + 1 := by
  have habs : z.natAbs ≤ 4 * T := by omega
  have hzigzag : Equiv.intEquivNat z ≤ 8 * T + 1 := by
    exact (FairDivision.FE.intEquivNat_le_twice_natAbs z).trans
      (by omega)
  have hsize := Nat.size_le_size hzigzag
  simpa [Rat.num_intCast, Rat.den_intCast] using
    (show (Equiv.intEquivNat z).size + 1 ≤
      Nat.size (8 * T + 1) + 1 by omega)

private theorem member_rowMajorRationalEntries
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    {q : ℚ} (hq : q ∈ rowMajorRationalEntries v) :
    ∃ i : Fin n, ∃ g : Fin m, q = v i g := by
  rcases List.mem_flatMap.mp hq with ⟨i, _, hi⟩
  rcases List.mem_map.mp hi with ⟨g, _, rfl⟩
  exact ⟨i, g, rfl⟩

/-- Any bounded integer table satisfies the represented-table writer's
canonical field cap. -/
theorem boundedIntegerTable_writerFields
    {n m : ℕ} (T B : ℕ) (v : Fin n → Fin m → ℤ)
    (hbound : ∀ i g,
      -((4 * T : ℕ) : ℤ) ≤ v i g ∧
        v i g ≤ ((4 * T : ℕ) : ℤ))
    (hB : 8 * T + 3 < B) :
    ∀ q ∈ rowMajorRationalEntries
      (fun i g => (v i g : ℚ)),
      2 * q.num.natAbs + 1 < B ∧ q.den < B := by
  intro q hq
  obtain ⟨i, g, rfl⟩ :=
    member_rowMajorRationalEntries _ hq
  exact boundedIntegerRationalWriterFields T B
    (v i g) (hbound i g) hB

/-- The same table has a fixed per-entry zigzag-plus-denominator ruler. -/
theorem boundedIntegerTable_writerSize
    {n m : ℕ} (T : ℕ) (v : Fin n → Fin m → ℤ)
    (hbound : ∀ i g,
      -((4 * T : ℕ) : ℤ) ≤ v i g ∧
        v i g ≤ ((4 * T : ℕ) : ℤ)) :
    ∀ q ∈ rowMajorRationalEntries
      (fun i g => (v i g : ℚ)),
      (Equiv.intEquivNat q.num).size + q.den.size ≤
        Nat.size (8 * T + 1) + 1 := by
  intro q hq
  obtain ⟨i, g, rfl⟩ :=
    member_rowMajorRationalEntries _ hq
  exact boundedIntegerRationalWriterSize T
    (v i g) (hbound i g)

/-- The physical copied-goods table meets the generic writer cap. -/
theorem expandedCopiedGoods_writerFields
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) (B : ℕ)
    (hB : 8 * T + 3 < B) :
    ∀ q ∈ rowMajorRationalEntries
      (fun i z =>
        (expandedCopiedGoodsIntegerEntry
          (k := k) (Q := Q) (d := d) hT u i z : ℚ)),
      2 * q.num.natAbs + 1 < B ∧ q.den < B :=
  boundedIntegerTable_writerFields T B
    (fun i z => expandedCopiedGoodsIntegerEntry
      (k := k) (Q := Q) (d := d) hT u i z)
    (fun i z => expandedCopiedGoodsIntegerEntry_bounds hT u i z)
    hB

/-- The physical copied-chores table meets the same cap. -/
theorem expandedCopiedChores_writerFields
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) (B : ℕ)
    (hB : 8 * T + 3 < B) :
    ∀ q ∈ rowMajorRationalEntries
      (fun i z =>
        (expandedCopiedChoresIntegerEntry
          (k := k) (Q := Q) (d := d) hT u i z : ℚ)),
      2 * q.num.natAbs + 1 < B ∧ q.den < B :=
  boundedIntegerTable_writerFields T B
    (fun i z => expandedCopiedChoresIntegerEntry
      (k := k) (Q := Q) (d := d) hT u i z)
    (fun i z => expandedCopiedChoresIntegerEntry_bounds hT u i z)
    hB

/-- Uniform encoded-entry length for physical copied goods. -/
theorem expandedCopiedGoods_writerSize
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    ∀ q ∈ rowMajorRationalEntries
      (fun i z =>
        (expandedCopiedGoodsIntegerEntry
          (k := k) (Q := Q) (d := d) hT u i z : ℚ)),
      (Equiv.intEquivNat q.num).size + q.den.size ≤
        Nat.size (8 * T + 1) + 1 :=
  boundedIntegerTable_writerSize T
    (fun i z => expandedCopiedGoodsIntegerEntry
      (k := k) (Q := Q) (d := d) hT u i z)
    (fun i z => expandedCopiedGoodsIntegerEntry_bounds hT u i z)

/-- Uniform encoded-entry length for physical copied chores. -/
theorem expandedCopiedChores_writerSize
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    ∀ q ∈ rowMajorRationalEntries
      (fun i z =>
        (expandedCopiedChoresIntegerEntry
          (k := k) (Q := Q) (d := d) hT u i z : ℚ)),
      (Equiv.intEquivNat q.num).size + q.den.size ≤
        Nat.size (8 * T + 1) + 1 :=
  boundedIntegerTable_writerSize T
    (fun i z => expandedCopiedChoresIntegerEntry
      (k := k) (Q := Q) (d := d) hT u i z)
    (fun i z => expandedCopiedChoresIntegerEntry_bounds hT u i z)

end FairDivision.FE.Hardness
