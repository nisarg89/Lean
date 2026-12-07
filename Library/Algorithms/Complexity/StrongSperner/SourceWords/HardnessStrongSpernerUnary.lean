import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerSource
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource

/-!
# Unary-coordinate count with one exceptional input wire

The selection-stage proof uses the fact that two good copies can differ
only at the (at most one) impure original input in a coordinate block.
Mathlib's finite-set subset and union-cardinality lemmas bound the two
unary one-counts by one. The later module will turn these counts into
`Fin M` coordinates and prove the `ℓ∞` cluster condition.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Number of one bits in a unary coordinate block. -/
def unaryOneCount {M : ℕ} (bits : Fin M → PureValue) : ℕ :=
  (Finset.univ.filter (fun j => bits j = .one)).card

/-- Changing at most one input wire changes the unary one-count by at most
one in this direction. -/
theorem unaryOneCount_le_add_one_of_agree_except {M : ℕ}
    (a b : Fin M → PureValue) (exception : Fin M)
    (hag : ∀ j, j ≠ exception → a j = b j) :
    unaryOneCount a ≤ unaryOneCount b + 1 := by
  classical
  let A : Finset (Fin M) := Finset.univ.filter (fun j => a j = .one)
  let B : Finset (Fin M) := Finset.univ.filter (fun j => b j = .one)
  have hsubset : A ⊆ B ∪ {exception} := by
    intro j hj
    by_cases heq : j = exception
    · exact Finset.mem_union.mpr (Or.inr (by simp [heq]))
    · have ha : a j = .one := by simpa [A] using hj
      have hb : b j = .one := (hag j heq).symm.trans ha
      exact Finset.mem_union.mpr (Or.inl (by simp [B, hb]))
  calc
    unaryOneCount a = A.card := rfl
    _ ≤ (B ∪ {exception}).card := Finset.card_le_card hsubset
    _ ≤ B.card + ({exception} : Finset (Fin M)).card :=
      Finset.card_union_le B {exception}
    _ = unaryOneCount b + 1 := by simp [unaryOneCount, B]

/-- The two unary one-counts are within one whenever the bitstrings agree
outside one exceptional original wire. -/
theorem unaryOneCounts_close_of_agree_except {M : ℕ}
    (a b : Fin M → PureValue) (exception : Fin M)
    (hag : ∀ j, j ≠ exception → a j = b j) :
    unaryOneCount a ≤ unaryOneCount b + 1 ∧
      unaryOneCount b ≤ unaryOneCount a + 1 := by
  exact ⟨unaryOneCount_le_add_one_of_agree_except a b exception hag,
    unaryOneCount_le_add_one_of_agree_except b a exception
      (fun j hj => (hag j hj).symm)⟩

/-- The paper interprets the all-zero unary word as grid coordinate 1;
`Fin M` represents that coordinate by 0. Otherwise it subtracts one from
the number of one bits. -/
def unaryGridCoord {M : ℕ} (hM : 2 ≤ M)
    (bits : Fin M → PureValue) : Fin M :=
  ⟨max 1 (unaryOneCount bits) - 1, by
    have hcount : unaryOneCount bits ≤ M := by
      unfold unaryOneCount
      simpa using
        (Finset.card_filter_le (Finset.univ : Finset (Fin M))
          (fun j => bits j = PureValue.one))
    have hmax : max 1 (unaryOneCount bits) ≤ M :=
      max_le (by omega) hcount
    omega⟩

/-- The unary grid coordinates of two good copies are within one whenever
only one original input wire can vary. -/
theorem unaryGridCoords_close_of_agree_except {M : ℕ} (hM : 2 ≤ M)
    (a b : Fin M → PureValue) (exception : Fin M)
    (hag : ∀ j, j ≠ exception → a j = b j) :
    (unaryGridCoord hM a).val ≤ (unaryGridCoord hM b).val + 1 ∧
      (unaryGridCoord hM b).val ≤ (unaryGridCoord hM a).val + 1 := by
  have hcount := unaryOneCounts_close_of_agree_except a b exception hag
  unfold unaryGridCoord
  dsimp
  omega

/-- An all-zero unary word names the lower grid boundary. -/
theorem unaryGridCoord_all_zero {M : ℕ} (hM : 2 ≤ M)
    (bits : Fin M → PureValue) (hzero : ∀ j, bits j = .zero) :
    (unaryGridCoord hM bits).val = 0 := by
  have hcount : unaryOneCount bits = 0 := by
    simp [unaryOneCount, hzero]
  simp [unaryGridCoord, hcount]

/-- An all-one unary word names the upper grid boundary. -/
theorem unaryGridCoord_all_one {M : ℕ} (hM : 2 ≤ M)
    (bits : Fin M → PureValue) (hone : ∀ j, bits j = .one) :
    (unaryGridCoord hM bits).val = M - 1 := by
  have hcount : unaryOneCount bits = M := by
    simp [unaryOneCount, hone]
  simp [unaryGridCoord, hcount, show 1 ≤ M by omega]

/-- The manuscript's first Selection Lemma clause after the sorting
stage has made all but one original unary input pure: two good copies
represent adjacent grid coordinates. -/
theorem goodUnaryCoords_close_of_one_impure_root {M K : ℕ}
    (hM : 2 ≤ M) (roots : Fin M → PureValue)
    (copies : Fin K → Fin M → PureValue) (good : Finset (Fin K))
    (exception : Fin M)
    (hroots : ∀ j : Fin M, j ≠ exception → (roots j).IsPure)
    (hcopy : ∀ k ∈ good, ∀ j : Fin M,
      (roots j).IsPure → copies k j = roots j)
    (a b : Fin K) (ha : a ∈ good) (hb : b ∈ good) :
    (unaryGridCoord hM (copies a)).val ≤
      (unaryGridCoord hM (copies b)).val + 1 ∧
    (unaryGridCoord hM (copies b)).val ≤
      (unaryGridCoord hM (copies a)).val + 1 := by
  apply unaryGridCoords_close_of_agree_except hM
    (copies a) (copies b) exception
  intro j hne
  have hpure := hroots j hne
  calc
    copies a j = roots j := hcopy a ha j hpure
    _ = copies b j := (hcopy b hb j hpure).symm

/-- Decode all unary coordinate blocks of one circuit copy. -/
def unaryPoint {N M K : ℕ} (hM : 2 ≤ M)
    (copies : Fin K → Fin N → Fin M → PureValue)
    (k : Fin K) : Fin N → Fin M :=
  fun i => unaryGridCoord hM (copies k i)

/-- The coordinatewise one-exception argument gives the unit cluster of
all good copies used in StrongSperner. -/
theorem goodUnaryPoints_cluster {N M K : ℕ} (hM : 2 ≤ M)
    (roots : Fin N → Fin M → PureValue)
    (copies : Fin K → Fin N → Fin M → PureValue)
    (good : Finset (Fin K)) (exception : Fin N → Fin M)
    (hroots : ∀ i j, j ≠ exception i → (roots i j).IsPure)
    (hcopy : ∀ k ∈ good, ∀ i j,
      (roots i j).IsPure → copies k i j = roots i j) :
    ∀ a ∈ good, ∀ b ∈ good, ∀ i,
      (unaryPoint hM copies a i).val ≤
        (unaryPoint hM copies b i).val + 1 ∧
      (unaryPoint hM copies b i).val ≤
        (unaryPoint hM copies a i).val + 1 := by
  intro a ha b hb i
  exact goodUnaryCoords_close_of_one_impure_root hM
    (roots i) (fun k => copies k i) good (exception i)
    (hroots i) (fun k hk j hp => hcopy k hk i j hp)
    a b ha hb

end FairDivision.FE.Hardness
