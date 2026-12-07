import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagLookup
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyIndexCore
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedCodeNumeric
import Mathlib.Tactic

/-!
# Integer-only physical cell category program specification

A physical copied-item index is divided by the copy count. The expanded
row and good indices are classified into their three population blocks.
Original-good cells read one source tag; interpolation rows transform
that tag using only their integer stage and endpoint index. This is the
numeric function implemented by the forthcoming counted RAM loop.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every positive interpolation length gives a positive number of
intermediate rows for each source agent. -/
theorem interpolationBlockLength_pos (T : ℕ) (hT : 0 < T) :
    0 < 2 * T - 1 := by omega

/-- The index of an intermediate row within its source agent's block. -/
def numericInterpolationIndex
    (T : ℕ) (hT : 0 < T) (offset : ℕ) :
    Fin (2 * T - 1) :=
  ⟨offset % (2 * T - 1),
    Nat.mod_lt _ (interpolationBlockLength_pos T hT)⟩

/-- One expanded row and one expanded good yield their category by
natural arithmetic and a total source-array lookup. -/
def expandedNumericCellCategory
    (n k T d : ℕ) (hT : 0 < T)
    (sourceTags : List ℕ) (row good : ℕ) : ℕ :=
  let originals := n * k
  if good < originals then
    if row < originals then
      sourceTagAtNat n sourceTags (row / k) (good / k)
    else if row < 2 * originals then
      0
    else
      let off := row - 2 * originals
      let src := off / (2 * T - 1)
      let t := numericInterpolationIndex T hT off
      expandedInterpolationNumericCategory T t
        (sourceTagAtNat n sourceTags src (good / k))
  else if good < originals + universalGoodCount n k d then
    2
  else 0

/-- The physical copy label is discarded by one division; the category
is then the category of its original expanded good. -/
def expandedNumericPhysicalCategory
    (n k T d Q : ℕ) (hT : 0 < T)
    (sourceTags : List ℕ) (row item : ℕ) : ℕ :=
  expandedNumericCellCategory n k T d hT sourceTags
    row (item / Q)

/-- The numeric physical category is independent of its copy label. -/
theorem expandedNumericPhysicalCategory_copy
    {A n k T d Q : ℕ} (hT : 0 < T) (hQ : 0 < Q)
    (sourceTags : List ℕ) (row : ℕ)
    (g : Fin A) (c : Fin Q) :
    expandedNumericPhysicalCategory n k T d Q hT
      sourceTags row (finProdFinEquiv (g, c)).val =
      expandedNumericCellCategory n k T d hT
        sourceTags row g.val := by
  unfold expandedNumericPhysicalCategory
  rw [expandedPhysicalCopy_div hQ]

/-- Interpolation source-agent and row indices are obtained by quotient
and remainder after the two copy populations. -/
theorem interpolationBlock_div_mod
    {n k T : ℕ} (hT : 0 < T)
    (i : Fin n) (t : Fin (2 * T - 1)) :
    let row := 2 * n * k + (2 * T - 1) * i.val + t.val
    (row - 2 * (n * k)) / (2 * T - 1) = i.val ∧
      numericInterpolationIndex T hT
        (row - 2 * (n * k)) = t := by
  have hsub :
      2 * n * k + (2 * T - 1) * i.val + t.val -
        2 * (n * k) =
      (2 * T - 1) * i.val + t.val := by rw [Nat.mul_assoc]; omega
  dsimp only
  rw [hsub]
  have hpos : 0 < 2*T-1 := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  · apply Fin.ext
    change ((2*T-1)*i.val+t.val) % (2*T-1) = t.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]

/-- The integer-only cell classifier agrees with the named expanded
market for every finite agent and good. This is the pointwise semantic
contract of the physical category-array loop. -/
theorem expandedNumericCellCategory_named
    {n k T d : ℕ} (hT : 0 < T) (hk : 0 < k)
    (sourceTag : Fin n → Fin n → ℕ)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) :
    expandedNumericCellCategory n k T d hT
      (sourceTagArrayWords sourceTag)
      ((expandedAgentCode n k T) a).val
      ((expandedGoodCode n k T d) g).val =
        expandedNamedNumericCategory sourceTag a g := by
  rcases g with (g | g)
  · rcases g with (g | g)
    · rcases g with ⟨h, gc⟩
      have hgoodVal := expandedGoodCode_original_val
        (T := T) (d := d) h gc
      have hgood : k * h.val + gc.val < n * k :=
        copiedBlockIndex_lt h gc
      rcases a with (a | a)
      · rcases a with (a | a)
        · rcases a with ⟨i, ac⟩
          have hrowVal := expandedAgentCode_original_val
            (T := T) i ac
          have hrow : k * i.val + ac.val < n * k :=
            copiedBlockIndex_lt i ac
          have hdiv := originalBlock_div_copy hk i h ac gc
          simp [expandedNumericCellCategory,
            expandedNamedNumericCategory,
            hrowVal, hgoodVal, hrow, hgood,
            hdiv.1, hdiv.2,
            sourceTagAtNat_canonical]
        · rcases a with ⟨i, ac⟩
          have hrowVal := expandedAgentCode_reference_val
            (T := T) i ac
          have hsmall : k * i.val + ac.val < n * k :=
            copiedBlockIndex_lt i ac
          have hrowLow : ¬ n * k + k * i.val + ac.val < n * k := by
            omega
          have hrowHigh : n * k + k * i.val + ac.val <
              2 * (n * k) := by omega
          simp [expandedNumericCellCategory,
            expandedNamedNumericCategory,
            hrowVal, hgoodVal, hgood,
            hrowLow, hrowHigh]
      · rcases a with ⟨i, t⟩
        have hrowVal := expandedAgentCode_interpolation_val
          (k := k) i t
        have hrowLow :
            ¬ 2 * n * k + (2 * T - 1) * i.val + t.val <
              n * k := by rw [Nat.mul_assoc]; omega
        have hrowMiddle :
            ¬ 2 * n * k + (2 * T - 1) * i.val + t.val <
              2 * (n * k) := by rw [Nat.mul_assoc]; omega
        have hdivGood := (originalBlock_div_copy
          hk i h ⟨0, by omega⟩ gc).2
        have hoff := interpolationBlock_div_mod
          (n := n) (k := k) hT i t
        simp [expandedNumericCellCategory,
          expandedNamedNumericCategory,
          hrowVal, hgoodVal, hgood,
          hrowLow, hrowMiddle,
          hdivGood, hoff.1, hoff.2,
          sourceTagAtNat_canonical]
    · have hgoodVal := expandedGoodCode_universal_val
        (T := T) g
      have hgoodLow : ¬ n * k + g.val < n * k := by
        omega
      have hgoodHigh : n * k + g.val <
          n * k + universalGoodCount n k d := by
        omega
      simp [expandedNumericCellCategory,
        expandedNamedNumericCategory,
        hgoodVal, hgoodLow, hgoodHigh]
  · have hgoodVal := expandedGoodCode_zero_val g
    have hgoodLow :
        ¬ n * k + universalGoodCount n k d + g.val <
          n * k := by omega
    have hgoodHigh :
        ¬ n * k + universalGoodCount n k d + g.val <
          n * k + universalGoodCount n k d := by omega
    simp [expandedNumericCellCategory,
      expandedNamedNumericCategory,
      hgoodVal, hgoodLow, hgoodHigh]

/-- At a physical copied item, the numeric classifier agrees with the
named finite category. This includes the row and copy reindexings. -/
theorem expandedNumericPhysicalCategory_named
    {n k T d Q : ℕ} (hT : 0 < T) (hk : 0 < k)
    (hQ : 0 < Q)
    (sourceTag : Fin n → Fin n → ℕ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    expandedNumericPhysicalCategory n k T d Q hT
      (sourceTagArrayWords sourceTag) i.val z.val =
      expandedNamedNumericCategory sourceTag
        ((expandedAgentCode n k T).symm i)
        ((expandedGoodCode n k T d).symm
          ((finProdFinEquiv.symm z).1)) := by
  let a := (expandedAgentCode n k T).symm i
  let p := finProdFinEquiv.symm z
  let g := (expandedGoodCode n k T d).symm p.1
  have hi : ((expandedAgentCode n k T) a).val = i.val := by
    simp [a]
  have hg : ((expandedGoodCode n k T d) g).val = p.1.val := by
    simp [g]
  have hz : z = finProdFinEquiv p := by
    exact (finProdFinEquiv.apply_symm_apply z).symm
  calc
    expandedNumericPhysicalCategory n k T d Q hT
        (sourceTagArrayWords sourceTag) i.val z.val =
      expandedNumericCellCategory n k T d hT
        (sourceTagArrayWords sourceTag) i.val p.1.val := by
          rw [hz]
          exact expandedNumericPhysicalCategory_copy
            hT hQ (sourceTagArrayWords sourceTag)
              i.val p.1 p.2
    _ = expandedNamedNumericCategory sourceTag a g := by
          simpa only [hi, hg] using
            expandedNumericCellCategory_named hT hk sourceTag a g

end FairDivision.FE.Hardness
