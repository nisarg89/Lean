import RequestProject.Dvoretzky.Lemma1Partial
import FairDivision.Cake.IntervalTemplates.Transport
import Mathlib.Data.ZMod.Basic

/-! Ordered cuts and label lengths in ambient coordinates of the cake template join.

Every column supplies one interval for each label. Its right endpoint uses that label's
coordinate, so it collapses at zero and equals the full column's right cut otherwise.
-/

namespace FairDivision.Cake.IntervalTemplates.JoinMap

open scoped BigOperators

noncomputable section

variable {G : Type} [Fintype G] {N : ℕ}

abbrev Coordinates (G : Type) (N : ℕ) := Fin N → G → ℝ

def columnLength (x : Coordinates G N) (column : Fin N) : ℝ :=
  ∑ label, x column label

def labelLength (x : Coordinates G N) (label : G) : ℝ :=
  ∑ column, x column label

def cut (x : Coordinates G N) (index : ℕ) : ℝ :=
  ∑ column : Fin N, if column.val < index then columnLength x column else 0

theorem continuous_columnLength : Continuous (columnLength : Coordinates G N → Fin N → ℝ) := by
  apply continuous_pi
  intro column
  exact continuous_finsetSum _ fun label _ =>
    (continuous_apply label).comp (continuous_apply column)

omit [Fintype G] in
theorem continuous_labelLength : Continuous (labelLength : Coordinates G N → G → ℝ) := by
  apply continuous_pi
  intro label
  exact continuous_finsetSum _ fun column _ =>
    (continuous_apply label).comp (continuous_apply column)

theorem continuous_cut (index : ℕ) : Continuous (fun x : Coordinates G N => cut x index) := by
  apply continuous_finsetSum
  intro column _
  by_cases h : column.val < index
  · simp only [ite_eq_left h]
    exact (continuous_apply column).comp continuous_columnLength
  · simp only [ite_eq_right h]
    exact continuous_const

theorem coordinate_eq_columnLength_of_ne_zero {x : Coordinates G N}
    (hx : x ∈ Dvoretzky.GroupJoin G N) {column : Fin N} {label : G}
    (hnonzero : x column label ≠ 0) : x column label = columnLength x column := by
  classical
  symm
  unfold columnLength
  apply Finset.sum_eq_single label
  · intro other _ hne
    by_contra hother
    exact hne (hx.2.1 column other label hother hnonzero)
  · simp

theorem coordinate_eq_zero_of_columnLength_eq_zero {x : Coordinates G N}
    (hx : x ∈ Dvoretzky.GroupJoin G N) {column : Fin N}
    (hzero : columnLength x column = 0) (label : G) : x column label = 0 := by
  by_contra hnonzero
  exact hnonzero ((coordinate_eq_columnLength_of_ne_zero hx hnonzero).trans hzero)

theorem labelLength_nonneg {x : Coordinates G N} (hx : x ∈ Dvoretzky.GroupJoin G N)
    (label : G) : 0 ≤ labelLength x label :=
  Finset.sum_nonneg fun column _ => hx.1 column label

theorem sum_labelLength {x : Coordinates G N} (hx : x ∈ Dvoretzky.GroupJoin G N) :
    ∑ label, labelLength x label = 1 := by
  unfold labelLength
  rw [Finset.sum_comm]
  exact hx.2.2

@[simp] theorem cut_zero (x : Coordinates G N) : cut x 0 = 0 := by
  simp [cut]

theorem cut_end {x : Coordinates G N} (hx : x ∈ Dvoretzky.GroupJoin G N) : cut x N = 1 := by
  simpa only [cut, Fin.is_lt, ite_true, columnLength] using hx.2.2

theorem cut_succ (x : Coordinates G N) (column : Fin N) :
    cut x (column.val + 1) = cut x column.val + columnLength x column := by
  classical
  have hsingle : (∑ other : Fin N, if other = column then columnLength x other else 0) =
      columnLength x column := by simp
  conv_rhs => rw [← hsingle, cut, ← Finset.sum_add_distrib]
  unfold cut
  apply Finset.sum_congr rfl
  intro other _
  rcases lt_trichotomy other.val column.val with hlt | heq | hgt
  · have hne : other ≠ column := fun h => (ne_of_lt hlt) (congrArg Fin.val h)
    simp [hlt, Nat.lt_succ_of_lt hlt, hne]
  · have hsame : other = column := Fin.ext heq
    subst other
    simp
  · have hne : other ≠ column := fun h => (ne_of_gt hgt) (congrArg Fin.val h)
    rw [ite_eq_right (not_lt_of_ge (Nat.succ_le_of_lt hgt)),
      ite_eq_right (not_lt_of_ge hgt.le), ite_eq_right hne, add_zero]

theorem cut_mono {x : Coordinates G N} (hx : x ∈ Dvoretzky.GroupJoin G N) :
    Monotone (cut x) := by
  intro lower upper hle
  apply Finset.sum_le_sum
  intro column _
  by_cases hlow : column.val < lower
  · simp [hlow, hlow.trans_le hle]
  · by_cases hhigh : column.val < upper
    · simpa [hlow, hhigh, columnLength] using
        (Finset.sum_nonneg fun label _ => hx.1 column label)
    · simp [hlow, hhigh]

omit [Fintype G] in
theorem labelLength_joinAct [Group G] (g : G) (x : Coordinates G N) (label : G) :
    labelLength (Dvoretzky.joinAct g x) label = labelLength x (label * g) := rfl

theorem columnLength_joinAct [Group G] (g : G) (x : Coordinates G N) (column : Fin N) :
    columnLength (Dvoretzky.joinAct g x) column = columnLength x column :=
  Equiv.sum_comp (Equiv.mulRight g) (x column)

theorem cut_joinAct [Group G] (g : G) (x : Coordinates G N) (index : ℕ) :
    cut (Dvoretzky.joinAct g x) index = cut x index := by
  simp only [cut, columnLength_joinAct]

abbrev Source (G : Type) [Fintype G] (N : ℕ) := Dvoretzky.GroupJoin G N

def sourceAct [Group G] (g : G) (x : Source G N) : Source G N :=
  ⟨Dvoretzky.joinAct g x.val, Dvoretzky.joinAct_mem g x.property⟩

def templateCut (x : Source G N) (index : ℕ) : ℝ := 3 * cut x.val index

def templateLabelLength (x : Source G N) (label : G) : ℝ := 3 * labelLength x.val label

theorem continuous_templateCut (index : ℕ) :
    Continuous (fun x : Source G N => templateCut x index) :=
  continuous_const.mul ((continuous_cut index).comp continuous_subtype_val)

theorem continuous_templateLabelLength :
    Continuous (templateLabelLength : Source G N → G → ℝ) := by
  apply continuous_pi
  intro label
  exact continuous_const.mul
    ((continuous_apply label).comp (continuous_labelLength.comp continuous_subtype_val))

theorem sum_templateLabelLength (x : Source G N) : ∑ label, templateLabelLength x label = 3 := by
  simp only [templateLabelLength, ← Finset.mul_sum, sum_labelLength x.property, mul_one]

@[simp] theorem templateCut_zero (x : Source G N) : templateCut x 0 = 0 := by
  simp [templateCut]

theorem templateCut_end (x : Source G N) : templateCut x N = 3 := by
  simp [templateCut, cut_end x.property]

theorem templateCut_mono (x : Source G N) : Monotone (templateCut x) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (cut_mono x.property h) (by norm_num)

theorem templateCut_cover (x : Source G N) :
    Set.Icc (0 : ℝ) 3 ⊆ ⋃ column : Fin N,
      Set.Icc (templateCut x column.val) (templateCut x (column.val + 1)) := by
  classical
  intro point hpoint
  have hN : 0 < N := by
    by_contra h
    have hzero : N = 0 := by omega
    subst N
    exact (by norm_num : (0 : ℝ) ≠ 3) (by simpa only [templateCut_zero] using templateCut_end x)
  have hlast : point ≤ templateCut x (N - 1 + 1) := by
    rw [show N - 1 + 1 = N by omega, templateCut_end]
    exact hpoint.2
  have hex : ∃ column : ℕ, point ≤ templateCut x (column + 1) := ⟨N - 1, hlast⟩
  have hindex : Nat.find hex < N := (Nat.find_min' hex hlast).trans_lt (by omega)
  refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, hindex⟩, ?_⟩
  refine ⟨?_, Nat.find_spec hex⟩
  change templateCut x (Nat.find hex) ≤ point
  cases hfind : Nat.find hex with
  | zero => simpa only [templateCut_zero] using hpoint.1
  | succ previous =>
      have hlt : previous < Nat.find hex := by omega
      exact le_of_lt (lt_of_not_ge (Nat.find_min hex hlt))

def labelRight (x : Source G N) (column : Fin N) (label : G) : ℝ :=
  templateCut x column.val + 3 * x.val column label

theorem labelRight_eq_left (x : Source G N) (column : Fin N) (label : G)
    (hzero : x.val column label = 0) : labelRight x column label = templateCut x column.val := by
  simp [labelRight, hzero]

theorem labelRight_eq_next (x : Source G N) (column : Fin N) (label : G)
    (hnonzero : x.val column label ≠ 0) :
    labelRight x column label = templateCut x (column.val + 1) := by
  simp only [labelRight, templateCut, cut_succ,
    coordinate_eq_columnLength_of_ne_zero x.property hnonzero, mul_add]

theorem templateCut_le_labelRight (x : Source G N) (column : Fin N) (label : G) :
    templateCut x column.val ≤ labelRight x column label :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (x.property.1 column label))

open FairDivision.Cake.IntervalTemplates.Transport (PhysicalEndpoints transportedLabelPiece continuous_transportedLabelPiece)
open FairDivision.Cake.PhysicalPieces (Piece)

def physicalPiece (x : Source G N) (ends : PhysicalEndpoints) (label : G) : Piece :=
  transportedLabelPiece (left := fun column => templateCut x column.val)
    (right := fun column => labelRight x column label)
    (fun _ : Fin N => (0 : Fin 1)) 0 (fun column => templateCut_le_labelRight x column label) ends

theorem continuous_physicalPiece :
    Continuous (fun point : Source G N × PhysicalEndpoints => physicalPiece point.1 point.2) := by
  apply continuous_pi
  intro label
  unfold physicalPiece
  refine continuous_transportedLabelPiece (fun _ : Fin N => (0 : Fin 1)) 0
    (fun column => (continuous_templateCut column.val).comp continuous_fst) ?_ continuous_snd _
  intro column
  exact ((continuous_templateCut column.val).comp continuous_fst).add
    (continuous_const.mul ((continuous_apply label).comp
      ((continuous_apply column).comp (continuous_subtype_val.comp continuous_fst))))

theorem physicalPiece_sourceAct [Group G] (g : G) (x : Source G N) (ends : PhysicalEndpoints)
    (label : G) : physicalPiece (sourceAct g x) ends label = physicalPiece x ends (label * g) := by
  simp only [physicalPiece, labelRight, templateCut, sourceAct, cut_joinAct]
  rfl

abbrev CyclicSource (p : ℕ) [NeZero p] := Source (Multiplicative (ZMod p)) (3 * p - 2)

theorem physicalPiece_cyclic {p : ℕ} [NeZero p] (shift label : ZMod p)
    (x : Source (Multiplicative (ZMod p)) N) (ends : PhysicalEndpoints) :
    physicalPiece (sourceAct (Multiplicative.ofAdd (-shift)) x) ends (Multiplicative.ofAdd label) =
      physicalPiece x ends (Multiplicative.ofAdd (-shift + label)) := by
  rw [physicalPiece_sourceAct]
  exact congrArg (physicalPiece x ends) (congrArg Multiplicative.ofAdd (add_comm label (-shift)))


end

end FairDivision.Cake.IntervalTemplates.JoinMap
