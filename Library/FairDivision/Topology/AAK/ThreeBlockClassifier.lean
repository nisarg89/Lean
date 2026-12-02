import FairDivision.Topology.AAK.BipyramidClassifierEquivariance
import FairDivision.Topology.AAK.CyclicPrismSelection

set_option autoImplicit false

namespace FairDivision.Topology.AAK.ThreeBlockClassifier

open FairDivision.Topology FairDivision.Topology.AAK.ZeroFreeBipyramid
open FairDivision.Topology.AAK.CyclicPrismSelection (Target)
open scoped BigOperators Classical

noncomputable section

private def gap {G : Type*} [Fintype G] (S : Finset G) (x : G → ℝ) : ℝ :=
  ∏ a ∈ S, ∏ b ∈ Finset.univ \ S, max 0 (x a - x b)

private theorem gap_nonneg {G : Type*} [Fintype G] (S : Finset G) (x : G → ℝ) :
    0 ≤ gap S x :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => le_max_left _ _

private theorem gap_pos {G : Type*} [Fintype G] (S : Finset G) (x : G → ℝ) :
    0 < gap S x ↔ ∀ a ∈ S, ∀ b ∉ S, x b < x a := by
  constructor
  · intro hp a ha b hb
    by_contra! hn
    have hz : max 0 (x a - x b) = 0 := max_eq_left (sub_nonpos.mpr hn)
    have hbc : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
    have hz' : ∏ c ∈ Finset.univ \ S, max 0 (x a - x c) = 0 :=
      Finset.prod_eq_zero hbc hz
    exact (ne_of_gt hp) (Finset.prod_eq_zero ha hz')
  · intro h
    exact Finset.prod_pos fun a ha => Finset.prod_pos fun b hb =>
      (sub_pos.mpr (h a ha b (Finset.mem_sdiff.mp hb).2)).trans_le (le_max_right _ _)

private theorem gap_unique {G : Type*} [Fintype G] {S T : Finset G} {x : G → ℝ}
    (hcard : S.card = T.card) (hS : 0 < gap S x) (hT : 0 < gap T x) : S = T := by
  apply Finset.eq_of_subset_of_card_le _ hcard.ge
  intro a ha
  by_contra hat
  have hTS : ¬ T ⊆ S := fun hsub => hat ((Finset.eq_of_subset_of_card_le hsub hcard.le).symm ▸ ha)
  obtain ⟨b, hbt, hbs⟩ : ∃ b ∈ T, b ∉ S := by
    change ¬ (∀ b ∈ T, b ∈ S) at hTS
    push Not at hTS
    exact hTS
  exact (lt_asymm ((gap_pos S x).mp hS a ha b hbs)) ((gap_pos T x).mp hT b hbt a hat)

private theorem continuous_gap {G : Type*} [Fintype G] (S : Finset G) :
    Continuous (gap S) := by
  unfold gap
  exact continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ =>
    continuous_const.max ((continuous_apply a).sub (continuous_apply b))

variable (p : ℕ) [Fact p.Prime]

local instance : Fintype (BaseFace p) := Fintype.ofFinite _

private def shiftFace (a : ZMod p) : Equiv.Perm (BaseFace p) where
  toFun := BaseFace.translate p a
  invFun := BaseFace.translate p (-a)
  left_inv S := Subtype.ext (by
    simp only [BaseFace.translate_val, ← translateFace_add, neg_add_cancel, translateFace_zero])
  right_inv S := Subtype.ext (by
    simp only [BaseFace.translate_val, ← translateFace_add, add_neg_cancel, translateFace_zero])

private theorem labels_shift (a : ZMod p) (S : BaseFace p) (g : ZMod p) :
    cyclicPerm a g ∈ BaseFace.labels p (shiftFace p a S) ↔ g ∈ BaseFace.labels p S := by
  simp only [BaseFace.labels, Finset.mem_filter, Finset.mem_univ, true_and]
  change vertexPerm (cyclicPerm a) (base g) ∈ translateFace a S.1 ↔ base g ∈ S.1
  exact mem_translateFace_iff a S.1 (base g)

private theorem gap_shift (a : ZMod p) (S : BaseFace p) (x : ZMod p → ℝ) :
    gap (BaseFace.labels p S) x =
      gap (BaseFace.labels p (shiftFace p a S)) (permuteVector (cyclicPerm a) x) := by
  unfold gap
  refine Finset.prod_equiv (cyclicPerm a) (fun g => (labels_shift p a S g).symm) ?_
  intro g _
  refine Finset.prod_equiv (cyclicPerm a) (fun h => ?_) (fun h _ => ?_)
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, labels_shift p a S]
  · simp only [permuteVector, Equiv.symm_apply_apply]

private theorem sum_pos_iff {I : Type*} [Fintype I] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  constructor
  · intro h
    by_contra! hn
    have hz : (∑ i, f i) = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hn i) (hf i)
    exact (ne_of_gt h) hz
  · rintro ⟨i, hi⟩
    exact Finset.sum_pos' (fun i _ => hf i) ⟨i, Finset.mem_univ _, hi⟩

private def blockWeight (x : ZMod p → ℝ) (color : Fin (p - 1)) (g : ZMod p) : ℝ :=
  ∑ S : BaseFace p, if BaseFace.color p S = color ∧ BaseFace.phase p S = g
    then gap (BaseFace.labels p S) x else 0

private theorem blockWeight_nonneg (x : ZMod p → ℝ) (color : Fin (p - 1)) (g : ZMod p) :
    0 ≤ blockWeight p x color g :=
  Finset.sum_nonneg fun S _ => by split <;> simp [gap_nonneg]

private theorem blockWeight_pos (x : ZMod p → ℝ) (color : Fin (p - 1)) (g : ZMod p) :
    0 < blockWeight p x color g ↔ ∃ S : BaseFace p,
      BaseFace.color p S = color ∧ BaseFace.phase p S = g ∧ 0 < gap (BaseFace.labels p S) x := by
  unfold blockWeight
  rw [sum_pos_iff _ (fun S => by split <;> simp [gap_nonneg])]
  apply exists_congr
  intro S
  by_cases hc : BaseFace.color p S = color <;> by_cases hg : BaseFace.phase p S = g <;>
    simp [hc, hg]

private theorem blockWeight_unique (x : ZMod p → ℝ) (color : Fin (p - 1))
    {g h : ZMod p} (hg : 0 < blockWeight p x color g) (hh : 0 < blockWeight p x color h) :
    g = h := by
  obtain ⟨S, hSc, hSg, hSp⟩ := (blockWeight_pos p x color g).mp hg
  obtain ⟨T, hTc, hTg, hTp⟩ := (blockWeight_pos p x color h).mp hh
  have hc := congrArg Fin.val (hSc.trans hTc.symm)
  change S.1.card - 1 = T.1.card - 1 at hc
  have hs := Finset.card_pos.mpr S.2.1.1
  have ht := Finset.card_pos.mpr T.2.1.1
  have card_eq (F : BaseFace p) : F.1.card = (BaseFace.labels p F).card := by
    rw [BaseFace.eq_labels_image p F, Finset.card_image_of_injective _ Sum.inr_injective]
  have hl := gap_unique (by rw [← card_eq S, ← card_eq T]; omega) hSp hTp
  have hST : S = T := Subtype.ext (by
    rw [BaseFace.eq_labels_image p S, BaseFace.eq_labels_image p T, hl])
  exact hSg.symm.trans ((congrArg (BaseFace.phase p) hST).trans hTg)

private theorem continuous_blockWeight (color : Fin (p - 1)) (g : ZMod p) :
    Continuous (fun x => blockWeight p x color g) := by
  unfold blockWeight
  apply continuous_finsetSum
  intro S _
  split
  · exact continuous_gap _
  · exact continuous_const

private theorem blockWeight_shift (a : ZMod p) (x : ZMod p → ℝ)
    (color : Fin (p - 1)) (g : ZMod p) :
    blockWeight p (permuteVector (cyclicPerm a) x) color (a + g) = blockWeight p x color g := by
  unfold blockWeight
  symm
  apply Fintype.sum_equiv (shiftFace p a)
  intro S
  rw [gap_shift p a S x]
  change (if _ then _ else _) = (if BaseFace.color p (BaseFace.translate p a S) = color ∧
      BaseFace.phase p (BaseFace.translate p a S) = a + g then _ else _)
  simp only [BaseFace.color_translate, BaseFace.phase_translate, add_left_cancel_iff]

private theorem proper_cut (x : ZMod p → ℝ) (hx : total x = 0) (hn : x ≠ 0) :
    ∃ S : BaseFace p, 0 < gap (BaseFace.labels p S) x := by
  obtain ⟨g, hg⟩ := minimum_attained x
  let L := Finset.univ.filter (fun j => minimum x < x j)
  have hL : L.Nonempty := by
    by_contra he
    have hconst (j : ZMod p) : x j = minimum x := by
      apply le_antisymm _ (minimum_le x j)
      have hnot : j ∉ L := fun h => he ⟨j, h⟩
      simpa [L, not_lt] using hnot
    have hz : (p : ℝ) * minimum x = 0 := by
      simpa [total, hconst, ZMod.card, nsmul_eq_mul] using hx
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact hn (funext fun j => (hconst j).trans ((mul_eq_zero.mp hz).resolve_left hp))
  let S : BaseFace p := ⟨L.image base, ⟨hL.image _, by simp, ⟨g, by simp [L, hg]⟩⟩,
    by simp, by simp⟩
  have hl : BaseFace.labels p S = L := by
    ext j
    simp [BaseFace.labels, S]
  refine ⟨S, (gap_pos _ _).mpr ?_⟩
  rw [hl]
  intro a ha b hb
  have ha' : minimum x < x a := by simpa [L] using ha
  have hb' : x b ≤ minimum x := by simpa [L, not_lt] using hb
  exact hb'.trans_lt ha'

private theorem blockWeight_zero (color : Fin (p - 1)) (g : ZMod p) :
    blockWeight p 0 color g = 0 := by
  apply le_antisymm _ (blockWeight_nonneg p _ _ _)
  apply le_of_not_gt
  intro h
  obtain ⟨S, _, _, hS⟩ := (blockWeight_pos p 0 color g).mp h
  obtain ⟨a, ha⟩ := BaseFace.has_base p S
  obtain ⟨b, hb⟩ := S.2.1.2.2
  exact (lt_irrefl 0) ((gap_pos _ _).mp hS a (by simp [BaseFace.labels, ha])
    b (by simp [BaseFace.labels, hb]))

abbrev Ambient := ℝ × (Fin 3 → ZMod p → ℝ)

def energy (x : Ambient p) : ℝ := x.1 ^ 2 + ∑ i, ∑ g, x.2 i g ^ 2

/-- The Euclidean unit sphere in the trivial line and three reduced regular copies. -/
abbrev Sphere := {x : Ambient p // (∀ i, total (x.2 i) = 0) ∧ energy p x = 1}

def act (a : ZMod p) (x : Sphere p) : Sphere p := by
  refine ⟨(x.1.1, fun i => permuteVector (cyclicPerm a) (x.1.2 i)), ?_, ?_⟩
  · exact fun i => (total_permute _ _).trans (x.2.1 i)
  · calc
      energy p (x.1.1, fun i => permuteVector (cyclicPerm a) (x.1.2 i)) = energy p x.1 := by
        unfold energy
        congr 1
        exact Finset.sum_congr rfl fun i _ =>
          (cyclicPerm a).symm.sum_comp (fun g => x.1.2 i g ^ 2)
      _ = 1 := x.2.2

/-- The two unit vectors on the trivial real summand. -/
def spherePole (b : Bool) : Sphere p :=
  ⟨(if b then 1 else -1, 0), by simp [total], by cases b <;> norm_num [energy]⟩

private abbrev D := 3 * (p - 1)
private abbrev V := SuspensionVertex (D p) (ZMod p)

private def raw (x : Ambient p) : V p → ℝ
  | .inl false => max 0 (-x.1)
  | .inl true => max 0 x.1
  | .inr (color, g) =>
      let pair := finProdFinEquiv.symm color
      blockWeight p (x.2 pair.1) pair.2 g

private theorem raw_nonneg (x : Ambient p) (v : V p) : 0 ≤ raw p x v := by
  cases v with
  | inl b => cases b <;> exact le_max_left _ _
  | inr v => exact blockWeight_nonneg p _ _ _

private theorem continuous_raw (v : V p) : Continuous (fun x => raw p x v) := by
  cases v with
  | inl b =>
    cases b
    · exact continuous_const.max continuous_fst.neg
    · exact continuous_const.max continuous_fst
  | inr v =>
    have hblock : Continuous (fun x : Ambient p => x.2 (finProdFinEquiv.symm v.1).1) :=
      (continuous_apply _).comp continuous_snd
    exact (continuous_blockWeight p (finProdFinEquiv.symm v.1).2 v.2).comp hblock

private def denom (x : Ambient p) : ℝ := ∑ v, raw p x v

private theorem denom_pos (x : Sphere p) : 0 < denom p x.1 := by
  apply (sum_pos_iff _ (raw_nonneg p x.1)).mpr
  rcases lt_trichotomy x.1.1 0 with ht | ht | ht
  · exact ⟨pole false, (neg_pos.mpr ht).trans_le (le_max_right _ _)⟩
  · have hx : ∃ i, x.1.2 i ≠ 0 := by
      by_contra! hz
      simpa [energy, ht, hz] using x.2.2
    obtain ⟨i, hi⟩ := hx
    obtain ⟨S, hS⟩ := proper_cut p (x.1.2 i) (x.2.1 i) hi
    refine ⟨base (finProdFinEquiv (i, BaseFace.color p S), BaseFace.phase p S), ?_⟩
    simpa only [raw, Equiv.symm_apply_apply] using
      (blockWeight_pos p (x.1.2 i) (BaseFace.color p S) (BaseFace.phase p S)).mpr
        ⟨S, rfl, rfl, hS⟩
  · exact ⟨pole true, ht.trans_le (le_max_right _ _)⟩

private def normalized (x : Sphere p) : stdSimplex ℝ (V p) :=
  ⟨fun v => raw p x.1 v / denom p x.1,
    fun v => div_nonneg (raw_nonneg p x.1 v) (denom_pos p x).le,
    by rw [← Finset.sum_div]; exact div_self (ne_of_gt (denom_pos p x))⟩

private theorem support_iff (x : Sphere p) (v : V p) :
    v ∈ finiteSimplexSupport (normalized p x) ↔ 0 < raw p x.1 v := by
  rw [mem_finiteSimplexSupport_iff]
  exact div_pos_iff_of_pos_right (denom_pos p x)

/-- Continuous cyclic classifier with exactly `3 * (p - 1)` free colors. -/
def classifier : C(Sphere p, Target p (3 * (p - 1))) where
  toFun x := ⟨normalized p x, finiteSimplexSupport_nonempty _, by
    rintro ⟨hpos, hneg⟩
    have hp := (support_iff p x (pole true)).mp hpos
    have hn := (support_iff p x (pole false)).mp hneg
    simp only [raw, lt_max_iff, lt_irrefl, false_or, neg_pos] at hp hn
    exact lt_asymm hp hn, by
    intro color g h hg hh
    exact blockWeight_unique p _ _ ((support_iff p x (base (color, g))).mp hg)
      ((support_iff p x (base (color, h))).mp hh)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    apply ((continuous_raw p v).comp continuous_subtype_val).div
    · exact continuous_finsetSum _ (fun w _ => (continuous_raw p w).comp continuous_subtype_val)
    · exact fun x => ne_of_gt (denom_pos p x)

private theorem raw_act (a : ZMod p) (x : Sphere p) (v : V p) :
    raw p (act p a x).1 (FairDivision.Topology.AAK.CyclicPrismSelection.suspensionPermutation p (D p) a v) =
      raw p x.1 v := by
  cases v with
  | inl b => cases b <;> rfl
  | inr v => exact blockWeight_shift p a _ _ _

theorem classifier_equivariant (a : ZMod p) (x : Sphere p) :
    classifier p (act p a x) =
      FairDivision.Topology.AAK.CyclicPrismSelection.suspensionRelabel p (3 * (p - 1)) a (classifier p x) := by
  let perm := FairDivision.Topology.AAK.CyclicPrismSelection.suspensionPermutation p (D p) a
  have hd : denom p (act p a x).1 = denom p x.1 := by
    unfold denom
    symm
    exact Fintype.sum_equiv perm _ _ (fun v => (raw_act p a x v).symm)
  apply Subtype.ext
  apply Subtype.ext
  funext v
  obtain ⟨w, rfl⟩ := perm.surjective v
  change (normalized p (act p a x)).1 (perm w) =
    (stdSimplex.map perm (normalized p x)).1 (perm w)
  rw [simplex_map_equiv_apply]
  change raw p (act p a x).1 (perm w) / denom p (act p a x).1 = raw p x.1 w / denom p x.1
  rw [raw_act, hd]

theorem classifier_pole (b : Bool) :
    classifier p (spherePole p b) = suspensionPole (3 * (p - 1)) (ZMod p) b := by
  have hr (v : V p) : raw p (spherePole p b).1 v =
      (stdSimplex.vertex (pole b) : stdSimplex ℝ (V p)).1 v := by
    cases v with
    | inl c => cases b <;> cases c <;> norm_num [raw, spherePole, stdSimplex.vertex_coe, Pi.single_apply]
    | inr v => simp [raw, spherePole, blockWeight_zero]
  have hd : denom p (spherePole p b).1 = 1 := by
    unfold denom
    simp only [hr]
    exact (stdSimplex.vertex (pole b) : stdSimplex ℝ (V p)).2.2
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change raw p (spherePole p b).1 v / denom p (spherePole p b).1 = _
  rw [hd, div_one, hr, suspensionPole_val]
  by_cases hv : v = (pole b : V p) <;>
    simp [stdSimplex.vertex_coe, Pi.single_apply, hv, eq_comm]


end

end FairDivision.Topology.AAK.ThreeBlockClassifier
