import FairDivision.SC.Model
import SantaClaus.Gap.Projection

/-! Equality and XOR lists, first-error charging in a rooted tree, and the uniform gap reduction. -/
noncomputable section
namespace SantaClaus

structure GapSource where
  K : ℕ
  H : ℕ
  d : ℕ
  width : Fin K → ℕ
  count : Fin K → ℕ
  entry : ∀ i, Fin (count i) → Fin (width i) → Bool
  mate : (Σ i, Fin (width i)) → (Σ i, Fin (width i))

def GapValid (x : GapSource) : Prop :=
  1 ≤ x.K ∧ 1 ≤ x.H ∧ (∀ i, 1 ≤ x.count i ∧ x.count i ≤ 2 ^ x.H) ∧
  ((x.d = 3 ∧ (∀ i, x.width i ≤ x.H) ∧ Function.Involutive x.mate ∧
    ∀ a, (x.mate a).1 ≠ a.1) ∨
   (x.d = 4 ∧ ∃ p ≤ x.K * x.H, ∀ i, x.width i = p))

def gapBits (x : GapSource) : Word :=
  pack [natBits x.K, natBits x.H, natBits x.d, tab fun i : Fin x.K =>
    pack [natBits (x.width i), natBits (x.count i),
      tab (fun j : Fin (x.count i) => List.ofFn (x.entry i j)),
      tab fun a : Fin (x.width i) =>
        let z := x.mate ⟨i,a⟩
        pack [natBits z.1.val, natBits z.2.val]]]

def gapYes (x : GapSource) : Prop :=
  ∃ a : ∀ i, Fin (x.count i),
    if x.d = 3 then
      ∀ z : (Σ i, Fin (x.width i)), x.entry z.1 (a z.1) z.2 = x.entry (x.mate z).1 (a (x.mate z).1) (x.mate z).2
    else
      ∀ j : ℕ, Even (∑ i, if h : j < x.width i then
        (x.entry i (a i) ⟨j,h⟩).toNat else 0)

abbrev Tag (J D : ℕ) := Fin J → Fin D
abbrev Terminal (J D : ℕ) := Tag J D × Tag J D × Tag J D

/-- Sufficient data retained from each rooted out-tree. A final state fixes its
history. A stage-i choice vertex fixes the preceding outputs given the tag.
The local range is indexed by every candidate claim word, including invalid ones. -/
structure TreeCharges (J D r : ℕ) where
  u : Fin J → ℕ
  finCount : ℕ
  reached : Finset (Terminal J D)
  truthful : Fin finCount → Tag J D → Option (Terminal J D)
  earlier : ∀ i, Fin (u i) → Tag J D → Tag J D × Tag J D
  possible : ∀ i, Fin (u i) → Tag J D → Symbols r → Finset (Fin D)
  rare : ∀ a, (({t | truthful a t ≠ none} : Set (Tag J D)).ncard : ℝ) ≤
    (16384 : ℝ) ^ (-(r : ℝ) / 32) * (D : ℝ) ^ J
  small : ∀ i a t c, (possible i a t c).card * 16384 ^ (3*r) ≤ D
  cover : ∀ z ∈ reached, (∃ a, truthful a z.1 = some z) ∨
    ∃ (i : Fin J) (a : Fin (u i)) (c : Symbols r), z.2.2 i ∈ possible i a z.1 c ∧
      (∀ j ≤ i, z.2.1 j = (earlier i a z.1).1 j) ∧
      (∀ j < i, z.2.2 j = (earlier i a z.1).2 j)

private theorem countUnion {ι α : Type} [Finite ι] (B : ι → Set α) (b : ℝ)
    (h : ∀ i, ((B i).ncard : ℝ) ≤ b) :
    ((⋃ i, B i).ncard : ℝ) ≤ (Nat.card ι : ℝ) * b := by
  let := Fintype.ofFinite ι
  have e : ((⋃ i, B i).ncard : ℝ) ≤ ↑(∑ i, (B i).ncard) :=
    Nat.cast_le.mpr (Set.ncard_iUnion_le_of_fintype B)
  rw [Nat.cast_sum] at e
  exact e.trans ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq
    (by simp [Nat.card_eq_fintype_card]))

/-- Fix the first false stage, charged vertex, tag and proposed word. -/
private def badTerminals {J D r : ℕ} (T : TreeCharges J D r) (i : Fin J)
    (w : Fin (T.u i) × Tag J D × Symbols r) : Set (Terminal J D) :=
  {z | z.1 = w.2.1 ∧ z.2.2 i ∈ T.possible i w.1 w.2.1 w.2.2 ∧
    (∀ j ≤ i, z.2.1 j = (T.earlier i w.1 w.2.1).1 j) ∧
    (∀ j < i, z.2.2 j = (T.earlier i w.1 w.2.1).2 j)}

private theorem countBad {J D r : ℕ} (T : TreeCharges J D r) (i : Fin J)
    (w : Fin (T.u i) × Tag J D × Symbols r) :
    ((badTerminals T i w).ncard : ℝ) ≤
      (D : ℝ) / 16384 ^ (3*r) * (D : ℝ) ^ (2*(J-1-i.val)) := by
  let A := T.possible i w.1 w.2.1 w.2.2
  -- Only the current output and the pairs of digits strictly after i remain free.
  have e : (badTerminals T i w).ncard ≤
      ((A : Set (Fin D)) ×ˢ (Set.univ : Set (↥(Finset.Ioi i) → Fin D × Fin D))).ncard := by
    refine Set.ncard_le_ncard_of_injOn
      (fun z => (z.2.2 i, fun j => (z.2.1 j.val, z.2.2 j.val)))
      (fun z hz => ⟨hz.2.1, Set.mem_univ _⟩) ?_
    intro x hx y hy hxy
    refine Prod.ext (hx.1.trans hy.1.symm) (Prod.ext ?_ ?_)
    · funext j
      rcases le_or_gt j i with hj | hj
      · exact (hx.2.2.1 j hj).trans (hy.2.2.1 j hj).symm
      · exact congrArg Prod.fst (congrFun (congrArg Prod.snd hxy) ⟨j, Finset.mem_Ioi.mpr hj⟩)
    · funext j
      rcases lt_trichotomy j i with hj | rfl | hj
      · exact (hx.2.2.2 j hj).trans (hy.2.2.2 j hj).symm
      · exact congrArg Prod.fst hxy
      · exact congrArg Prod.snd (congrFun (congrArg Prod.snd hxy) ⟨j, Finset.mem_Ioi.mpr hj⟩)
  have hs : Nat.card (↥(Finset.Ioi i)) = J - 1 - i.val := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fin.card_Ioi]
  rw [Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_univ, Nat.card_fun,
    Nat.card_prod, Nat.card_fin, hs, ← pow_two, ← pow_mul] at e
  apply (Nat.cast_le.mpr e).trans
  rw [Nat.cast_mul, Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast T.small i w.1 w.2.1 w.2.2

private theorem countStage {J D r : ℕ} (T : TreeCharges J D r) (hd : 0 < D) (i : Fin J) :
    ((⋃ w, badTerminals T i w).ncard : ℝ) ≤
      (16384 : ℝ) ^ (-(2 : ℝ) * r) * ((T.u i : ℝ) / (D : ℝ) ^ (2*i.val+1)) *
        (D : ℝ) ^ (3*J) := by
  apply (countUnion (badTerminals T i) _ (countBad T i)).trans
  have hq : Nat.card CodeField = 16384 := GaloisField.card 2 14 (by decide)
  unfold Tag Symbols
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Nat.card_fin, Nat.card_fin, hq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    neg_mul, Real.rpow_neg (by norm_num), show (2:ℝ)*r = ((2*r:ℕ):ℝ) by push_cast; rfl,
    Real.rpow_natCast]
  norm_num only [Nat.cast_ofNat]
  rw [show 3*r=2*r+r by omega, pow_add,
    show 3*J=2*i.val+1+(J+1+2*(J-1-i.val)) by omega,
    pow_add (D : ℝ) (2*i.val+1), pow_add (D : ℝ) (J+1), pow_succ (D : ℝ) J]
  apply le_of_eq
  field_simp

-- uses: queryTest projection
theorem terminalCount {J D r : ℕ} (T : TreeCharges J D r) (hd : 0 < D) :
    (T.reached.card : ℝ) / (D : ℝ) ^ (3*J) ≤
      (16384 : ℝ) ^ (-(r : ℝ) / 32) * T.finCount / (D : ℝ) ^ (2*J) +
      (16384 : ℝ) ^ (-(2 : ℝ) * r) *
        ∑ i : Fin J, (T.u i : ℝ) / (D : ℝ) ^ (2*i.val+1) := by
  let good (a : Fin T.finCount) : Set (Terminal J D) := {z | T.truthful a z.1 = some z}
  have hg : ∀ a, ((good a).ncard : ℝ) ≤ (16384 : ℝ) ^ (-(r : ℝ) / 32) * (D : ℝ) ^ J := by
    intro a
    apply le_trans _ (T.rare a)
    apply Nat.cast_le.mpr
    refine Set.ncard_le_ncard_of_injOn Prod.fst ?_ ?_
    · intro z hz
      change T.truthful a z.1 ≠ none
      change T.truthful a z.1 = some z at hz
      simp [hz]
    · intro x hx y hy hxy
      exact Option.some.inj (hx.symm.trans ((congrArg (T.truthful a) hxy).trans hy))
  have cover : (T.reached : Set _) ⊆ (⋃ a, good a) ∪ (⋃ i, ⋃ w, badTerminals T i w) := by
    intro z hz
    rcases T.cover z hz with ⟨a,h⟩ | ⟨i,a,c,h⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨a,h⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨(a,z.1,c), rfl, h⟩⟩)
  have e := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at e
  apply (div_le_iff₀ (by positivity : 0 < (D : ℝ) ^ (3*J))).mpr
  apply (Nat.cast_le.mpr e).trans
  rw [Nat.cast_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  apply add_le_add
  · apply (countUnion good _ hg).trans
    rw [Nat.card_fin, show 3*J=2*J+J by omega, pow_add]
    apply le_of_eq
    field_simp
  · apply (Nat.cast_le.mpr (Set.ncard_iUnion_le_of_fintype _)).trans
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => countStage T hd i

end SantaClaus
