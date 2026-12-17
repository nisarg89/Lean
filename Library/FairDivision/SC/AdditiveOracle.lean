import FairDivision.SC.SupportingWeights

/-! The exact submodular oracle induced by the existing explicit additive encoding. -/

namespace SantaClaus

theorem additiveValuation_laws (I : Inst) (i : Fin I.n) :
    IsSMValuation (fun S => ∑ g ∈ S, I.v i g) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro S T hST
    exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun g _ _ => I.nonneg i g)
  · intro S T g hST hg
    have hs : g ∉ S := fun h => hg (hST h)
    dsimp only
    simp [Finset.sum_insert hg, Finset.sum_insert hs]

def additiveValuation (I : Inst) (i : Fin I.n) : SMValuation I.m :=
  SMValuation.ofLaws (fun S => ∑ g ∈ S, I.v i g) (additiveValuation_laws I i)

def additiveReplyBits (I : Inst) : ℕ := 24 * (bits I + 1) ^ 2

private theorem member_length_le_pack (ws : List Word) (w : Word) (hw : w ∈ ws) :
    w.length ≤ (pack ws).length := by
  induction ws with
  | nil => simp at hw
  | cons v ws ih =>
    change w.length ≤ (frame v ++ pack ws).length
    rw [List.length_append]
    rcases List.mem_cons.mp hw with rfl | h
    · simp [frame]
      omega
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem fields_le_packed_length (ws : List Word) : ws.length ≤ (pack ws).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ws.length + 1 ≤ (frame w ++ pack ws).length
    simp [frame]
    omega

-- uses: SMValuation.height_of_ratBits SMValuation.ratBits_le_of_height EF1FPO.V5RamSize.height_sum_nonneg
theorem additiveValuation_bits (I : Inst) (i : Fin I.n) (S : Finset (Fin I.m)) :
    (ratBits (additiveValuation I i S)).length ≤ additiveReplyBits I := by
  let row (j : Fin I.n) := tab fun g : Fin I.m => ratBits (I.v j g)
  have row_le : (row i).length ≤ bits I := by
    refine (member_length_le_pack (List.ofFn row) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans ?_
    exact member_length_le_pack [natBits I.n, natBits I.m, tab row] (tab row) (by simp)
  have goods_le : I.m ≤ bits I := by
    have h := fields_le_packed_length (List.ofFn fun g : Fin I.m => ratBits (I.v i g))
    have hm : I.m ≤ (row i).length := by simpa [row, tab] using h
    exact hm.trans row_le
  have hentry (g : Fin I.m) : (ratBits (I.v i g)).length ≤ bits I :=
    (member_length_le_pack (List.ofFn fun g => ratBits (I.v i g)) _
      (List.mem_ofFn.mpr ⟨g, rfl⟩)).trans row_le
  have hsum := EF1FPO.V5RamSize.height_sum_nonneg S (I.v i)
    (fun g _ => ⟨I.nonneg i g, SMValuation.height_of_ratBits (hentry g)⟩)
  have hcard : S.card ≤ bits I := (by simpa using Finset.card_le_univ S :
    S.card ≤ I.m).trans goods_le
  have he : bits I * (S.card + 1) + S.card ≤ (bits I + 1) ^ 2 := by
    calc
      _ ≤ bits I * (bits I + 1) + bits I :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcard 1)) hcard
      _ ≤ _ := by simp [pow_two, Nat.add_mul]
  have hbound := SMValuation.ratBits_le_of_height (hsum.mono he)
  change (ratBits (∑ g ∈ S, I.v i g)).length ≤ 24 * (bits I + 1) ^ 2
  have hpos : 0 < (bits I + 1) ^ 2 := by positivity
  omega

def ofAdditive (I : Inst) : SMInst where
  n := I.n
  m := I.m
  B := additiveReplyBits I
  hn := I.hn
  valuation := additiveValuation I
  bits_le := additiveValuation_bits I

theorem ofAdditive_value (I : Inst) (i : Fin I.n) (S : Finset (Fin I.m)) :
    (ofAdditive I).v i S = ∑ g ∈ S, I.v i g := by
  rfl

theorem ofAdditive_util (I : Inst) (a : Alloc I) (i : Fin I.n) :
    (ofAdditive I).v i (smBundle (ofAdditive I) a i) = util I a i := by
  change (∑ g ∈ Finset.univ.filter (fun g : Fin I.m => a g = some i), I.v i g) = util I a i
  simp [util, Finset.sum_filter]

-- uses: ofAdditive_util
theorem ofAdditive_score (I : Inst) (a : Alloc I) :
    smScore (ofAdditive I) a = score I a := by
  apply le_antisymm
  · exact (Finset.le_inf'_iff _ _).2 fun i _ =>
      (smScore_le (ofAdditive I) a i).trans_eq (ofAdditive_util I a i)
  · exact (le_smScore_iff _ _ _).2 fun i =>
      (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq (ofAdditive_util I a i).symm

-- uses: ofAdditive_score
theorem ofAdditive_opt (I : Inst) : smOpt (ofAdditive I) = opt I := by
  obtain ⟨a, ha⟩ := smOpt_attained (ofAdditive I)
  apply le_antisymm
  · exact ha.symm.le.trans ((ofAdditive_score I a).le.trans
      (Finset.le_sup' (score I) (Finset.mem_univ _)))
  · exact (Finset.sup'_le_iff _ _).2 fun b _ =>
      (ofAdditive_score I b).symm.le.trans (smScore_le_smOpt _ _)

theorem ofAdditive_out (I : Inst) (a : Alloc I) : smOut (ofAdditive I) a = out I a := by
  rfl

end SantaClaus
