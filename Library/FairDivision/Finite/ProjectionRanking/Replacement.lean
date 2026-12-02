import FairDivision.Finite.RankCuts
import FairDivision.Finite.ProjectionRanking.TopHalves

/-! Ordered cuts under replacement of one key, or addition of a real key
and a matching dummy. -/

set_option autoImplicit false

namespace FairDivision.Finite.ProjectionRanking.Replacement

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.TopHalves

export FairDivision.Finite.RankCuts (OppositeAtTie rankCut_compl equal_rank_replacement)

theorem projected_rank_replacement {m : ℕ} {C A B : Finset (Keys m)} {f e : Keys m}
    (score : Keys m → ℝ) (hf : f ∉ C) (he : e ∉ C)
    (hA : RankCut (insert f C) score A) (hB : RankCut (insert e C) score B)
    (size : A.card = B.card)
    (stocks : (insert f C).card = (insert e C).card)
    (ties : ∀ t, (C.filter (fun i => score i = t)).card ≤ 2)
    (opposition : OppositeAtTie C score f e) :
    (A.eraseNone \ B.eraseNone).card ≤ 1 ∧ (B.eraseNone \ A.eraseNone).card ≤ 1 ∧
    (((insert f C \ A).eraseNone) \ ((insert e C \ B).eraseNone)).card ≤ 1 ∧
    (((insert e C \ B).eraseNone) \ ((insert f C \ A).eraseNone)).card ≤ 1 := by
  have high := equal_rank_replacement score hf he hA hB size ties opposition
  have sizeA := Finset.card_sdiff_add_card_eq_card hA.1
  have sizeB := Finset.card_sdiff_add_card_eq_card hB.1
  have low := equal_rank_replacement (fun i => -score i) hf he
    (rankCut_compl hA) (rankCut_compl hB) (by omega)
    (fun t => by
      have eq : C.filter (fun i => -score i = t) = C.filter (fun i => score i = -t) := by
        ext i
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨hi,equal⟩ <;> exact ⟨hi, by linarith⟩
      rw [eq]
      exact ties (-t))
    (fun a ha b hb ne eq => (opposition a ha b hb ne (neg_injective eq)).elim
      (fun h => Or.inr ⟨neg_lt_neg h.2, neg_lt_neg h.1⟩)
      (fun h => Or.inl ⟨neg_lt_neg h.2, neg_lt_neg h.1⟩))
  exact ⟨(card_real_sdiff_le _ _).trans high.1, (card_real_sdiff_le _ _).trans high.2,
    (card_real_sdiff_le _ _).trans low.1, (card_real_sdiff_le _ _).trans low.2⟩


end FairDivision.Finite.ProjectionRanking.Replacement
