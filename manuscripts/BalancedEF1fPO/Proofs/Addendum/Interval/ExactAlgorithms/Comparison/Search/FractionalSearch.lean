import BalancedEF1fPO.Proofs.Addendum.Interval.Existence
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceRegions
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SampleLPReply

/-! Fractional fixed-agent search by concrete small-LP samples followed by signed-quota allocation LPs. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.FractionalSearch

noncomputable def attempt (I : FractionalInput) (y : Fin ((I.n+I.n)+1) → ℚ) :
    Option (Fin I.n → Fin I.m → ℚ) :=
  let β i := y (FaceRegions.weight I.n i).succ
  let ζ i := y (FaceRegions.potential I.n i).succ
  if ∀ i, 0 < β i then SampleLPReply.reply I.lo I.hi I.values β ζ else none

noncomputable def answer (I : FractionalInput) : Option (Fin I.n → Fin I.m → ℚ) :=
  (FaceRegions.points I.values).findSome? (attempt I)

theorem correct (I : FractionalInput) : ∃ x, answer I = some x ∧
    DivisibleSolution I.lo I.hi (toReal I.values) (toReal x) := by
  obtain ⟨x,hx,he,w,hw⟩ := divisible_real_exists I.positive I.lo I.hi I.admissible (toReal I.values)
  have hle : (I.lo:ℝ) ≤ I.hi := by exact_mod_cast (I.admissible.2.1.trans I.admissible.2.2)
  obtain ⟨ξ,p,hd,eq⟩ := exists_fractional_dual I.lo I.hi hle (toReal I.values) x w hx hw.2
  have hs := fractional_optimal_face I.lo I.hi (toReal I.values) x w ξ p hx hd eq
  obtain ⟨y,hm,hpos,hy⟩ := FaceRegions.covers I.values w ξ hw.1
  let β (i : Fin I.n) := y (FaceRegions.weight I.n i).succ
  let ζ (i : Fin I.n) := y (FaceRegions.potential I.n i).succ
  obtain ⟨u,hu⟩ := (SampleLPReply.correct I.positive I.lo I.hi I.values β ζ hpos).2 ⟨x,hx,hy _ _ _ hs,he⟩
  have htry : attempt I y = some u := by simpa [attempt,hpos,β,ζ] using hu
  have hsuc : (answer I).isSome := List.findSome?_isSome_iff.mpr ⟨y,hm,by simp [htry]⟩
  cases hr : answer I with
  | none => simp [hr] at hsuc
  | some a =>
    obtain ⟨t,_,ht⟩ := List.exists_of_findSome?_eq_some hr
    let β' (i : Fin I.n) := t (FaceRegions.weight I.n i).succ
    let ζ' (i : Fin I.n) := t (FaceRegions.potential I.n i).succ
    by_cases hp' : ∀ i, 0 < β' i
    · have ht' : SampleLPReply.reply I.lo I.hi I.values β' ζ' = some a := by simpa [attempt,β',ζ',hp'] using ht
      exact ⟨a,rfl,(SampleLPReply.correct I.positive I.lo I.hi I.values β' ζ' hp').1 a ht'⟩
    · simp [attempt,β',hp'] at ht

end FairDivision.FE.MixedManna.Interval.FractionalSearch
