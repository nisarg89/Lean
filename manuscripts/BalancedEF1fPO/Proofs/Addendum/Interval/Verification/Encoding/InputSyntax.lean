import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.InputReader

/-! Exact validation of the valuation table and both canonical rational fields on arbitrary input words. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.InputSyntax
open Complexity Complexity.Tactic.PolyTime Optimization
open SpernerPublicAllocationRelation InputReader
abbrev W := List Bool
def syntaxOK (z : W) : Prop :=
  (decode (initial z)).isSome ∧ (decode (twoHeader ++ SpernerPublicInputValidation.finalSuffix z)).isSome ∧
  z=initial z ++ SpernerPublicInputValidation.finalSuffix z

theorem syntax_pred (h : FPPred (fun z => (decode z).isSome)) : FPPred syntaxOK := by
  have endFP := SpernerPublicInputValidation.finalSuffix_mem_FP
  have beginFP : initial∈FP := take_mem_FP id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.length endFP))
  have tailFP := Cobham.appendFn_mem_FP (constFn_mem_FP twoHeader) endFP
  exact (h.comp beginFP).and ((h.comp tailFP).and (FPWordPredicates.wordEq id_mem_FP
    (Cobham.appendFn_mem_FP beginFP endFP)))

theorem normalized {n m : ℕ} (hn : 0<n) (v : Fin n → Fin m → ℚ) (lo hi : ℚ) :
    initial (inputBits v lo hi)=rationalInstanceBits v ∧
      SpernerPublicInputValidation.finalSuffix (inputBits v lo hi)=rationalEntryBits lo++rationalEntryBits hi := by
  have eq : inputBits v lo hi=rationalInstanceBits v ++ (rationalEntryBits lo ++ rationalEntryBits hi) := by
    simp [inputBits,List.append_assoc]
  have tail := InputReader.suffix hn v (rationalEntryBits lo ++ rationalEntryBits hi)
  rw [eq]
  exact ⟨by rw [initial,tail,List.length_append,Nat.add_sub_cancel,List.take_left],tail⟩

private theorem prefix_eq (a b : ℕ) (s t : W) (h : lengthPrefixedNatBits a++s=lengthPrefixedNatBits b++t) :
    a=b ∧ s=t := by
  have eq:=congrArg decodeLengthPrefixedNatPrefix h
  simpa only [decodeLengthPrefixedNatPrefix_append,Option.some.injEq,Prod.mk.injEq] using eq

private theorem table_two (v : Fin 1 → Fin 2 → ℚ) :
    rationalTableBits v = rationalEntryBits (v 0 0) ++ rationalEntryBits (v 0 1) := by
  have r1 : List.finRange 1=[0] := rfl
  have r2 : List.finRange 2=[0,1] := rfl
  simp only [rationalTableBits,r1,r2,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem two_fields (z : W) : (decode (twoHeader++z)).isSome ↔ ∃ lo hi : ℚ, z=rationalEntryBits lo++rationalEntryBits hi := by
  constructor
  · intro ok
    obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨n,m,hn,v⟩ := a
    have e := (decode_some_source h).symm
    change twoHeader++z = rationalInstanceBits v at e
    simp only [twoHeader,rationalInstanceBits,List.append_assoc] at e
    obtain ⟨hn',et⟩ := prefix_eq _ _ _ _ e
    obtain ⟨hm',et'⟩ := prefix_eq _ _ _ _ et
    subst n; subst m
    exact ⟨v 0 0,v 0 1,et'.trans (table_two v)⟩
  · rintro ⟨lo,hi,rfl⟩
    let v : Fin 1 → Fin 2 → ℚ := fun _ => Fin.cons lo (Fin.cons hi Fin.elim0)
    let a : Instance:=⟨1,2,by decide,v⟩
    have e : twoHeader ++ (rationalEntryBits lo++rationalEntryBits hi)=source a := by
      change twoHeader++_=twoHeader++rationalTableBits v
      rw [table_two]; rfl
    simp [e]

theorem syntax_iff (z : W) :
    syntaxOK z ↔ ∃ (a : Instance) (lo hi : ℚ), z = inputBits a.values lo hi := by
  constructor
  · rintro ⟨first,second,eq⟩
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨lo,hi,qs⟩ := (two_fields _).mp second
    refine ⟨a,lo,hi,?_⟩
    rw [eq,←decode_some_source ha,qs]
    simp [inputBits,source,List.append_assoc]
  · rintro ⟨a,lo,hi,rfl⟩
    obtain ⟨first,last⟩ := normalized a.positive a.values lo hi
    unfold syntaxOK
    rw [first,last]
    have exactSource : (decode (rationalInstanceBits a.values)).isSome := by
      change (decode (source a)).isSome; simp
    exact ⟨exactSource,(two_fields _).mpr ⟨lo,hi,rfl⟩,by simp [inputBits,List.append_assoc]⟩
end FairDivision.FE.MixedManna.Interval.InputSyntax
