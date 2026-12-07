import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ParetoImprovementWords
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordLinear

/-! Count each owner's actual items and compare its bundle size to both original signed bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FairDivision.FE.MixedManna.Interval.SignedCapacityTest
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open UniformLaxProgramFP ParetoImprovementWords
abbrev W := List Bool
noncomputable def mark (z : W) : W :=
  if owner (pairFst (pairFst z)) (index z)=index (pairFst z) then [true] else []
noncomputable def count (z : W) : ℕ := (emit (fun x => m (pairFst x)) mark z).length
noncomputable def nonnegative (x : W) : Prop := readField 0 x = field 0
noncomputable def inside (z : W) : Prop :=
  let sz := FoldedWordLinear.natRat (count z)
  nonnegative (run .sub sz (lo (pairFst z))) ∧ nonnegative (run .sub (hi (pairFst z)) sz)
noncomputable def accept (z : W) : Prop := ∀ i < n z, inside (child z i)

theorem count_unary : UnaryFn count := by
  have root : (fun z : W => pairFst (pairFst z)) ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have code : mark ∈ FP := (FPPred.eq (owner_fp root UnaryFn.index) (UnaryFn.index.comp Cobham.fstBlock_mem_FP)).ite_mem_FP
    (constFn_mem_FP _) (constFn_mem_FP _)
  exact UnaryFn.length (emit_fp (dims.2.comp Cobham.fstBlock_mem_FP) code)
theorem count_correct {a b : ℕ} (l h : ℚ) (v : Fin a → Fin b → ℚ) (A : Allocation a b) (i : Fin a) :
    count (child (source l h v A) i) = (bundle A i).card := by
  let z := source l h v A
  have step (g : Fin b) : mark (child (child z i) g) = if A g = i then [true] else [] := by
    simp only [z,mark,child,index,pairFst_pair,pairSnd_pair,List.length_replicate,owner_exact,Fin.val_eq_val]
  have rng : (List.finRange b).map Fin.val=List.range b := by
    apply List.ext_getElem (by simp)
    intro k hk hk'
    simp
  have cnt (xs : List (Fin b)) : (xs.flatMap (fun g => if A g=i then [true] else [])).length =
      xs.countP (fun g => decide (A g=i)) := by
    induction xs with
    | nil => rfl
    | cons g xs ih => by_cases h : A g=i <;> simp [h,ih]
  have co := (List.nodup_finRange b).card_eq_countP (P:=fun g => A g=i)
  change (emit _ mark (child z i)).length=_
  unfold emit
  dsimp only []
  rw [show m (pairFst (child z i))=b by simp [z,child,m,ParetoImprovementWords.source],←rng,List.flatMap_map]
  change ((List.finRange b).flatMap (fun g : Fin b => mark (child (child z i) g))).length=_
  simp only [step,cnt]
  simpa only [List.toFinset_finRange,bundle] using co.symm
theorem nonnegative_rat (q : ℚ) : nonnegative (rat q) ↔ 0 ≤ q := by
  let xs:=Lax109476.RationalEncoding.encodeRational q
  have e := NaturalWordFrame.source_on_words [.emitWord (.cell 0)] xs (by simp [NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid])
  have read : readField 0 (rat q)=field (if q.num<0 then 1 else 0) := by
    simpa [xs,rat,block,field,readField,NaturalWordFrame.output,NaturalWordFrame.Piece.output,
      NaturalWordFrame.Expr.eval,Lax109476.RationalEncoding.encodeRational] using e
  unfold nonnegative; rw [read]
  by_cases h : 0≤q
  · rw [ite_eq_right (Int.not_lt.mpr (Rat.num_nonneg.mpr h))]; simp [h]
  · have hn : q.num<0 := lt_of_not_ge (fun e => h (Rat.num_nonneg.mp e))
    rw [ite_eq_left hn]; simp only [h,iff_false]; decide
theorem accept_pred : FPPred accept := by
  have pos {f : W → W} (hf : f∈FP) : FPPred (fun z => nonnegative (f z)) :=
    FPWordPredicates.wordEq (mem_FP_comp hf (NaturalWordFrame.source_mem_FP [.emitWord (.cell 0)])) (constFn_mem_FP _)
  have sz:=FoldedWordLinear.nat_fp count_unary
  have leaf : FPPred inside := (pos (run_mem_FP .sub sz (mem_FP_comp (g:=lo) Cobham.fstBlock_mem_FP parts.1))).and
    (pos (run_mem_FP .sub (mem_FP_comp (g:=hi) Cobham.fstBlock_mem_FP parts.2.1) sz))
  exact FPPred.forall_lt dims.1 leaf
theorem correct {a b : ℕ} (l h : ℤ) (v : Fin a → Fin b → ℚ) (A : Allocation a b) :
    accept (source l h v A) ↔ IntegralFeasible l h A := by
  let z:=source (l:ℚ) (h:ℚ) v A
  have dim : n z=a := by simp [z,n,ParetoImprovementWords.source]
  have row (i : Fin a) : inside (child z i) ↔ l ≤ ((bundle A i).card:ℤ) ∧ ((bundle A i).card:ℤ) ≤ h := by
    have hlow : lo (pairFst (child z i)) = rat (l:ℚ) := by simp [z,child,lo,ParetoImprovementWords.source]
    have hhigh : hi (pairFst (child z i)) = rat (h:ℚ) := by simp [z,child,hi,ParetoImprovementWords.source]
    have c : count (child z i)=(bundle A i).card := count_correct _ _ v A i
    simp only [inside,c,FoldedWordLinear.nat_word,hlow,hhigh]
    simp only [run_rat,Op.eval,nonnegative_rat,sub_nonneg]
    exact_mod_cast Iff.rfl
  change (∀ i < n z, inside (child z i)) ↔ _
  rw [dim]
  exact ⟨fun hh i => (row i).mp (hh i i.isLt),fun hh i hi => (row ⟨i,hi⟩).mpr (hh ⟨i,hi⟩)⟩
end FairDivision.FE.MixedManna.Interval.SignedCapacityTest
