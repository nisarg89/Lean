import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ParetoImprovementProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedNativeInput
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP
import ArithmeticPrograms.LinearProgramming.UniformLaxSolverFP
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoOwnerWords

/-! Polynomial-time Pareto verification from valuation and owner fields by testing for an infeasibility certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FairDivision.FE.MixedManna.Interval.ParetoImprovementWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding ParetoImprovementProgram
abbrev W := List Bool
def source {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :=
  pair (pair (List.replicate n true) (List.replicate m true))
    (pair (pair (rat lo) (rat hi)) (pair (block (encodeRows v)) (block (rationalParetoOwnerWords A))))
def n (z : W) := (pairFst (pairFst z)).length
def m (z : W) := (pairSnd (pairFst z)).length
def lo (z : W) := pairFst (pairFst (pairSnd z))
def hi (z : W) := pairSnd (pairFst (pairSnd z))
def vals (z : W) := pairFst (pairSnd (pairSnd z))
def owners (z : W) := pairSnd (pairSnd (pairSnd z))
def root (z : W) := pairFst (pairFst z)
def index (z : W) := (pairSnd z).length
def col (z : W) := index z
def row (z : W) := index (pairFst z)

def lookupPlan : NaturalWordFrame.Plan := [.emitSlice (.add (.cell 0) (.literal 1)) (.literal 1)]
noncomputable def owner (z : W) (g : ℕ) :=
  get 0 (NaturalWordFrame.source lookupPlan (field g ++ owners z) ++ RationalWordInputsFP.dyadic (n z))
noncomputable def value (u : W) (i g : ℕ) :=
  RationalWordInputsFP.readAt (fun _ => 3*(m u*i+g)) (fun _ => vals u) []

def cell {α : Type*} (n m r c : ℕ) (val : ℕ → ℕ → α) (owner : ℕ → ℕ) (lo hi one zero : α) (neg : α → α) : α :=
  let nm:=n*m
  let s:=nm+m+m+n+n
  let a:=c/m; let g:=c%m; let f:=c-nm
  if r<nm then (if c=r then neg one else zero)
  else if r<nm+m then (if c<nm then (if g=r-nm then one else zero) else if c=nm+m then neg one else zero)
  else if r<nm+m+m then (if c<nm then (if g=r-(nm+m) then neg one else zero) else if c=nm+m then one else zero)
  else if r<nm+m+m+n then (if c<nm then (if a=r-(nm+m+m) then one else zero) else if c=nm+m then neg hi else zero)
  else if r<s then (if c<nm then (if a=r-(nm+m+m+n) then neg one else zero) else if c=nm+m then lo else zero)
  else if r<s+m then (if c=nm+(r-s) then one else if c=nm+m then neg one else zero)
  else if r<s+m+m then (if c=nm+(r-(s+m)) then neg one else if c=nm+m then one else zero)
  else if r<s+m+m+n then (let i:=r-(s+m+m); if c<nm then (if a=i then neg (val i g) else zero)
    else if c<nm+m then (if owner f=i then val i f else zero) else zero)
  else if r=s+m+m+n then (if c=nm+m then neg one else zero)
  else if c<nm then neg (val a g) else if c<nm+m then val (owner f) f else zero

noncomputable def entry (z : W) := let u:=root z; cell (n u) (m u) (row z) (col z)
  (value u) (owner u) (lo u) (hi u) (rat 1) (rat 0) (run .sub (rat 0))
noncomputable def word := UniformLaxProgramFP.table (fun z => nr (n z) (m z)) (fun z => nc (n z) (m z)) entry
  (fun z => if index z+2<nr (n (pairFst z)) (m (pairFst z)) then rat 0 else rat (-1)) (fun _ => rat 0)
noncomputable def accept (z : W) : Prop := readField 0 (UniformLaxSolverFP.run (word z)) = field 1

theorem dims : UnaryFn n ∧ UnaryFn m :=
  ⟨UnaryFn.length (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP),
   UnaryFn.length (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP)⟩

theorem parts : lo∈FP ∧ hi∈FP ∧ vals∈FP ∧ owners∈FP := by
  have a:=mem_FP_comp Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP
  have b:=mem_FP_comp Cobham.sndBlock_mem_FP Cobham.sndBlock_mem_FP
  exact ⟨mem_FP_comp a Cobham.fstBlock_mem_FP,mem_FP_comp a Cobham.sndBlock_mem_FP,
    mem_FP_comp b Cobham.fstBlock_mem_FP,mem_FP_comp b Cobham.sndBlock_mem_FP⟩

theorem value_fp {u : W→W} {a g : W→ℕ} (hu : u∈FP) (ha : UnaryFn a) (hg : UnaryFn g) :
    (fun z => value (u z) (a z) (g z))∈FP :=
  RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul (((dims.2.comp hu).mul ha).add hg)) (mem_FP_comp (g:=vals) hu parts.2.2.1)

theorem owner_fp {u : W→W} {g : W→ℕ} (hu : u∈FP) (hg : UnaryFn g) :
    UnaryFn (fun z => owner (u z) (g z)) := by
  have data := Cobham.appendFn_mem_FP (field_fp hg) (mem_FP_comp hu parts.2.2.2)
  have code:=mem_FP_comp data (NaturalWordFrame.source_mem_FP lookupPlan)
  exact (get_unary 0).comp (Cobham.appendFn_mem_FP code (RationalWordInputsFP.dyadic_fp (dims.1.comp hu)))

private theorem block_append (xs ys : List ℕ) : block (xs++ys)=block xs++block ys := by
  simp [block,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]

theorem value_exact {a b : ℕ} (l h : ℚ) (v : Fin a → Fin b → ℚ) (A : Allocation a b)
    (i : Fin a) (g : Fin b) : value (source l h v A) i.val g.val=rat (v i g) := by
  apply RationalWordInputsFP.readAt_agrees [] (encodeRows v) _ (3*(b*i.val+g.val))
  · simp [vals,source]
  · simp [m,source]
  · have hbound := (finProdFinEquiv (i,g)).isLt
    change g.val+b*i.val<a*b at hbound
    rw [encodeRows_length,Nat.mul_assoc]; omega
  · exact FixedBlockWordSlices.rows_slice v i g

theorem owner_exact {a b : ℕ} (l h : ℚ) (v : Fin a → Fin b → ℚ) (A : Allocation a b)
    (g : Fin b) : owner (source l h v A) g.val=(A g).val := by
  let xs:=rationalParetoOwnerWords A
  let k:=(A g).val
  have hg : g.val<xs.length := by simpa only [xs,rationalParetoOwnerWords_length] using g.isLt
  have initial : field g.val++block xs=block (g.val::xs) := (block_append [g.val] xs).symm
  have hv : NaturalWordFrame.Valid (g.val::xs) lookupPlan := by
    simp [NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,lookupPlan,NaturalWordFrame.Expr.eval]
    omega
  have cut : (xs.drop g.val).take 1=[k] := by
    apply List.ext_getElem (by simp [List.length_take,List.length_drop]; omega)
    intro j h1 h2
    have he : j=0 := by simp only [List.length_cons,List.length_nil] at h2; omega
    subst j
    simp only [List.getElem_take,List.getElem_drop,Nat.add_zero,List.getElem_cons_zero]
    exact rationalParetoOwnerWords_get A g
  have sel : NaturalWordFrame.source lookupPlan (block (g.val::xs))=field k := by
    rw [show block (g.val::xs)=BooleanWordCodecsTM2.encodeSymbols (Lax759944.BinaryWordEncoding.encode (g.val::xs)) from rfl,
      NaturalWordFrame.source_on_words lookupPlan (g.val::xs) hv]
    change block (NaturalWordFrame.output lookupPlan (g.val::xs))=block [k]
    congr 1
    simpa [NaturalWordFrame.output,lookupPlan,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval] using cut
  let q : ℚ := (1/4)^a
  have full : field k++RationalWordInputsFP.dyadic a=block (k::encodeRational q) := by
    rw [RationalWordInputsFP.dyadic_rat]; exact (block_append [k] (encodeRational q)).symm
  have len : a≤(RationalWordInputsFP.dyadic a).length := by
    simp [RationalWordInputsFP.dyadic,List.length_flatten]; omega
  change get 0 (NaturalWordFrame.source lookupPlan (field g.val++ owners (source l h v A)) ++ RationalWordInputsFP.dyadic (n (source l h v A)))=k
  simp only [owners,source,n,pairFst_pair,pairSnd_pair,List.length_replicate]
  rw [initial,sel,full]
  apply get_agrees 0 (k::encodeRational q)
  change k ≤ (block (k::encodeRational q)).length
  rw [←full,List.length_append]
  have hb : k<a := (A g).isLt
  omega

private theorem entry_fp : entry∈FP := by
  have hu : root∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have n := dims.1.comp hu
  have m := dims.2.comp hu
  have r : UnaryFn row := UnaryFn.index.comp Cobham.fstBlock_mem_FP
  have c : UnaryFn col := UnaryFn.index
  have l := mem_FP_comp hu parts.1
  have h := mem_FP_comp hu parts.2.1
  have ow := owner_fp hu (c.sub (n.mul m))
  have nm:=n.mul m
  have x1:=nm.add m
  have x2:=x1.add m
  have x3:=x2.add n
  have q:=x3.add n
  have p:=q.add m
  have pp:=p.add m
  have s:=pp.add n
  have a:=c.div m
  have g:=c.mod m
  have f:=c.sub nm
  have i:=r.sub pp
  have one:=constFn_mem_FP (rat 1)
  have zero:=constFn_mem_FP (rat 0)
  have negOne:=run_mem_FP .sub zero one
  have le1:=(FPPred.eq c x1).ite_mem_FP negOne zero
  have ge1:=(FPPred.eq c x1).ite_mem_FP one zero
  have inside:=FPPred.lt c nm
  have aux:=FPPred.lt c x1
  have r0:=(FPPred.eq c r).ite_mem_FP negOne zero
  have r1:=inside.ite_mem_FP ((FPPred.eq g (r.sub nm)).ite_mem_FP one zero) le1
  have r2:=inside.ite_mem_FP ((FPPred.eq g (r.sub x1)).ite_mem_FP negOne zero) ge1
  have r3:=inside.ite_mem_FP ((FPPred.eq a (r.sub x2)).ite_mem_FP one zero) ((FPPred.eq c x1).ite_mem_FP (run_mem_FP .sub zero h) zero)
  have r4:=inside.ite_mem_FP ((FPPred.eq a (r.sub x3)).ite_mem_FP negOne zero) ((FPPred.eq c x1).ite_mem_FP l zero)
  have r5:=(FPPred.eq c (nm.add (r.sub q))).ite_mem_FP one le1
  have r6:=(FPPred.eq c (nm.add (r.sub p))).ite_mem_FP negOne ge1
  have r7:=inside.ite_mem_FP ((FPPred.eq a i).ite_mem_FP (run_mem_FP .sub zero (value_fp hu i g)) zero)
    (aux.ite_mem_FP ((FPPred.eq ow i).ite_mem_FP (value_fp hu i f) zero) zero)
  have r9:=inside.ite_mem_FP (run_mem_FP .sub zero (value_fp hu a g)) (aux.ite_mem_FP (value_fp hu ow f) zero)
  exact (FPPred.lt r nm).ite_mem_FP r0 ((FPPred.lt r x1).ite_mem_FP r1 ((FPPred.lt r x2).ite_mem_FP r2
    ((FPPred.lt r x3).ite_mem_FP r3 ((FPPred.lt r q).ite_mem_FP r4 ((FPPred.lt r p).ite_mem_FP r5
    ((FPPred.lt r pp).ite_mem_FP r6 ((FPPred.lt r s).ite_mem_FP r7 ((FPPred.eq r s).ite_mem_FP le1 r9))))))))

private def rowNum {a b : ℕ} : Row a b → ℕ
  | .inl (.inl (i,g)) => g.val+b*i.val
  | .inl (.inr (.inl (.inl g))) => a*b+g.val
  | .inl (.inr (.inl (.inr g))) => (a*b+b)+g.val
  | .inl (.inr (.inr (.inl i))) => (a*b+b+b)+i.val
  | .inl (.inr (.inr (.inr i))) => (a*b+b+b+a)+i.val
  | .inr (.inl (.inl g)) => (a*b+b+b+a+a)+g.val
  | .inr (.inl (.inr g)) => (a*b+b+b+a+a+b)+g.val
  | .inr (.inr (.inl i)) => (a*b+b+b+a+a+b+b)+i.val
  | .inr (.inr (.inr k)) => (a*b+b+b+a+a+b+b+a)+k.val

private def colNum {a b : ℕ} : Col a b → ℕ
  | .inl (i,g) => g.val+b*i.val
  | .inr (.inl g) => a*b+g.val
  | .inr (.inr _) => a*b+b

private theorem rowNum_eq {a b : ℕ} (r : Row a b) : (rc a b r).val=rowNum r := by
  rcases r with (⟨i,g⟩|((g|g)|(i|i)))|((g|g)|(i|k))
  · rfl
  · rfl
  · change a*b+(b+g.val)=a*b+b+g.val; omega
  · change a*b+((b+b)+i.val)=a*b+b+b+i.val; omega
  · change a*b+((b+b)+(a+i.val))=a*b+b+b+a+i.val; omega
  · change (a*b+((b+b)+(a+a)))+g.val=a*b+b+b+a+a+g.val; omega
  · change (a*b+((b+b)+(a+a)))+(b+g.val)=a*b+b+b+a+a+b+g.val; omega
  · change (a*b+((b+b)+(a+a)))+((b+b)+i.val)=a*b+b+b+a+a+b+b+i.val; omega
  · change (a*b+((b+b)+(a+a)))+((b+b)+(a+k.val))=a*b+b+b+a+a+b+b+a+k.val; omega
private theorem colNum_eq {a b : ℕ} (c : Col a b) : (cc a b c).val=colNum c := by
  rcases c with ⟨i,g⟩|(g|k)
  · rfl
  · rfl
  · change a*b+(b+k.val)=a*b+b; omega

private theorem entry_exact {a b : ℕ} (l h : ℚ) (v : Fin a → Fin b → ℚ) (A : Allocation a b)
    (r : Row a b) (c : Col a b) :
    entry (UniformLaxProgramFP.child (UniformLaxProgramFP.child (source l h v A) (rc a b r).val) (cc a b c).val)=
      rat (coeff l h v A r c) := by
  let src:=source l h v A
  let val:=value src
  let ow:=owner src
  have vEq (i : Fin a) (g : Fin b) : val i.val g.val=rat (v i g) := value_exact l h v A i g
  have oEq (g : Fin b) : ow g.val=(A g).val := owner_exact l h v A g
  have ideq (i j : Fin a) (g f : Fin b) : g.val+b*i.val=f.val+b*j.val ↔ i=j ∧ g=f := by
    change (finProdFinEquiv (i,g)).val=(finProdFinEquiv (j,f)).val ↔ _
    rw [Fin.val_eq_val,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  have bd (i : Fin a) (g : Fin b) : g.val+b*i.val<a*b := (finProdFinEquiv (i,g)).isLt
  have div (i : Fin a) (g : Fin b) : (g.val+b*i.val)/b=i.val := by
    rw [Nat.add_mul_div_left _ _ (by have := g.isLt; omega),Nat.div_eq_of_lt g.isLt,Nat.zero_add]
  have mod (i : Fin a) (g : Fin b) : (g.val+b*i.val)%b=g.val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]
  change entry _=_
  simp only [entry,row,col,index,root,UniformLaxProgramFP.child,pairFst_pair,pairSnd_pair,List.length_replicate,
    rowNum_eq,colNum_eq]
  rw [show n (source l h v A)=a by simp [n,source],show m (source l h v A)=b by simp [m,source],
    show lo (source l h v A)=rat l by simp [lo,source],show hi (source l h v A)=rat h by simp [hi,source]]
  change cell a b (rowNum r) (colNum c) val ow (rat l) (rat h) (rat 1) (rat 0) (run .sub (rat 0))=_
  rcases r with (⟨i,g⟩|((g|g)|(i|i)))|((g|g)|(i|k)) <;>
    rcases c with ⟨j,f⟩|(f|e) <;>
    (try have h1 := bd i g) <;> (try have h2 := bd j f) <;>
    (try have hk : k=0 ∨ k=1 := by fin_cases k <;> simp) <;>
    (try rcases hk with rfl|rfl) <;>
    simp only [rowNum,colNum,cell,coeff,quotaCoeff,quotaRhs,Fin.val_zero,Fin.val_one,
      Nat.add_sub_cancel_left,div,mod,ideq,oEq,vEq,run_rat,Op.eval,zero_sub,neg_neg,neg_zero]
  all_goals simp (disch := omega) only [ite_eq_left,ite_eq_right]
  all_goals try have stop (u : Fin b) : a*b+u.val≠a*b+b := by omega
  all_goals try have stop' (j : Fin a) (f : Fin b) : f.val+b*j.val≠a*b+b := by have := bd j f; omega
  all_goals simp only [stop,stop',Nat.add_left_cancel_iff,Fin.val_eq_val,ite_true,ite_false,apply_ite rat]
  all_goals (try by_cases ji : j=i) <;> (try by_cases fg : f=g) <;> simp_all only [true_and,false_and,ite_true,ite_false]



theorem word_fp : word∈FP := by
  have n:=dims.1
  have m:=dims.2
  have R : UnaryFn (fun z => nr (ParetoImprovementWords.n z) (ParetoImprovementWords.m z)) :=
    ((n.mul m).add ((m.add m).add (n.add n))).add ((m.add m).add (n.add (UnaryFn.const 2)))
  have C : UnaryFn (fun z => nc (ParetoImprovementWords.n z) (ParetoImprovementWords.m z)) :=
    (n.mul m).add (m.add (UnaryFn.const 1))
  exact UniformLaxProgramFP.table_fp R C entry_fp
    ((FPPred.lt (UnaryFn.index.add (UnaryFn.const 2)) (R.comp Cobham.fstBlock_mem_FP)).ite_mem_FP
      (constFn_mem_FP _) (constFn_mem_FP _)) (constFn_mem_FP _)
theorem word_exact {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
  word (source lo hi v A)=block (encodeProgram (program lo hi v A)) := by
  let z:=source lo hi v A
  apply UniformLaxProgramFP.table_agrees _ _ _ _ _ z (program lo hi v A)
  · simp [z,ParetoImprovementWords.n,ParetoImprovementWords.m,source]
  · simp [z,ParetoImprovementWords.n,ParetoImprovementWords.m,source]
  · intro i j
    obtain ⟨r,rfl⟩ := (rc n m).surjective i
    obtain ⟨c,rfl⟩ := (cc n m).surjective j
    simpa only [program,Equiv.symm_apply_apply,rat,block,UniformLaxProgramFP.chunk] using entry_exact lo hi v A r c
  · intro i
    obtain ⟨r,rfl⟩ := (rc n m).surjective i
    simp only [z,index,UniformLaxProgramFP.child,pairFst_pair,pairSnd_pair,List.length_replicate,
      program,Equiv.symm_apply_apply,ParetoImprovementWords.n,ParetoImprovementWords.m,source,rowNum_eq]
    change (if rowNum r+2 < nr n m then rat 0 else rat (-1))=rat (rhs r)
    rcases r with (⟨i,g⟩|((g|g)|(i|i)))|((g|g)|(i|k)) <;>
      (try have hp : g.val+m*i.val<n*m := (finProdFinEquiv (i,g)).isLt) <;>
      simp only [rowNum,nr,SampleLPReply.qRows,rhs] <;> first | exact ite_eq_left (by omega) | exact ite_eq_right (by omega)
  · intro j; rfl
theorem accept_fp : FPPred accept :=
  FPWordPredicates.wordEq (mem_FP_comp (mem_FP_comp word_fp UniformLaxSolverFP.run_fp)
    (NaturalWordFrame.source_mem_FP [.emitWord (.cell 0)])) (constFn_mem_FP _)
theorem correct {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
  accept (source lo hi v A) ↔ ParetoOptimal lo hi (Interval.toReal v) (integralFractional A) := by
  let P:=program lo hi v A
  have field0 (xs : List ℕ) : readField 0 (block xs)=field (xs.getD 0 0) := by
    simpa [readField,block,field,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval]
      using NaturalWordFrame.source_on_words [.emitWord (.cell 0)] xs (by simp [NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid])
  unfold accept
  rw [word_exact]
  change readField 0 (UniformLaxSolverFP.run (UniformLaxProgramFP.chunk (encodeProgram P)))=field 1 ↔ _
  have replyEq : UniformLaxSolverFP.run (UniformLaxProgramFP.chunk (encodeProgram P)) =
      block (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)) := UniformLaxSolverFP.run_exact _
  rw [replyEq,field0,←ParetoImprovementProgram.tag lo hi v A]
  obtain ⟨cert,reply,_⟩ := Lax109476Proofs.RamUniformSolver.correct _ _ P
  change field ((_ : List ℕ).getD 0 0)=field 1 ↔ (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)).head?=some 1
  rw [reply]
  cases cert with
  | optimal x y => change field 0=field 1 ↔ (some 0:Option ℕ)=some 1; decide
  | infeasible y => change field 1=field 1 ↔ (some 1:Option ℕ)=some 1; decide
  | unbounded x d => change field 2=field 1 ↔ (some 2:Option ℕ)=some 1; decide
end FairDivision.FE.MixedManna.Interval.ParetoImprovementWords
