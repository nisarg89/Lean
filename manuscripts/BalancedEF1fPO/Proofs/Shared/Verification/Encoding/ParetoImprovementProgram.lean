import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ParetoImprovement

/-! Homogeneous real Pareto feasibility encoded as a zero-objective Lax program. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ParetoImprovementProgram
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open FairDivision.Optimization.LaxCertificateDecoder
abbrev Row (n m : ℕ) := QuotaRow n m ⊕ ((Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin 2))
abbrev Col (n m : ℕ) := (Fin n × Fin m) ⊕ (Fin m ⊕ Fin 1)
def nr (n m : ℕ) := SampleLPReply.qRows n m + ((m+m)+(n+2))
def nc (n m : ℕ) := n*m+(m+1)
def join {α β : Type} {a b : ℕ} (e : α≃Fin a) (f : β≃Fin b) : (α⊕β)≃Fin (a+b) :=
  (Equiv.sumCongr e f).trans finSumFinEquiv
def rc (n m : ℕ) : Row n m ≃ Fin (nr n m) :=
  join (SampleLPReply.qCode n m) (join (join (Equiv.refl _) (Equiv.refl _)) (join (Equiv.refl _) (Equiv.refl _)))
def cc (n m : ℕ) : Col n m ≃ Fin (nc n m) := join finProdFinEquiv (join (Equiv.refl _) (Equiv.refl _))

def coeff {K : Type*} [Field K] {n m : ℕ} (lo hi : K) (v : Fin n → Fin m → K) (A : Allocation n m) :
    Row n m → Col n m → K
  | .inl r, .inl j => quotaCoeff r j
  | .inl _, .inr (.inl _) => 0
  | .inl r, .inr (.inr _) => -quotaRhs lo hi r
  | .inr (.inl (.inl _)), .inl _ | .inr (.inl (.inr _)), .inl _ => 0
  | .inr (.inl (.inl g)), .inr (.inl f) => if f=g then 1 else 0
  | .inr (.inl (.inl _)), .inr (.inr _) => -1
  | .inr (.inl (.inr g)), .inr (.inl f) => if f=g then -1 else 0
  | .inr (.inl (.inr _)), .inr (.inr _) => 1
  | .inr (.inr (.inl i)), .inl (a,g) => if a=i then -v i g else 0
  | .inr (.inr (.inl i)), .inr (.inl g) => if A g=i then v i g else 0
  | .inr (.inr (.inl _)), .inr (.inr _) => 0
  | .inr (.inr (.inr u)), .inl (i,g) => if u=0 then 0 else -v i g
  | .inr (.inr (.inr u)), .inr (.inl g) => if u=0 then 0 else v (A g) g
  | .inr (.inr (.inr u)), .inr (.inr _) => if u=0 then -1 else 0

def rhs {K : Type*} [Field K] {n m : ℕ} : Row n m → K
  | .inr (.inr (.inr _)) => -1
  | _ => 0

def program {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) : Program ℚ (nr n m) (nc n m) where
  A i j := coeff lo hi v A ((rc n m).symm i) ((cc n m).symm j)
  b i := rhs ((rc n m).symm i)
  c _ := 0

private def vec {n m : ℕ} (Y : ParetoImprovement.Table n m) (q : Fin m → ℝ) (t : ℝ) : Col n m → ℝ
  | .inl (i,g) => Y i g
  | .inr (.inl g) => q g
  | .inr (.inr _) => t

private noncomputable def atRow {n m : ℕ} (l h : ℝ) (v : ParetoImprovement.Table n m) (A : Allocation n m)
    (d : Col n m → ℝ) (r : Row n m) := ∑ j, coeff l h v A r j * d j

private theorem row_eval {n m : ℕ} (l h : ℝ) (v Y : ParetoImprovement.Table n m) (A : Allocation n m) (t : ℝ)
    (r : Row n m) : atRow l h v A (vec Y (fun _ => t) t) r =
    match r with
    | .inl a => quotaRow a Y-t*quotaRhs l h a
    | .inr (.inl _) => 0
    | .inr (.inr (.inl i)) => -ParetoImprovement.gain v (integralFractional A) Y t i
    | .inr (.inr (.inr b)) => if b=0 then -t else -∑ i,ParetoImprovement.gain v (integralFractional A) Y t i := by
  classical
  have own (i : Fin n) : ∑ g,(if A g=i then v i g else 0)*t=t*fractionalValue v (integralFractional A) i := by
    rw [fractionalValue,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _
    unfold integralFractional; split_ifs <;> ring
  have total : ∑ g, v (A g) g * t = ∑ i,t*fractionalValue v (integralFractional A) i := by
    simp_rw [←own]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro g _
    simp [ite_mul]
  have negU (i : Fin n) : (∑ g,(-v i g)*Y i g) = -fractionalValue v Y i := by
    unfold fractionalValue
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro g _; ring
  have diag (i a : Fin n) : (∑ g,(if a=i then -v i g else 0)*Y a g) =
      if a=i then -fractionalValue v Y i else 0 := by
    by_cases e : a=i
    · subst a; simpa only [ite_true] using negU i
    · simp [e]
  rcases r with r | ((g|g)|(i|b))
  · simp only [atRow,Fintype.sum_sum_type,coeff,vec,Finset.sum_const_zero,zero_mul,Fin.sum_univ_one,add_zero,quotaCoeff_eval]
    ring
  · simp [atRow,Fintype.sum_sum_type,coeff,vec,ite_mul]
  · simp [atRow,Fintype.sum_sum_type,coeff,vec,ite_mul]
  · simp only [atRow,Fintype.sum_sum_type,Fintype.sum_prod_type,coeff,vec,Fin.sum_univ_one,zero_mul,add_zero,own]
    simp only [diag,Finset.sum_ite_eq',Finset.mem_univ,ite_true,ParetoImprovement.gain]
    ring
  · by_cases b0 : b=0
    · simp [atRow,Fintype.sum_sum_type,coeff,vec,b0]
    · simp only [atRow,Fintype.sum_sum_type,Fintype.sum_prod_type,coeff,vec,b0,ite_false,Fin.sum_univ_one,
        zero_mul,add_zero,total,ParetoImprovement.gain,Finset.sum_sub_distrib]
      simp only [negU,Finset.sum_neg_distrib]
      ring

private theorem two_copies {n m : ℕ} (l h : ℝ) (v Y : ParetoImprovement.Table n m) (A : Allocation n m)
    (q : Fin m → ℝ) (t : ℝ) (g : Fin m) :
    atRow l h v A (vec Y q t) (.inr (.inl (.inl g))) = q g-t ∧
    atRow l h v A (vec Y q t) (.inr (.inl (.inr g))) = t-q g := by
  simp [atRow,Fintype.sum_sum_type,coeff,vec,ite_mul]; constructor <;> ring

private theorem cast_coeff {n m : ℕ} (l h : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (r : Row n m) (j : Col n m) :
    ((coeff l h v A r j : ℚ):ℝ)=coeff (l:ℝ) (h:ℝ) (Interval.toReal v) A r j := by
  have qc (a : QuotaRow n m) (e : Fin n × Fin m) : ((quotaCoeff a e : ℚ):ℝ)=quotaCoeff a e := by
    rcases a with ⟨i,g⟩ | ((g|g)|(i|i)) <;> simp only [quotaCoeff] <;> try split_ifs <;> norm_num
  have qb (a : QuotaRow n m) : ((quotaRhs l h a:ℚ):ℝ)=quotaRhs (l:ℝ) (h:ℝ) a := by
    rcases a with ⟨i,g⟩ | ((g|g)|(i|i)) <;> simp [quotaRhs]
  rcases j with ⟨i,g⟩ | (g | c) <;> rcases r with r | ((f|f)|(k|u)) <;>
    simp only [coeff,qc,qb,Interval.toReal,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] <;> try split_ifs <;> norm_num

private theorem cast_rhs {n m : ℕ} (r : Row n m) : ((rhs r:ℚ):ℝ)=rhs r := by
  rcases r with r | ((g|g)|(i|u)) <;> simp [rhs]

private theorem decoded {n m : ℕ} (l h : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (x : Fin (nc n m) → ℝ) :
    PrimalFeasible (Lax109476.RationalCertificates.toReal (program l h v A)) x ↔
    (∀ j : Col n m, 0≤x (cc n m j)) ∧
    ∀ r : Row n m, atRow l h (Interval.toReal v) A (fun j => x (cc n m j)) r≤rhs r := by
  let P:=Lax109476.RationalCertificates.toReal (program l h v A)
  have row (r : Row n m) : rowValue P x (rc n m r)=atRow l h (Interval.toReal v) A (fun j => x (cc n m j)) r := by
    unfold rowValue
    rw [←(cc n m).sum_comp (fun j => P.A (rc n m r) j*x j)]
    simp only [P,program,Lax109476.RationalCertificates.toReal,Equiv.symm_apply_apply,cast_coeff,atRow]
  have right (r) : P.b (rc n m r)=rhs r := by simp [P,program,Lax109476.RationalCertificates.toReal,cast_rhs]
  constructor
  · rintro ⟨h,rowH⟩
    refine ⟨fun j => h _,fun r => ?_⟩
    simpa only [←row,←right] using rowH (rc n m r)
  · rintro ⟨h,rowH⟩
    constructor
    · intro j; obtain ⟨a,rfl⟩ := (cc n m).surjective j; exact h a
    · intro i; obtain ⟨r,rfl⟩ := (rc n m).surjective i
      change rowValue P x (rc n m r)≤P.b (rc n m r)
      rw [row,right]; exact rowH r

theorem feasible_iff {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    (∃ x, PrimalFeasible (Lax109476.RationalCertificates.toReal (program lo hi v A)) x) ↔
      ¬ ParetoOptimal lo hi (Interval.toReal v) (integralFractional A) := by
  classical
  let V := Interval.toReal v
  rw [←ParetoImprovement.exists_iff]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨_,rows⟩ := (decoded lo hi v A x).1 hx
    let d (j : Col n m) := x (cc n m j)
    let Y (i : Fin n) (g : Fin m) := d (.inl (i,g))
    let q (g : Fin m) := d (.inr (.inl g))
    let t := d (.inr (.inr 0))
    have eq : d=vec Y q t := by
      funext j; rcases j with ⟨i,g⟩|(g|s) <;> first | rfl | rw [Subsingleton.elim s 0]; rfl
    change ∀ r, atRow lo hi V A d r≤rhs r at rows
    rw [eq] at rows
    have qc : q=fun _ => t := by
      funext g
      obtain ⟨a,b⟩ := two_copies (lo:ℝ) (hi:ℝ) V Y A q t g
      have l := rows (.inr (.inl (.inl g)))
      have h := rows (.inr (.inl (.inr g)))
      rw [a] at l; rw [b] at h
      change q g-t ≤ 0 at l; change t-q g ≤ 0 at h
      linarith
    rw [qc] at rows
    have use (r) := (row_eval (lo:ℝ) (hi:ℝ) V Y A t r) ▸ rows r
    have ht := use (.inr (.inr (.inr 0)))
    have hg := use (.inr (.inr (.inr 1)))
    simp only [rhs,ite_true,Fin.isValue,Fin.reduceEq,ite_false] at ht hg
    refine ⟨t,Y,by linarith,?_,?_,by linarith⟩
    · intro r
      exact sub_nonpos.mp (use (.inl r))
    · intro i
      exact neg_nonpos.mp (use (.inr (.inr (.inl i))))
  · rintro ⟨t,Y,ht,qr,weak,gain⟩
    let d := vec Y (fun _ => t) t
    let x (j : Fin (nc n m)) := d ((cc n m).symm j)
    refine ⟨x,(decoded lo hi v A x).2 ?_⟩
    simp only [x,Equiv.symm_apply_apply]
    constructor
    · rintro (⟨i,g⟩|(g|s))
      · have h := qr (.inl (i,g))
        simpa [d,vec,quotaRow,quotaRhs,entryForm] using h
      · exact zero_le_one.trans ht
      · exact zero_le_one.trans ht
    · intro r
      rw [show d=vec Y (fun _=>t) t from rfl,row_eval]
      rcases r with r|((g|g)|(i|b))
      · exact sub_nonpos.mpr (qr r)
      · rfl
      · rfl
      · exact neg_nonpos.mpr (weak i)
      · by_cases hb : b=0
        · simpa [hb,rhs] using neg_le_neg ht
        · simpa [hb,rhs] using neg_le_neg gain

theorem tag {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    (Lax109476Proofs.RamUniformSolver.solve (encodeProgram (program lo hi v A))).head?=some 1 ↔
      ParetoOptimal lo hi (Interval.toReal v) (integralFractional A) := by
  let P:=program lo hi v A
  have hb : IsBoundedAbove (Lax109476.RationalCertificates.toReal P) := by
    refine ⟨0,fun z _ => ?_⟩
    simp [primalValue,P,program,Lax109476.RationalCertificates.toReal]
  obtain ⟨cert,word,valid⟩ := Lax109476Proofs.RamUniformSolver.correct _ _ P
  have ok := Lax109476Proofs.Certificates.certificate_soundness _ _ P cert valid
  change (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)).head?=some 1 ↔ _
  rw [word]
  cases cert with
  | optimal x y =>
    have hp := (feasible_iff lo hi v A).mp ⟨_,ok.1⟩
    simp [encodeCertificate,hp]
  | infeasible y =>
    have hp : ParetoOptimal lo hi (Interval.toReal v) (integralFractional A) := by
      by_contra no; exact ok ((feasible_iff lo hi v A).mpr no)
    simp [encodeCertificate,hp]
  | unbounded x d => exact False.elim (ok.2 hb)
end FairDivision.FE.MixedManna.Interval.ParetoImprovementProgram
