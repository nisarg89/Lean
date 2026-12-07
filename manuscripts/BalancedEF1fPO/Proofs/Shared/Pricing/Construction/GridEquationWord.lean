import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.GridTupleDigits
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP
import ArithmeticPrograms.LinearProgramming.UniformLaxSolverFP

/-! Sample a numbered tuple of face equations using a native rational LP. Application code supplies one equation entry and one right-side entry. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.GridEquationWord
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP RationalWordOpsFP
open Lax109476.RationalEncoding
abbrev W := List Bool
def atIndex (z : W) := (pairSnd z).length
def lookup (entry : W → W) (q : W) (key sign : ℕ) := entry (child (child q key) sign)
def tupleRow (j c : ℕ) := if j<c then j else j-c
noncomputable def negIf (a : W) (p : Bool) := if p then run .sub (rat 0) a else a
noncomputable def coeff (r c code : W → ℕ) (entry : W → W) (z : W) : W :=
  let u:=pairFst z; let q:=pairFst u; let i:=atIndex u; let j:=atIndex z; let t:=tupleRow i (c q)
  let key:=GridTupleDigits.rowKey (code q) (r q) (c q) t; let sign:=GridTupleDigits.rowSign (code q) (c q) t
  negIf (entry (child (child (child q key) sign) j)) (decide (c q ≤ i))
noncomputable def rhs (r c code : W → ℕ) (entry : W → W) (z : W) : W :=
  let q:=pairFst z; let i:=atIndex z; let t:=tupleRow i (c q)
  let key:=GridTupleDigits.rowKey (code q) (r q) (c q) t; let sign:=GridTupleDigits.rowSign (code q) (c q) t
  negIf (lookup entry q key sign) (decide (c q ≤ i))
noncomputable def word (r c code : W → ℕ) (A b : W → W) :=
  table (fun q=> c q+c q) c (coeff r c code A) (rhs r c code b) (fun _=>rat 0)
theorem word_fp {r c code : W → ℕ} (hr : UnaryFn r) (hc : UnaryFn c) (he : UnaryFn code)
    {A b : W → W} (hm : A∈FP) (hb : b∈FP) : word r c code A b∈FP := by
  have childfp {src : W → W} {num : W → ℕ} (s : src∈FP) (n : UnaryFn num) :
      (fun z => child (src z) (num z))∈FP := Cobham.pairFn_mem_FP s n.mem_FP
  have indices {q : W → W} {i : W → ℕ} (hq : q∈FP) (hi : UnaryFn i) :
      let t := fun z => tupleRow (i z) (c (q z))
      let signed := fun z => child (child (q z) (GridTupleDigits.rowKey (code (q z)) (r (q z)) (c (q z)) (t z)))
        (GridTupleDigits.rowSign (code (q z)) (c (q z)) (t z))
      signed∈FP := by
    have cn := hc.comp hq
    have ht : UnaryFn (fun z => tupleRow (i z) (c (q z))) :=
      UnaryFn.ite (FPPred.lt hi cn) hi (hi.sub cn)
    have hd := GridTupleDigits.unary (he.comp hq) (hr.comp hq) cn ht
    exact childfp (childfp hq hd.1) hd.2
  have neg {val : W → W} {i q : W → ℕ} (hv : val∈FP) (hi : UnaryFn i) (hq : UnaryFn q) :
      (fun z => negIf (val z) (decide (q z ≤ i z)))∈FP := by
    apply mem_FP_of_eq ((FPPred.le hq hi).ite_mem_FP (run_mem_FP .sub (constFn_mem_FP (rat 0)) hv) hv)
    intro z
    simp [negIf]
  have origin := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have index : UnaryFn atIndex := UnaryFn.index
  have incl := index.comp Cobham.fstBlock_mem_FP
  have hA := neg (mem_FP_comp (childfp (indices origin incl) index) hm) incl (hc.comp origin)
  have hB := neg (mem_FP_comp (indices Cobham.fstBlock_mem_FP index) hb) index (hc.comp Cobham.fstBlock_mem_FP)
  exact table_fp (hc.add hc) hc hA hB (constFn_mem_FP (rat 0))
theorem word_exact {R C : ℕ} (a : Fin (((C+(R+C))^C)*(3^C))) (z : W)
    (r c code : W → ℕ) (hr : r z=R) (hc : c z=C) (he : code z=a.val)
    (row : Fin R → Ordering → Fin C → ℚ) (bound : Fin R → ℚ) (lo hi : Fin C → ℚ) (A b : W → W)
    (hA : ∀ (k : Fin (C+(R+C))) (s : Fin 3) (j : Fin C), A (child (child (child z k) s) j)=
      rat ((BoxedOmittedLP.line row bound lo hi k (BoxedTernarySamples.sign s)).1 j))
    (hb : ∀ (k : Fin (C+(R+C))) (s : Fin 3), b (child (child z k) s)=
      rat ((BoxedOmittedLP.line row bound lo hi k (BoxedTernarySamples.sign s)).2)) :
    word r c code A b z=chunk (encodeProgram (BoxedOmittedLP.program
      (BoxedLPFaceGrid.requests row bound lo hi (finProdFinEquiv.symm a)))) := by
  let pairCode := finProdFinEquiv.symm a
  let L := BoxedLPFaceGrid.requests row bound lo hi pairCode
  have digit (j : Fin C) := GridTupleDigits.exact_digits a j
  have posA (k : Fin C) (j : Fin C) :
      A (child (child (child z (GridTupleDigits.rowKey a R C k)) (GridTupleDigits.rowSign a C k)) j)=rat ((L k).1 j) := by
    rw [(digit k).1,(digit k).2]
    exact hA _ _ _
  have posB (k : Fin C) :
      b (child (child z (GridTupleDigits.rowKey a R C k)) (GridTupleDigits.rowSign a C k))=rat ((L k).2) := by
    rw [(digit k).1,(digit k).2]
    exact hb _ _
  have fst (q : W) (i : ℕ) : pairFst (child q i)=q := by simp [child]
  have ind (q : W) (i : ℕ) : atIndex (child q i)=i := by simp [child,atIndex]
  let P := BoxedOmittedLP.program L
  apply table_agrees _ _ _ _ _ _ P (by rw [hc]) hc
  · intro i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [P,BoxedOmittedLP.program,finSumFinEquiv_symm_apply_castAdd]
      change _=rat ((L k).1 j)
      simp [coeff,ind,fst,hr,hc,he,tupleRow,negIf,k.isLt,posA]
    · simp only [P,BoxedOmittedLP.program,finSumFinEquiv_symm_apply_natAdd]
      change _=rat (-((L k).1 j))
      simp [coeff,ind,fst,hr,hc,he,tupleRow,negIf,posA,run_rat,Op.eval]
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [P,BoxedOmittedLP.program,finSumFinEquiv_symm_apply_castAdd]
      change _=rat ((L k).2)
      simp [rhs,ind,fst,hr,hc,he,tupleRow,negIf,k.isLt,lookup,posB]
    · simp only [P,BoxedOmittedLP.program,finSumFinEquiv_symm_apply_natAdd]
      change _=rat (-((L k).2))
      simp [rhs,ind,fst,hr,hc,he,tupleRow,negIf,lookup,posB,run_rat,Op.eval]
  · intro j; rfl
end FairDivision.FE.MixedManna.GridEquationWord
