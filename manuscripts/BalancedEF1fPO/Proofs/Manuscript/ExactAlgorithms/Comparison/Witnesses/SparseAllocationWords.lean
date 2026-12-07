import FairDivision.Computation.Optimization.Convexity.SparseOwnerCodes
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP
import ArithmeticPrograms.Rational.RationalWordOpsFP
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoOwnerWords

/-! Physical owner vectors obtained by admitting a bounded number of item changes to any supplied default. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.SparseAllocationWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP BoundedLaxFieldsFP RationalWordOpsFP
abbrev W := List Bool
def idx (w : W) := (pairSnd w).length
def base (u : W) := pairFst (pairFst u)
def cell (n m d : W→ℕ) (u : W) := let q:=base u
  SparseOwnerCodes.owner (n q) (m q) (2*n q) (idx (pairFst u)) (idx u) (d (child q (idx u)))
def emitOwners (n m d : W→ℕ) (z : W) := emit (fun u=>m (pairFst u)) (fun u=>field (cell n m d u)) z
theorem emit_fp {n m d : W→ℕ} (hn : UnaryFn n) (hm : UnaryFn m) (hd : UnaryFn d) :
    emitOwners n m d∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have ff:=mem_FP_comp f f
  have defFP : UnaryFn (fun u=>d (child (base u) (idx u))) := hd.comp (mem_FP_pair ff UnaryFn.index.mem_FP)
  have c := SparseOwnerCodes.owner_unary (hn.comp ff) (hm.comp ff) ((UnaryFn.const 2).mul (hn.comp ff))
    (UnaryFn.index.comp f) UnaryFn.index defFP
  exact UniformLaxProgramFP.emit_fp (hm.comp f) (field_fp c)
theorem emits {N M : ℕ} (n m d : W→ℕ) (q : W) (hn : n q=N) (hm : m q=M) (c : ℕ)
    (fallback : Fin M→Fin N) (hd : ∀ g : Fin M,d (child q g)=(fallback g).val) (pos : 0 < N) :
    ∃ A : Allocation N M, emitOwners n m d (child q c)=block (rationalParetoOwnerWords A) ∧
      ∀g : Fin M,(A g).val=SparseOwnerCodes.owner N M (2*N) c g (fallback g) := by
  let choose (g : Fin M) := SparseOwnerCodes.owner N M (2*N) c g (fallback g)
  have bounded (g : Fin M) : choose g < N := by
    dsimp [choose,SparseOwnerCodes.owner]
    split
    · exact Nat.mod_lt _ pos
    · exact (fallback g).isLt
  let A : Allocation N M := fun g=>⟨choose g,bounded g⟩
  refine ⟨A,?_,fun _=>rfl⟩
  let z:=child q c
  have mc : m (pairFst z)=M := by simpa [z,child] using hm
  have el (g : Fin M) : cell n m d (child z g)=(A g).val := by
    have hg : d (pair q (List.replicate g.val true))=(fallback g).val := hd g
    simp [cell,base,idx,z,child,hn,hm,hg,choose,A]
  have xs : (List.range M).map (fun j=>cell n m d (child z j))=rationalParetoOwnerWords A := by
    apply List.ext_getElem (by simp [rationalParetoOwnerWords])
    intro i hi hj
    have h : i<M := by simpa using hi
    simpa only [List.getElem_map,List.getElem_range,rationalParetoOwnerWords,List.getElem_ofFn] using el ⟨i,h⟩
  change emit (fun u=>m (pairFst u)) (fun u=>field (cell n m d u)) z=_
  rw [emit,mc,←xs]
  simp [block,field,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,
    List.flatMap_map,List.flatMap_assoc,Function.comp_def]
end FairDivision.FE.MixedManna.SparseAllocationWords
