import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTOutputIndices
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP

/-! Read signed agent potentials and item prices out of an ordinary split-variable padded KKT solver reply. -/
set_option autoImplicit false
namespace FairDivision.FE.SignedKKTPriceWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476.RationalCertificates
abbrev W := List Bool
def source (n m : ℕ) (reply : W) := pair (pair (List.replicate n true) (List.replicate m true)) reply
def agents (z : W) := (pairFst (pairFst z)).length
def items (z : W) := (pairSnd (pairFst z)).length
def idx (z : W) := (pairSnd z).length
def first (price : Bool) (z : W) := (if price then agents (pairFst z) else 0)+idx z
def second (price : Bool) (z : W) :=
  let n:=agents (pairFst z); let m:=items (pairFst z)
  n+(m+n)+spernerQPRowCount n m+first price z
def reply (z : W) := pairSnd (pairFst z)
noncomputable def coordinate (price : Bool) (z : W) :=
  run .sub (OptimalPrimalWordFP.read (first price) reply z) (OptimalPrimalWordFP.read (second price) reply z)
noncomputable def output (z : W) := emit agents (coordinate false) z ++ emit items (coordinate true) z

def signed {n m : ℕ} (x : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ) (j : SpernerQPVar n m) :=
  x ((spernerQPPaddedKKTSplitFinEquiv n m) (.inl (.inl j))) -
    x ((spernerQPPaddedKKTSplitFinEquiv n m) (.inr (.inl j)))

private theorem dims : UnaryFn agents ∧ UnaryFn items :=
  ⟨UnaryFn.length (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP),
    UnaryFn.length (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP)⟩

private theorem coord_fp (price : Bool) : coordinate price∈FP := by
  let n:=dims.1.comp Cobham.fstBlock_mem_FP
  let m:=dims.2.comp Cobham.fstBlock_mem_FP
  have c : UnaryFn (first price) := by
    cases price
    · exact (UnaryFn.const 0).add UnaryFn.index
    · exact n.add UnaryFn.index
  have R:=((n.mul m).add ((UnaryFn.const 5).mul n)).add ((UnaryFn.const 2).mul m)
  have q : reply∈FP:=mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
  exact run_mem_FP .sub (OptimalPrimalWordFP.read_fp c q)
    (OptimalPrimalWordFP.read_fp (((n.add (m.add n)).add R).add c) q)

theorem output_fp : output∈FP := Cobham.appendFn_mem_FP (emit_fp dims.1 (coord_fp false)) (emit_fp dims.2 (coord_fp true))

theorem output_exact {n m d : ℕ} (x : Fin (spernerQPPaddedKKTSplitCount n m)→ℚ) (y : Fin d→ℚ) :
    output (source n m (chunk (encodeCertificate (.optimal x y)))) =
      chunk (encodeVector (fun i => signed x (.xi i)) ++ encodeVector (fun g => signed x (.price g))) := by
  let z:=source n m (chunk (encodeCertificate (.optimal x y)))
  have hn : agents z=n := by simp [agents,z,source]
  have hm : items z=m := by simp [items,z,source]
  have read (p : Bool) (i : ℕ) (j : SpernerQPVar n m)
      (hj : first p (child z i)=((spernerQPVarFinEquiv n m) j).val) : coordinate p (child z i)=rat (signed x j) := by
    let k:=spernerQPPaddedKKTSplitFinEquiv n m
    let u:=child z i
    have src : reply u=chunk (encodeCertificate (.optimal x y)) := by simp [u,z,source,reply,child]
    have firstIdx : first p u = (k (.inl (.inl j))).val := hj.trans (spernerQPPaddedKKT_positive_var_index j).symm
    have secondIdx : second p u = (k (.inr (.inl j))).val := by
      rw [spernerQPPaddedKKT_negative_var_index]
      simp only [u,second,child,pairFst_pair,hn,hm]
      exact congrArg (fun a => n+(m+n)+spernerQPRowCount n m+a) hj
    have h1:=OptimalPrimalWordFP.read_correct x y _ _ _ u firstIdx src
    have h2:=OptimalPrimalWordFP.read_correct x y _ _ _ u secondIdx src
    change run .sub (OptimalPrimalWordFP.read (first p) reply u) (OptimalPrimalWordFP.read (second p) reply u)=_
    rw [h1,h2,run_rat]; rfl
  have a (i : Fin n) : coordinate false (child z i.val)=rat (signed x (.xi i)) := by
    apply read; rw [spernerQPVar_xi_index]; simp [first,idx,child]
  have b (g : Fin m) : coordinate true (child z g.val)=rat (signed x (.price g)) := by
    apply read; rw [spernerQPVar_price_index]; simp [first,idx,child,hn]
  change emit agents _ z ++ emit items _ z=_
  rw [OptimalPrimalWordFP.emit_vector _ _ z _ hn a,OptimalPrimalWordFP.emit_vector _ _ z _ hm b]
  simp [chunk,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]
end FairDivision.FE.SignedKKTPriceWords
