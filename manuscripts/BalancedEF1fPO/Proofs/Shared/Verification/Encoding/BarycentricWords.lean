import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexPacket
import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteWitness
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP
import ArithmeticPrograms.Rational.RationalWordFieldFP
import Mathlib.Data.List.TakeDrop

/-! Turn the binary barycentric numerators into the rational weights of the addendum lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FairDivision.FE.MixedManna.Interval.BarycentricWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN Lax109476.RationalEncoding
abbrev W := List Bool
def input {d N : ℕ} (rho : ℚ) (p : Pt d N) :=
  pair (pair (List.replicate (d+1) true) (pair (rat rho) (rat N))) (block (List.ofFn p.1))
def n (z : W) := (pairFst (pairFst z)).length
def rho (z : W) := pairFst (pairSnd (pairFst z))
def mesh (z : W) := pairSnd (pairSnd (pairFst z))
private def plan : NaturalWordFrame.Plan := [.emitSlice (.add (.literal 1) (.cell 0)) (.literal 1)]
noncomputable def coord (u : W) := field 0 ++ NaturalWordFrame.source plan (field (pairSnd u).length ++ pairSnd (pairFst u)) ++ field 1
noncomputable def weight (u : W) :=
  let z:=pairFst u
  let k:=run .sub (rat 1) (run .mul (FoldedWordLinear.natRat (n z)) (rho z))
  run .add (rho z) (run .mul k (run .mul (coord u) (RationalWordFieldFP.inverse (mesh z))))
noncomputable def output := emit n weight
def weights {d N : ℕ} (rho : ℚ) (p : Pt d N) (i : Fin (d+1)) : ℚ :=
  rho+(1-(d+1:ℕ)*rho)*((p.1 i:ℚ)/N)
theorem output_fp : output∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have s:=Cobham.sndBlock_mem_FP
  have nn : UnaryFn n:=UnaryFn.length (mem_FP_comp f f)
  have fr:=mem_FP_comp (mem_FP_comp (mem_FP_comp f f) s) f
  have fm:=mem_FP_comp (mem_FP_comp (mem_FP_comp f f) s) s
  have c:=Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP (field 0)) (mem_FP_comp
    (Cobham.appendFn_mem_FP (field_fp UnaryFn.index) (mem_FP_comp f s)) (NaturalWordFrame.source_mem_FP plan))) (constFn_mem_FP (field 1))
  have k:=run_mem_FP .sub (constFn_mem_FP (rat 1)) (run_mem_FP .mul (FoldedWordLinear.nat_fp (nn.comp f)) fr)
  exact emit_fp nn (run_mem_FP .add fr (run_mem_FP .mul k (run_mem_FP .mul c (mem_FP_comp fm RationalWordFieldFP.physical.1))))
theorem spells {d N : ℕ} (hN : 0<N) (rho : ℚ) (p : Pt d N) :
    output (input rho p)=block (encodeVector (weights rho p)) := by
  let z:=input rho p
  have hn:n z=d+1:=by simp [n,z,input]
  have hr:BarycentricWords.rho z=rat rho:=by simp [BarycentricWords.rho,z,input]
  have hm:mesh z=rat N:=by simp [mesh,z,input]
  apply OptimalPrimalWordFP.emit_vector n weight z _ hn
  intro i
  let xs:=List.ofFn p.1
  let seq:=i.val::xs
  have eq : field i.val++block xs=block seq:=by simp [seq,field,block,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]
  have idx : i.val<xs.length:=by simpa [xs] using i.isLt
  have one : (xs.drop i.val).take 1=[p.1 i] := by
    rw [List.take_one_drop_eq_of_lt_length idx]
    simp only [xs,List.get_eq_getElem,List.getElem_ofFn]
  have frame:=NaturalWordFrame.source_on_words plan seq (by
    simp [plan,seq,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval]; omega)
  have co : coord (child z i)=rat (p.1 i) := by
    unfold coord
    simp only [child,pairFst_pair,pairSnd_pair,List.length_replicate]
    rw [show pairSnd z=block xs from pairSnd_pair ..,eq]
    change NaturalWordFrame.source plan (block seq)=block (NaturalWordFrame.output plan seq) at frame
    rw [frame]
    have out : NaturalWordFrame.output plan seq=[p.1 i] := by
      simpa [plan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,seq,Nat.add_comm] using one
    rw [out]
    exact FoldedWordLinear.nat_word _
  change weight (child z i)=_
  unfold weight
  simp only [child,pairFst_pair,show coord (pair z (List.replicate i.val true))=_ from co,hm,hr,hn,
    RationalWordFieldFP.inverse_pos (N:ℚ) (by exact_mod_cast hN),FoldedWordLinear.nat_word,run_rat,Op.eval,weights,div_eq_mul_inv]
theorem real {d N : ℕ} (rho : ℚ) (p : Pt d N) (i : Fin (d+1)) : (weights rho p i:ℝ)=vertexWeights rho p i := by
  simp [weights,vertexWeights,realize]
end FairDivision.FE.MixedManna.Interval.BarycentricWords
