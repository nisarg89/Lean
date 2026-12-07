import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordProgram
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP

/-! Read the approximate QP point from the actual first LP response, in KKT query order. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.FoldedPointWord
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FoldedPriceProgram FoldedNativeInput
open RationalWordOpsFP Lax109476.RationalEncoding Lax109476.RationalCertificates UniformLaxProgramFP
abbrev W := List Bool
def native (z : W) := pairFst (pairFst z)
def reply (z : W) := pairSnd (pairFst z)
def index (z : W) := (pairSnd z).length
def column (mode : ℕ) (z : W) := if mode=2 then (agents (native z)+items (native z))*(depth (native z)+1)+index z
  else (depth (native z)+1)*(if mode=1 then agents (native z)+index z else index z)
noncomputable def coord (mode : ℕ) (z : W) : W :=
  let val := OptimalPrimalWordFP.read (column mode) reply z
  if mode=2 then val else run .mul (radius (native z)) (run .sub (run .mul (rat 2) val) (rat 1))
noncomputable def point (z : W) : W :=
  emit (fun u => agents (pairFst u)) (coord 0) z ++ emit (fun u => items (pairFst u)) (coord 1) z ++
    emit (fun u => agents (pairFst u)) (coord 2) z
private theorem coord_fp (mode : ℕ) : coord mode∈FP := by
  have hsrc : native∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hrep : reply∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
  have hn := dimensions.1.comp hsrc
  have hm := dimensions.2.1.comp hsrc
  have hk := (dimensions.2.2.comp hsrc).add (UnaryFn.const 1)
  have hi : UnaryFn index := UnaryFn.index
  have hc : UnaryFn (column mode) := by
    change UnaryFn (fun z => column mode z)
    by_cases e : mode=2
    · simpa [column,e] using (show UnaryFn (fun z => (agents (native z)+items (native z))*(depth (native z)+1)+index z) from ((hn.add hm).mul hk).add hi)
    · by_cases f : mode=1
      · simpa [column,e,f] using (show UnaryFn (fun z => (depth (native z)+1)*(agents (native z)+index z)) from hk.mul (hn.add hi))
      · simpa [column,e,f] using (show UnaryFn (fun z => (depth (native z)+1)*index z) from hk.mul hi)
  have hv := OptimalPrimalWordFP.read_fp hc hrep
  change (fun z => coord mode z)∈FP
  by_cases e : mode=2
  · simpa [coord,e] using hv
  · simpa [coord,e] using run_mem_FP .mul (mem_FP_comp hsrc coordinates.1)
      (run_mem_FP .sub (run_mem_FP .mul (constFn_mem_FP (rat 2)) hv) (constFn_mem_FP (rat 1)))
theorem point_fp : point∈FP := by
  have hn := dimensions.1.comp Cobham.fstBlock_mem_FP
  have hm := dimensions.2.1.comp Cobham.fstBlock_mem_FP
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (emit_fp hn (coord_fp 0)) (emit_fp hm (coord_fp 1))) (emit_fp hn (coord_fp 2))
theorem point_exact {n m k d : ℕ} (M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ)
    (x : Vector n m k) (y : Fin d → ℚ) :
    point (pair (source k M lam w v) (chunk (encodeCertificate (.optimal x y)))) =
      let u := (unpack M x).original
      chunk (encodeVector u.xi ++ encodeVector u.price ++ encodeVector u.positiveXi) := by
  let z := pair (source k M lam w v) (chunk (encodeCertificate (.optimal x y)))
  have cols (mode : ℕ) (i : ℕ) (j : Fin (columnCount n m k))
      (h : column mode (child z i)=j.val) :
      OptimalPrimalWordFP.read (column mode) reply (child z i)=rat (x j) :=
    OptimalPrimalWordFP.read_correct x y j _ _ _ h (by simp [z,child,reply])
  have data (i : ℕ) : radius (native (child z i))=rat M := by simp [native,child,z,FoldedNativeInput.source,radius,payload,tail]
  have hn : agents (pairFst z)=n := by simp [z,FoldedNativeInput.source,agents]
  have hm : items (pairFst z)=m := by simp [z,FoldedNativeInput.source,items,agents,tail]
  have xi (i : Fin n) : coord 0 (child z i)=rat ((unpack M x).original.xi i) := by
    let j := Fin.castAdd n (finProdFinEquiv (Fin.castAdd m i,(0 : Fin (k+1))))
    have hc := cols 0 i j (by simp [j,column,native,child,z,FoldedNativeInput.source,index,agents,items,depth,tail,finProdFinEquiv_apply_val])
    simp only [coord,show ¬ 0=2 by decide,if_false,hc,data,run_rat,Op.eval]
    rfl
  have pr (g : Fin m) : coord 1 (child z g)=rat ((unpack M x).original.price g) := by
    let j := Fin.castAdd n (finProdFinEquiv (Fin.natAdd n g,(0 : Fin (k+1))))
    have hc := cols 1 g j (by simp [j,column,native,child,z,FoldedNativeInput.source,index,agents,items,depth,tail,finProdFinEquiv_apply_val])
    simp only [coord,show ¬ 1=2 by decide,if_false,hc,data,run_rat,Op.eval]
    rfl
  have pos' (i : Fin n) : coord 2 (child z i)=rat ((unpack M x).original.positiveXi i) := by
    let j := Fin.natAdd ((n+m)*(k+1)) i
    have hc := cols 2 i j (by simp [j,column,native,child,z,FoldedNativeInput.source,index,agents,items,depth,tail])
    change (if 2=2 then _ else _) = _
    rw [if_pos rfl,hc]
    rfl
  change point z=_
  unfold point
  rw [OptimalPrimalWordFP.emit_vector (fun u => agents (pairFst u)) (coord 0) z _ hn xi,OptimalPrimalWordFP.emit_vector (fun u => items (pairFst u)) (coord 1) z _ hm pr,
    OptimalPrimalWordFP.emit_vector (fun u => agents (pairFst u)) (coord 2) z _ hn pos']
  simp [chunk,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]
end FairDivision.FE.MixedManna.FoldedPointWord
