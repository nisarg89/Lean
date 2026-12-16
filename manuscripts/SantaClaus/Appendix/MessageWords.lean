import Algorithms.SC.WordDriver
import SantaClaus.Appendix.MaskWords
import SantaClaus.Appendix.RowWords

/-! Parsing and emitting the framed messages accepted by the adaptive word driver. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

def queryMessage (threshold tail : Word) := tail ++ (frame threshold).reverse ++ [false]

def recordColor (u e : Word) := cappedNat (fieldAt e 0) (Capped.agentsField u)
def recordFirst (u e : Word) := cappedNat (fieldAt e 1) (Capped.agentsField u)
def recordBranch (u e : Word) :=
  if recordFirst u e = 0 then recordColor u e else recordFirst u e - 1
def recordRow (u e : Word) := fieldAt (fieldAt u 1) (recordColor u e)
def recordLabel (u e j : Word) := selectRowWord (recordRow u e) j

theorem frameBefore_fp {x y : Word → Word} (hx : x ∈ FP) (hy : y ∈ FP) :
    (fun z => frame (x z) ++ y z) ∈ FP := by
  exact Cobham.appendFn_mem_FP (frame_fp hx) hy

theorem queryMessage_fp {x y : Word → Word} (hx : x ∈ FP) (hy : y ∈ FP) :
    (fun z => queryMessage (x z) (y z)) ∈ FP := by
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hy
    (mem_FP_comp (frame_fp hx) reverse_mem_FP)) (constFn_mem_FP [false])

theorem driverFinish_fp {y : Word → Word} (hy : y ∈ FP) : (fun z => driverFinish (y z)) ∈ FP := by
  exact Cobham.appendFn_mem_FP (mem_FP_comp hy reverse_mem_FP) (constFn_mem_FP [true])

theorem recordColor_fp {u e : Word → Word} (hu : u ∈ FP) (he : e ∈ FP) :
    UnaryFn fun z => recordColor (u z) (e z) := by
  exact cappedNat_fp (fieldAt_fp he (UnaryFn.const 0)) (Capped.field_dimensions_fp.1.comp hu)

theorem recordFirst_fp {u e : Word → Word} (hu : u ∈ FP) (he : e ∈ FP) :
    UnaryFn fun z => recordFirst (u z) (e z) := by
  exact cappedNat_fp (fieldAt_fp he (UnaryFn.const 1)) (Capped.field_dimensions_fp.1.comp hu)

-- uses: recordColor_fp recordFirst_fp
theorem recordBranch_fp {u e : Word → Word} (hu : u ∈ FP) (he : e ∈ FP) :
    UnaryFn fun z => recordBranch (u z) (e z) := by
  have ha := recordFirst_fp hu he
  exact UnaryFn.ite (FPPred.eq ha (UnaryFn.const 0)) (recordColor_fp hu he)
    (ha.sub (UnaryFn.const 1))

-- uses: recordColor_fp
theorem recordRow_fp {u e : Word → Word} (hu : u ∈ FP) (he : e ∈ FP) :
    (fun z => recordRow (u z) (e z)) ∈ FP := by
  exact fieldAt_fp (fieldAt_fp hu (UnaryFn.const 1)) (recordColor_fp hu he)

-- uses: recordRow_fp selectRowWord_fp
theorem recordLabel_fp {u e j : Word → Word} (hu : u ∈ FP) (he : e ∈ FP) (hj : j ∈ FP) :
    (fun z => recordLabel (u z) (e z) (j z)) ∈ FP := by
  exact selectRowWord_fp (recordRow_fp hu he) hj

end SantaClaus
