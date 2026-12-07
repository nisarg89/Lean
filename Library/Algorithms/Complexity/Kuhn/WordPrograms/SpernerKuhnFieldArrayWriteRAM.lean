import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnFieldArrayReadRAM
import Lax808846Proofs.Frame
import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# One counted serializer for all local Kuhn candidate fields

The command reads each natural array entry and emits the requested number
of little-endian bits, retaining all leading zero padding. This is the
inverse physical layout of the shared field-array reader. The source
contains neither a dimension literal nor a selected-neighbor literal.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnFieldArrayWriteRAM

open FairDivision.FE Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open SpernerKuhnFieldArrayReadRAM SpernerKuhnFixedWidthBitsRAM

/-- One stored field is emitted before incrementing the outer counter. -/
def step (a : String) : Com :=
  .seq (.assign "hdr.v" (.get a (.var "writeFields.i")))
    (.seq SpernerKuhnFixedWidthBitsRAM.program
      (.assign "writeFields.i" (.add (.var "writeFields.i") (.lit 1))))

def program (a : String) : Com :=
  .seq (.assign "fixed.width" (.var "fields.width"))
    (.seq (.assign "writeFields.i" (.lit 0))
      (.while (.lt (.var "writeFields.i") (.var "fields.count")) (step a)))

private def Invariant (a : String) (xs : List ℕ) (w : ℕ) (O : List ℕ) (σ : Env) : Prop :=
  σ.arrs a = xs ∧ σ.vars "fields.count" = xs.length ∧
    σ.vars "fixed.width" = w ∧ σ.vars "writeFields.i" ≤ xs.length ∧
    σ.out = O ++ bitWords (fields w (xs.take (σ.vars "writeFields.i")))

private theorem step_spec (a : String) (xs : List ℕ) (w B : ℕ) (O : List ℕ)
    (hB : 2 < B) (hw : w < B) (hlen : xs.length < B)
    (hvalues : ∀ v ∈ xs, v < B) :
    Spec B (fun σ => Invariant a xs w O σ ∧ σ.vars "writeFields.i" < xs.length)
      (step a)
      (fun σ τ => Invariant a xs w O τ ∧
        τ.vars "writeFields.i" = σ.vars "writeFields.i" + 1)
      (22 * w + 13) := by
  intro σ ⟨hI,hi⟩
  let i := σ.vars "writeFields.i"
  let v := xs[i]!
  have hv : v < B := hvalues _ (by
    rw [show v=xs[i] from getElem!_pos xs i hi]
    exact List.getElem_mem hi)
  let ρ := σ.setVar "hdr.v" v
  have hread : Run B (.assign "hdr.v" (.get a (.var "writeFields.i"))) σ ρ 3 := by
    apply Run.assign
    apply evalB_get (k:=i)
    · exact evalB_var (by omega)
    · rw [hI.1, List.getElem?_eq_getElem hi]
      rw [show v=xs[i] from getElem!_pos xs i hi]
    · exact hv
  obtain ⟨υ,hwrit,houtυ,hwidthυ,harrυ,hinυ⟩ :=
    SpernerKuhnFixedWidthBitsRAM.program_spec v w B hB hv hw ρ
      ⟨by simp [ρ],by simpa [ρ] using hI.2.2.1⟩
  have hiυ : υ.vars "writeFields.i" = i :=
    (hwrit.frame_var _ (by decide)).trans (by simp [ρ,i])
  let τ := υ.setVar "writeFields.i" (i + 1)
  have hinc : Run B (.assign "writeFields.i" (.add (.var "writeFields.i") (.lit 1))) υ τ 4 := by
    apply Run.assign
    apply evalB_bin (op:=.add) (evalB_var_iff.mpr ⟨hiυ.symm,by rw [hiυ];omega⟩)
      (evalB_lit (by omega : 1<B))
    change i+1<B
    omega
  have hall := hread.seq (hwrit.seq hinc)
  refine ⟨τ,by simpa only [step] using hall.mono (K' := 22*w+13) (by omega),?_,by simp [τ,i]⟩
  refine ⟨by simpa [τ,harrυ,ρ] using hI.1,
    (hall.frame_var _ (by simp [Com.wvars,SpernerKuhnFixedWidthBitsRAM.program,SpernerKuhnFixedWidthBitsRAM.step,Hardness.NatHeaderBinaryStepRAM.emitBinaryStep])).trans hI.2.1,
    by simpa [τ] using hwidthυ,by simp [τ]; omega,?_⟩
  have htake : xs.take (i + 1) = xs.take i ++ [v] := by
    rw [show v=xs[i] from getElem!_pos xs i hi]
    exact List.take_succ_eq_append_getElem hi
  rw [hinc.out_eq (by decide),houtυ]
  simp [τ,ρ,hI.2.2.2.2,htake,fields,bitWords,List.flatMap_append,
    List.map_append,List.append_assoc,i]

/-- Exact output bits for an arbitrary stored natural array. The input,
all arrays, and all nonwriter context are retained. -/
theorem program_spec (a : String) (xs : List ℕ) (w B : ℕ)
    (hB : 2 < B) (hw : w < B) (hlen : xs.length < B)
    (hvalues : ∀ v ∈ xs, v < B) :
    Spec B (fun σ => σ.arrs a = xs ∧ σ.vars "fields.count" = xs.length ∧
      σ.vars "fields.width" = w)
      (program a)
      (fun σ τ => τ.out = σ.out ++ bitWords (fields w xs) ∧
        τ.vars "fields.count" = xs.length ∧ τ.vars "fixed.width" = w ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp)
      ((22 * w + 17) * xs.length + 8) := by
  intro σ ⟨ha,hcount,hwidth⟩
  let I := Invariant a xs w σ.out
  have hloop := Spec.forRangeZero "writeFields.i" "fields.count" I xs.length
    (22 * w + 13) hlen (fun _ h => h.2.2.2.1) (fun _ h => h.2.1)
    (step_spec a xs w B σ.out hB hw hlen hvalues)
  let ρ := σ.setVar "fixed.width" w
  have hwidthRun : Run B (.assign "fixed.width" (.var "fields.width")) σ ρ 2 := by
    exact Run.assign (evalB_var_iff.mpr ⟨hwidth.symm,by rw [hwidth];exact hw⟩)
  have hI : I (ρ.setVar "writeFields.i" 0) := by
    simp [I,Invariant,ρ,ha,hcount,fields,bitWords]
  obtain ⟨τ,hr,hIτ,hiτ⟩ := hloop ρ hI
  have hall := hwidthRun.seq hr
  refine ⟨τ,by simpa only [program] using hall.mono (K' := (22*w+17)*xs.length+8) (by exact le_of_eq (by ring)),?_,hIτ.2.1,hIτ.2.2.1,
    hall.frame_arrs_eqOn (by rfl),hall.frame_inp (by simp [Com.reads,step,SpernerKuhnFixedWidthBitsRAM.program,SpernerKuhnFixedWidthBitsRAM.step,Hardness.NatHeaderBinaryStepRAM.emitBinaryStep])⟩
  simpa [I,Invariant,hiτ] using hIτ.2.2.2.2

end FairDivision.FE.SpernerKuhnFieldArrayWriteRAM
