import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotMeshRAM
import ArithmeticPrograms.RAM.RamCopyInputPrefix
import ArithmeticPrograms.RAM.RamWordBoundMonotone
import Mathlib.Tactic

/-!
# Retaining the ordinary integer table while computing its mesh

The input is precisely the previous uniform scaling producer's output.
The table is copied once, with its literal three-word grouped rational data
retained. This prevents a polynomial-in-dimension loop from being advertised
as polynomial in a four-word header: the full valuation table is present on
the physical input tape throughout this uniform stage.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace FairDivision.FE.SpernerRecordedSlotMeshFrameRAM

open FairDivision.FE SpernerUniformIntegerPreprocessRAM
open SpernerRecordedSlotIntegerMeshBudget
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.Optimization.RamCopyInputPrefix
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalSizeBounds

abbrev Case := SpernerUniformIntegerPreprocessRAM.Case

def inputWords (a : Case) : List ℕ := SpernerUniformIntegerPreprocessRAM.outputWords a

def q (a : Case) : ℕ := mesh (n a) a.m (V a) (D a)

def payload (a : Case) : List ℕ := (fixedAgentValuationWordTape (scaled a)).drop 2

/-- Physical instance spelling retained by the PPAD graph producer. -/
def outputWords (a : Case) : List ℕ :=
  [n a, V a, D a, q a, a.m, n a * a.m] ++ payload a

def readHeader : Com :=
  .seq (.read "param.n") (.seq (.read "param.V")
    (.seq (.read "param.D") (.seq (.read "param.m") (.read "coordinate.n"))))

def emitHeader : Com :=
  .seq (.write (.var "param.n")) (.seq (.write (.var "param.V"))
    (.seq (.write (.var "param.D")) (.seq (.write (.var "mesh.q"))
      (.seq (.write (.var "param.m")) (.write (.var "coordinate.n"))))))

def program : Com :=
  .seq readHeader (.seq SpernerRecordedSlotMeshRAM.program
    (.seq emitHeader (.seq (.assign "pack.count" (.mul (.lit 3) (.var "coordinate.n")))
      Hardness.HZAnswerFrameCopyRAM.copyAnswerPayload)))

def wordBound (a : Case) : ℕ := SpernerRecordedSlotMeshRAM.sourceBound (n a) a.m (V a) (D a)

def runCost (a : Case) : ℕ :=
  SpernerRecordedSlotMeshRAM.runCost (n a) a.m (V a) (D a) + 27 + 33 * (n a * a.m)

@[simp] theorem payload_length (a : Case) : (payload a).length = 3 * (n a * a.m) := by
  simp [payload, fixedAgentValuationWordTape, List.length_append]
  omega

theorem input_literal (a : Case) : inputWords a = [n a, V a, D a, a.m, n a * a.m] ++ payload a := by
  simp [inputWords, SpernerUniformIntegerPreprocessRAM.outputWords,
    fixedAgentValuationWordTape, payload, List.append_assoc]

theorem resources (a : Case) :
    2 < wordBound a ∧ n a < wordBound a ∧ a.m < wordBound a ∧
      V a < wordBound a ∧ D a < wordBound a ∧
      3 * (n a * a.m) + 6 < wordBound a ∧ q a < wordBound a := by
  let A := SpernerRecordedSlotMeshRAM.A (n a) a.m (V a) (D a)
  have hA : 1024 ≤ A := by unfold A SpernerRecordedSlotMeshRAM.A; omega
  have hn : n a ≤ A := by unfold A SpernerRecordedSlotMeshRAM.A; omega
  have hm : a.m ≤ A := by unfold A SpernerRecordedSlotMeshRAM.A; omega
  have hV : V a ≤ A := by unfold A SpernerRecordedSlotMeshRAM.A; omega
  have hD : D a ≤ A := by unfold A SpernerRecordedSlotMeshRAM.A; omega
  have hsmall : 3 * (n a * a.m) + 6 < A ^ 32768 := by
    have h2 : n a * a.m ≤ A ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hn hm
    have htwo : 2 ≤ A ^ 2 := (show 2 ≤ A by omega).trans (Nat.le_self_pow (by decide) _)
    suffices 3 * (n a * a.m) + 6 ≤ A ^ 3 from
      this.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide))
    calc
      _ ≤ 6 * A ^ 2 := by omega
      _ ≤ A * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [pow_succ A 2,Nat.mul_comm]
  have hpow : A ≤ A ^ 32768 := Nat.le_self_pow (by decide) _
  have hq : q a < wordBound a := by
    unfold wordBound SpernerRecordedSlotMeshRAM.sourceBound
    unfold SpernerGramDenominatorRAM.meshBase q mesh
    omega
  have cap : A ^ 32768 + 32 < wordBound a := by
    change A ^ 32768 + 32 < A ^ 32768 + _ + _ + 64
    omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hq⟩

theorem payload_bounded (a : Case) : ∀ z ∈ payload a, z < wordBound a := by
  have h := resources a
  have hs := scaled_integral a
  intro z hz
  let xs := List.ofFn (fixedAgentFlatRationalValues (scaled a))
  change z ∈ (xs.map rationalSign ++ xs.map (fun v => v.num.natAbs)) ++ xs.map (fun v => v.den) at hz
  simp only [List.mem_append,List.mem_map] at hz
  rcases hz with (hz | hz) | hz
  · obtain ⟨r, _, rfl⟩ := hz
    exact (rationalSign_le_one r).trans_lt (by omega)
  · obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
    let p := finProdFinEquiv.symm t
    exact (hs p.1 p.2).2.trans_lt h.2.2.2.1
  · obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
    let p := finProdFinEquiv.symm t
    change (scaled a p.1 p.2).den < _
    rw [(hs p.1 p.2).1]
    omega

/-- Complete physical computation of q, retaining all original scaled
valuation entries and leaving no hidden input suffix. -/
theorem program_run (a : Case) :
    ∃ τ, Run (wordBound a) program (initEnv (fun _ => 0) (inputWords a)) τ (runCost a) ∧
      τ.out = outputWords a := by
  obtain ⟨h2, hn, hm, hV, hD, hN, hq⟩ := resources a
  let σ := initEnv (fun _ => 0) (inputWords a)
  let start := (σ.setVar "param.n" (n a)).setVar "param.V" (V a)
  let υ := ((start.setVar "param.D" (D a)).setVar "param.m" a.m).setVar "coordinate.n" (n a * a.m)
  let υ' : Env := {υ with inp := payload a}
  have hread : Run (wordBound a) readHeader σ υ' 5 := by
    let a₁ := { σ.setVar "param.n" (n a) with inp := [V a, D a, a.m, n a * a.m] ++ payload a }
    let a₂ := { a₁.setVar "param.V" (V a) with inp := [D a, a.m, n a * a.m] ++ payload a }
    let a₃ := { a₂.setVar "param.D" (D a) with inp := [a.m, n a * a.m] ++ payload a }
    let a₄ := { a₃.setVar "param.m" a.m with inp := (n a * a.m) :: payload a }
    have h₁ : Run (wordBound a) (.read "param.n") σ a₁ 1 :=
      Run.read (by simp [σ,initEnv,input_literal])
    have h₂ : Run (wordBound a) (.read "param.V") a₁ a₂ 1 := Run.read rfl
    have h₃ : Run (wordBound a) (.read "param.D") a₂ a₃ 1 := Run.read rfl
    have h₄ : Run (wordBound a) (.read "param.m") a₃ a₄ 1 := Run.read rfl
    have h₅ : Run (wordBound a) (.read "coordinate.n") a₄ υ' 1 := Run.read rfl
    exact h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))
  obtain ⟨ρ, hmesh, hqρ, hgapρ, _, hinρ, houtρ⟩ :=
    (SpernerRecordedSlotMeshRAM.program_spec (n a) a.m (V a) (D a)) υ'
      ⟨by simp [υ', υ, start, Env.setVar], by simp [υ', υ, start, Env.setVar],
        by simp [υ', υ, start, Env.setVar], by simp [υ', υ, start, Env.setVar]⟩
  have hnρ : ρ.vars "param.n" = n a := (hmesh.frame_var _ (by decide)).trans (by simp [υ', υ, start, Env.setVar])
  have hmρ : ρ.vars "param.m" = a.m := (hmesh.frame_var _ (by decide)).trans (by simp [υ', υ, start, Env.setVar])
  have hVρ : ρ.vars "param.V" = V a := (hmesh.frame_var _ (by decide)).trans (by simp [υ', υ, start, Env.setVar])
  have hDρ : ρ.vars "param.D" = D a := (hmesh.frame_var _ (by decide)).trans (by simp [υ', υ, start, Env.setVar])
  have hNρ : ρ.vars "coordinate.n" = n a * a.m := (hmesh.frame_var _ (by decide)).trans (by simp [υ', υ, Env.setVar])
  have hcopy := copy_prefix_spec (wordBound a) (payload a) [] (by omega)
    (by rw [payload_length]; omega) (payload_bounded a)
  have head : ∃ κ, Run (wordBound a) emitHeader ρ κ 12 ∧
      κ.out = ρ.out ++ [n a,V a,D a,q a,a.m,n a * a.m] := by
    unfold emitHeader
    run_vcg
    all_goals simp_all [q,List.append_assoc]
  obtain ⟨κ,hwrite,printed⟩ := head
  have hκ : κ.vars "coordinate.n" = n a * a.m := (hwrite.frame_var _ (by decide)).trans hNρ
  have readCount : (Expr.var "coordinate.n").evalB (wordBound a) κ = some (n a * a.m) := by
    simpa [hκ] using evalB_var (B := wordBound a) (σ := κ) (x := "coordinate.n")
      (by rw [hκ]; omega)
  let ξ := κ.setVar "pack.count" (3 * (n a * a.m))
  have setCount : Run (wordBound a)
      (.assign "pack.count" (.mul (.lit 3) (.var "coordinate.n"))) κ ξ 4 :=
    Run.assign (evalB_bin (op := .mul) (evalB_lit (by omega)) readCount (by change 3 * (n a * a.m) < _; omega))
  have packet : ξ.inp = payload a ++ [] := by
    change κ.inp = _
    rw [hwrite.frame_inp (by decide),hinρ]
    simp [υ']
  obtain ⟨τ,copy,out,_,_⟩ := hcopy ξ ⟨by simp [ξ,Env.setVar],packet⟩
  refine ⟨τ,(hread.seq (hmesh.seq (hwrite.seq (setCount.seq copy)))).mono ?_,?_⟩
  · rw [payload_length]
    unfold runCost
    omega
  · simpa [ξ,printed,houtρ,υ',υ,start,σ,initEnv,outputWords,List.append_assoc] using out

end FairDivision.FE.SpernerRecordedSlotMeshFrameRAM
