import ArithmeticPrograms.RAM.CanonicalRunComposition
import ArithmeticPrograms.Machines.CanonicalWordTime
import FairDivision.Computation.Optimization.Convexity.FinitePointwiseComposition
import Complexitylib.Interop.Mathlib.TM2.FP.Internal.Compiler
import Complexitylib.Classes.P.Cobham.Internal.Reverse
import Complexitylib.Classes.P.NormalForm

/-! A fixed native finite-stack binary computer has one standard multitape implementation with polynomial overhead on each successful input. -/
set_option autoImplicit false
namespace FairDivision.Optimization.CanonicalPointwiseCompiler
open Complexity Complexity.MathlibTM2 FinitePointwiseRuntime CanonicalWordTime Polynomial
variable {α β : Type} {input : α→List Bool} {output : β→List Bool} {f : α→β} {cost : α→ℕ}
theorem binary (computer : FinitePointwiseRuntime.Computer input output f cost) :
    ∃ p : Polynomial ℕ, Runs input (output∘f) (fun a=>p.eval ((input a).length+(output (f a)).length+cost a+1)) := by
  classical
  letI : ∀ k, Fintype (computer.tm.Γ k) := computer.workingAlphabetFinite
  obtain ⟨m,G,K,_,machine⟩ := exists_tm0_computer computer.tm
  let M := binaryAdapter computer.tm computer.inputAlphabet computer.outputAlphabet G
  let native := FromMultiTape.toTM (MathlibTM0.MarkedMachine.machine M)
  obtain ⟨nr,R,r,reverse⟩ := mem_FP_iff_computesInTime_polynomial.mp reverse_mem_FP
  let P : Polynomial ℕ := 4*(4*r+11+3*(2*X+C K*X^2+X+4))+11+r
  refine ⟨P,_,Complexity.TM.compositionTM (Complexity.TM.compositionTM R native) R,?_⟩
  intro a
  let i := input a
  let o := output (f a)
  let t := cost a
  let v := i.length+o.length+t+1
  have bound : M.OutputsWithin i.reverse o.reverse (K*(i.length+t+1)^2) := by
    obtain ⟨u,hu,c,run,endc,track⟩ := machine _ _ _ (computer.outputsFun a)
    refine ⟨u,by simpa [i,t] using hu,c,?_,endc,?_⟩
    · rw [marked_run_eq_exec]
      dsimp only [M]
      rw [binaryAdapter_input,List.reverse_reverse]
      exact run
    · intro j
      change ((c.Tape.nth j).2 computer.tm.k₁).map computer.outputAlphabet=_
      rw [track,decode_trInit]
      simp [o,List.map_reverse]
  have hc := FromMultiTape.toTM_computes_output _ (M.computes_cslib bound)
  have step : native.ProducesInTime i.reverse o.reverse (3*(2*i.length+K*(i.length+t+1)^2+o.length+4)) := by simpa only [native,Complexity.TM.ProducesInTime,List.length_reverse] using hc
  have pre := reverse.producesInTime i
  have post := reverse.producesInTime o.reverse
  have runs := CanonicalRunComposition.compose (CanonicalRunComposition.compose pre step) post
  simp only [List.reverse_reverse,List.length_reverse] at runs
  apply Complexity.TM.ProducesInTime.mono _ runs
  have hi : i.length≤v := by dsimp [v]; omega
  have ho : o.length≤v := by dsimp [v]; omega
  have ht : i.length+t+1≤v := by dsimp [v]; omega
  change _ ≤ P.eval v
  simp only [P,eval_add,eval_mul,eval_X,eval_C,eval_pow,eval_ofNat]
  gcongr
  all_goals first | exact Lax218471Proofs.PolynomialBounds.eval_mono r hi | exact Lax218471Proofs.PolynomialBounds.eval_mono r ho | assumption

end FairDivision.Optimization.CanonicalPointwiseCompiler
