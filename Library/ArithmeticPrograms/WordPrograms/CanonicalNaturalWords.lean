import ArithmeticPrograms.CircuitCompiler.CanonicalPointwiseCompiler
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2

/-! The canonical machine reads and emits the literal two-bit spelling of the native word alphabet. -/
set_option autoImplicit false
namespace FairDivision.Optimization.CanonicalNaturalWords
open Complexity FinitePointwiseRuntime CanonicalWordTime BooleanWordCodecsTM2 Polynomial Lax759944.BinaryWordEncoding
variable {α : Type} {input output : α→List ℕ} {cost : α→ℕ}
theorem transfer (native : FinitePointwiseRuntime.Computer (encode∘input) encode output cost) :
    ∃ p : Polynomial ℕ, CanonicalWordTime.Computer input output
      (fun a=>p.eval (bitSize (input a)+bitSize (output a)+cost a+1)) := by
  classical
  obtain ⟨de⟩ := decodeSymbols_finitePolytime
  obtain ⟨en⟩ := encodeSymbols_finitePolytime
  let pre := (ofFiniteComputer de).reindex (fun a=>word (input a))
  let prepared := pre.changeOutput (ed:=encode∘input) (k:=id) (fun a=>decodeSymbols_encode _)
  let post := (ofFiniteComputer en).reindex (fun s : List ℕ=>encode s)
  let both := FinitePointwiseRuntime.compose (FinitePointwiseRuntime.compose prepared native) post
  obtain ⟨p,k,M,cert⟩ := CanonicalPointwiseCompiler.binary both
  let P : Polynomial ℕ := 10*X+de.time.comp (2*X)+en.time+20
  refine ⟨p.comp P,k,M,?_⟩
  intro a
  let I := bitSize (input a)
  let O := bitSize (output a)
  let H := I+O+cost a+1
  have hi : I≤H := by dsimp [H]; omega
  have ho : O≤H := by dsimp [H]; omega
  have hc : cost a≤H := by dsimp [H]; omega
  have run := cert a
  change M.ProducesInTime (word (input a)) (word (output a)) (p.eval ((word (input a)).length+(word (output a)).length+
      (de.time.eval (word (input a)).length+cost a+2*(encode (input a)).length+2+
       en.time.eval (encode (output a)).length+2*(encode (output a)).length+2)+1)) at run
  apply Complexity.TM.ProducesInTime.mono _ run
  change _ ≤ (p.comp P).eval H
  rw [eval_comp]
  apply Lax218471Proofs.PolynomialBounds.eval_mono
  simp only [word,encodeSymbols_length]
  change 2*I+2*O+(de.time.eval (2*I)+cost a+2*I+2+en.time.eval O+2*O+2)+1≤P.eval H
  have hd := Lax218471Proofs.PolynomialBounds.eval_mono de.time (Nat.mul_le_mul_left 2 hi)
  have he := Lax218471Proofs.PolynomialBounds.eval_mono en.time ho
  simp only [P,eval_add,eval_mul,eval_comp,eval_ofNat,eval_X]
  omega

end FairDivision.Optimization.CanonicalNaturalWords
