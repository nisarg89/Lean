import ArithmeticPrograms.Rational.RationalWordInputsFP
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices
import ArithmeticPrograms.LinearProgramming.LaxOptimalCertificateFlatPayload
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! Extract rational primal coordinates from an actual optimal LP reply, and serialize variable-size rational vectors. -/
set_option autoImplicit false
namespace FairDivision.Optimization.OptimalPrimalWordFP
open Complexity Complexity.Tactic.PolyTime Lax109476.RationalEncoding Lax109476.RationalCertificates
open RationalWordOpsFP UniformLaxProgramFP
abbrev W := List Bool
noncomputable def read (atCol : W → ℕ) (reply : W → W) := RationalWordInputsFP.readAt (fun z => 1+3*atCol z) reply
theorem read_fp {atCol : W → ℕ} {reply : W → W} (ha : UnaryFn atCol) (hr : reply ∈ FP) : read atCol reply ∈ FP :=
  RationalWordInputsFP.readAt_fp ((UnaryFn.const 1).add ((UnaryFn.const 3).mul ha)) hr
theorem read_correct {c d : ℕ} (x : Fin c → ℚ) (y : Fin d → ℚ) (j : Fin c)
    (atCol : W → ℕ) (reply : W → W) (z : W) (hi : atCol z=j.val)
    (hr : reply z=chunk (encodeCertificate (.optimal x y))) : read atCol reply z=rat (x j) := by
  rw [encodeOptimalCertificate_flat] at hr
  let u := flatOptimalPayload x y
  apply RationalWordInputsFP.readAt_agrees z (0::encodeVector u) (x j) (1+3*j.val) hr (by rw [hi])
  · simp only [List.length_cons,Lax109476Proofs.WordDecoding.encodeVector_length]
    omega
  · rw [Nat.add_comm 1 _,List.drop_succ_cons]
    simpa [u,flatOptimalPayload] using FixedBlockWordSlices.vector_slice u (j.castAdd d)
theorem emit_vector (count : W → ℕ) (entry : W → W) (z : W) {d : ℕ} (x : Fin d → ℚ) (hc : count z=d)
    (h : ∀ i : Fin d, entry (child z i)=rat (x i)) : emit count entry z=chunk (encodeVector x) := by
  have gather (xs : List ℚ) : xs.flatMap rat=chunk (xs.flatMap encodeRational) := by
    induction xs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.flatMap_cons,ih]
      simp [rat,block,chunk,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]
  change _=chunk ((List.ofFn x).flatMap encodeRational)
  rw [← gather,emit,hc,List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hd : i<d := by simpa using hi
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact h ⟨i,hd⟩
end FairDivision.Optimization.OptimalPrimalWordFP
