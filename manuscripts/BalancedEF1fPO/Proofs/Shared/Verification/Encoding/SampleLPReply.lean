import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SampleAllocation
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder
import Lax109476Proofs.RamUniformSolver

/-! Explicit row order, complete LP request, and parsing the actual returned primal. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SampleLPReply
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open FairDivision.Optimization.LaxCertificateDecoder

def qRows (n m : ℕ) := n*m+((m+m)+(n+n))
def numRows (n m : ℕ) := qRows n m + (qRows n m + n*n)

def qCode (n m : ℕ) : QuotaRow n m ≃ Fin (qRows n m) :=
  (Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def rowCode (n m : ℕ) : EFRow n m ≃ Fin (numRows n m) :=
  (Equiv.sumCongr (qCode n m) ((Equiv.sumCongr (qCode n m) finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def program {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ) : Program ℚ (numRows n m) (n*m) where
  A i j := faceCoeff v (sampleMask v w ξ) ((rowCode n m).symm i) (finProdFinEquiv.symm j)
  b i := faceRight lo hi (sampleMask v w ξ) ((rowCode n m).symm i)
  c _ := 0

theorem feasible {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ) (x : Fin n → Fin m → ℝ) :
    PrimalFeasible (Lax109476.RationalCertificates.toReal (program lo hi v w ξ)) (flat x) ↔
      PrimalFeasible (Lax109476.RationalCertificates.toReal (faceProgram lo hi v (sampleMask v w ξ))) (flat x) := by
  let e := Fintype.equivFin (EFRow n m)
  let p := program lo hi v w ξ
  let p' := faceProgram lo hi v (sampleMask v w ξ)
  have same (r : EFRow n m) :
      (rowValue (Lax109476.RationalCertificates.toReal p) (flat x) (rowCode n m r) ≤
        (p.b (rowCode n m r):ℝ)) ↔
      (rowValue (Lax109476.RationalCertificates.toReal p') (flat x) (e r) ≤ (p'.b (e r):ℝ)) := by
    simp only [rowValue,p,p',Lax109476.RationalCertificates.toReal,program,faceProgram,e,Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hpos,hr⟩
    refine ⟨hpos,fun i => ?_⟩
    change rowValue (Lax109476.RationalCertificates.toReal p') (flat x) i ≤ (p'.b i:ℝ)
    simpa only [Equiv.apply_symm_apply] using (same (e.symm i)).mp (hr _)
  · rintro ⟨hpos,hr⟩
    refine ⟨hpos,fun i => ?_⟩
    change rowValue (Lax109476.RationalCertificates.toReal p) (flat x) i ≤ (p.b i:ℝ)
    simpa only [Equiv.apply_symm_apply] using (same ((rowCode n m).symm i)).mpr (hr _)

noncomputable def reply {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ) :
    Option (Fin n → Fin m → ℚ) :=
  match readCertificate (numRows n m) (n*m) (Lax109476Proofs.RamUniformSolver.solve (encodeProgram (program lo hi v w ξ))) with
  | some (.optimal z _) => some (fun i g => z (finProdFinEquiv (i,g)))
  | _ => none

theorem correct {n m : ℕ} (hn : 0 < n) (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ)
    (hw : ∀ i, 0 < w i) :
    (∀ x, reply lo hi v w ξ = some x → DivisibleSolution lo hi (Interval.toReal v) (Interval.toReal x)) ∧
    ((∃ x, FractionalFeasible lo hi x ∧ FaceSupport lo hi (Interval.toReal v) x (fun i => (w i:ℝ))
      (fun i => (ξ i:ℝ)) ∧ IsDivisibleEF (Interval.toReal v) x) → ∃ x, reply lo hi v w ξ = some x) := by
  let P := program lo hi v w ξ
  have hb : IsBoundedAbove (Lax109476.RationalCertificates.toReal P) := by
    refine ⟨0,fun z _ => ?_⟩
    simp [primalValue,P,program,Lax109476.RationalCertificates.toReal]
  obtain ⟨cert,words,valid⟩ := Lax109476Proofs.RamUniformSolver.correct _ _ P
  have ok := Lax109476Proofs.Certificates.certificate_soundness _ _ P cert valid
  cases cert with
  | optimal z dual =>
    let a := fun (i : Fin n) (g : Fin m) => z (finProdFinEquiv (i,g))
    have hr : reply lo hi v w ξ = some a := by
      change (match readCertificate (numRows n m) (n*m) (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)) with | some (.optimal q _) => some (fun (i : Fin n) (g : Fin m) => q (finProdFinEquiv (i,g))) | _ => none) = some a
      rw [words,readCertificate_encode]
    have hflat : flat (Interval.toReal a) = realVector z := by
      funext j
      dsimp [flat,Interval.toReal,a,realVector]
      exact congrArg (fun i => (z i:ℝ)) (finProdFinEquiv.apply_symm_apply j)
    have hap : PrimalFeasible (Lax109476.RationalCertificates.toReal P) (flat (Interval.toReal a)) := hflat.symm ▸ ok.1
    have hs := sample_sound hn lo hi v w ξ hw a ((feasible lo hi v w ξ (Interval.toReal a)).mp hap)
    exact ⟨fun x hx => (Option.some.inj (hr.symm.trans hx)) ▸ hs, fun _ => ⟨a,hr⟩⟩
  | infeasible dual =>
    have hr : reply lo hi v w ξ = none := by
      change (match readCertificate (numRows n m) (n*m) (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)) with | some (.optimal q _) => some (fun (i : Fin n) (g : Fin m) => q (finProdFinEquiv (i,g))) | _ => none) = none
      rw [words,readCertificate_encode]
    refine ⟨fun x hx => False.elim (by simp [hr] at hx),?_⟩
    rintro ⟨x,hx⟩
    exact False.elim (ok ⟨flat x,(feasible lo hi v w ξ x).mpr ((sample_feasible lo hi v w ξ x).mpr hx)⟩)
  | unbounded z d => exact False.elim (ok.2 hb)

end FairDivision.FE.MixedManna.Interval.SampleLPReply
