import ArithmeticPrograms.LinearProgramming.LaxOptimalPayloadRamReader
import Lax109476Proofs.RamInput

/-!
# Optimal-certificate reader with an explicit outcome-tag guard

Lax's canonical optimal reader consumes the tag but does not branch on it,
which is sufficient for its canonical theorem.  A total FE framed parser
must suppress nonoptimal outcomes, so this fixed command checks zero before
entering the rational payload loop.  The canonical branch below reuses the
same imported vector reader and bound.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxGuardedOptimalTagReader

open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def guardedOptimalTagAndVector (a : String) : Com :=
  .seq (Lax109476Proofs.RamInput.safeRead "certificate.tag")
    (.ite (.eq (.var "certificate.tag") (.lit 0))
      (Lax109476Proofs.RamReadArray.readLoop a)
      (.assign "input.valid" (.lit 0)))

theorem guardedOptimalTagAndVector_spec {N : ℕ}
    (B M : ℕ) (a : String) (z : Fin N → ℚ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hN : N < B)
    (hInput : (0 :: encodeVector z).length < B)
    (hwords : ∀ u ∈ encodeVector z, u ≤ M) :
    Spec B
      (fun σ => Represents a (List.replicate N 0) σ ∧
        σ.inp = 0 :: encodeVector z ∧
        σ.vars "input.remaining" = (0 :: encodeVector z).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧ σ.vars "vec.n" = N)
      (guardedOptimalTagAndVector a)
      (fun _ τ => Represents a (List.ofFn z) τ ∧
        τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = N)
      ((36 * M.size + 82) * N + 30) := by
  have hPayload : (encodeVector z).length < B := by
    simp only [List.length_cons] at hInput
    omega
  intro σ hσ
  rcases hσ with ⟨hrep, hinp, hremaining, hvalid, hbounded, hvecn⟩
  obtain ⟨σ₁, hrun₁, htag, hinp₁, hremaining₁, hvalid₁⟩ :=
    Lax109476Proofs.RamInput.safeRead_spec
      B "certificate.tag" (0 :: encodeVector z) 1
      (by omega) hInput (by omega) (by decide) (by decide)
      σ ⟨hinp, hremaining, hvalid, hbounded⟩
  have harr : σ₁.arrs = σ.arrs := by
    funext b
    exact hrun₁.frame_arr b (by simp [Lax109476Proofs.RamInput.safeRead, Com.warrs])
  have hrep₁ : Represents a (List.replicate N 0) σ₁ := by
    simpa only [Represents, harr] using hrep
  have hvecn₁ : σ₁.vars "vec.n" = N :=
    (hrun₁.frame_var "vec.n" (by decide)).trans hvecn
  have hinp₁' : σ₁.inp = encodeVector z := by simpa using hinp₁
  have hremaining₁' : σ₁.vars "input.remaining" = (encodeVector z).length := by
    simpa using hremaining₁
  have hvalid₁' : σ₁.vars "input.valid" = 1 := by simpa using hvalid₁
  obtain ⟨τ, hrun₂, hresult⟩ :=
    readCanonicalRationalVector_spec B M a z hB hMB hM hN
      hPayload hwords σ₁
      ⟨hrep₁, hinp₁', hremaining₁', hvalid₁',
        hrun₁.inpBounded hbounded, hvecn₁⟩
  have hTagZero : σ₁.vars "certificate.tag" = 0 := by simpa using htag
  have hb :
      (Cond.eq (.var "certificate.tag") (.lit 0)).evalB B σ₁ =
        some true := by
    simpa [hTagZero] using evalB_condEq
      (evalB_var (B := B) (σ := σ₁) (x := "certificate.tag")
        (by rw [hTagZero]; omega))
      (evalB_lit (by omega : 0 < B))
  have hrun := hrun₁.seq
    (Run.ite_true (d := Com.assign "input.valid" (.lit 0)) hb hrun₂)
  exact ⟨τ, hrun.mono
    (by simp only [Cond.size, Expr.size]; omega), hresult⟩

end FairDivision.Optimization.LaxGuardedOptimalTagReader
