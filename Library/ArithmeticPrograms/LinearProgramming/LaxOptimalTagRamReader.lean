import ArithmeticPrograms.LinearProgramming.LaxOptimalPayloadRamReader
import Lax109476Proofs.RamInput

/-!
# Costed optimal-outcome tag and rational payload reader

This command consumes the literal optimal tag and then parses a canonical
rational vector into a represented array. It is the machine-side input
counterpart of Lax's encoded optimal certificate. A separate pure shape lemma
identifies the vector with the primal and dual blocks.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def readOptimalTagAndVector (a : String) : Com :=
  .seq (Lax109476Proofs.RamInput.safeRead "certificate.tag")
    (Lax109476Proofs.RamReadArray.readLoop a)

theorem readOptimalTagAndVector_spec {N : ℕ}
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
      (readOptimalTagAndVector a)
      (fun _ τ => Represents a (List.ofFn z) τ ∧
        τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = N)
      ((36 * M.size + 82) * N + 15) := by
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
  exact ⟨τ, (hrun₁.seq hrun₂).mono (by omega), hresult⟩

end FairDivision.Optimization
