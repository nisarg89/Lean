import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadWXiRAM
import ArithmeticPrograms.LinearProgramming.LaxReadVectorRawFrame

/-!
# FE weight and approximate-potential vectors on arbitrary valid words

Both vectors have the retained agent dimension.  Successful pure raw vector
parses determine the intermediate suffix, while the second fixed RAM read
preserves the first represented array and header dimensions.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawWXiRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadArray
open Lax109476Proofs.RamReadBody
open FairDivision.Optimization

theorem readWXi_raw_valid_spec {n : ℕ}
    (B M m : ℕ) (xs middle rest : List ℕ)
    (w xi : Fin n → ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B)
    (hxB : xs.length < B) (hwords : ∀ z ∈ xs, z ≤ M)
    (hW : Lax109476Proofs.WordDecoding.readVector n xs =
      some (w, middle))
    (hXi : Lax109476Proofs.WordDecoding.readVector n middle =
      some (xi, rest)) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.w.s").length = n ∧
        (σ.arrs "fe.w.n").length = n ∧
        (σ.arrs "fe.w.d").length = n ∧
        (σ.arrs "fe.xi.s").length = n ∧
        (σ.arrs "fe.xi.n").length = n ∧
        (σ.arrs "fe.xi.d").length = n ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      SpernerQPPaddedKKTReadWXiRAM.readWXi
      (fun _ τ =>
        Represents "fe.w" (List.ofFn w) τ ∧
        Represents "fe.xi" (List.ofFn xi) τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      (2 * ((36 * M.size + 115) * n + 26)) := by
  intro σ hσ
  rcases hσ with ⟨hws, hwn, hwd, hxis, hxin,
    hxid, hin, hrem, hvalid, hbound, hfeN, hfeM⟩
  obtain ⟨τ, hr₁, hWτ, hinτ, hremτ,
      hvalidτ, hboundτ, _, hfeNτ⟩ :=
    (LaxReadVectorFromRegisterRaw.readVectorFromRegister_valid_spec
      B M "fe.w" "fe.n" xs middle w h2 hMB hM
      hnB hxB hwords hW (by decide) (by decide))
      σ ⟨hws, hwn, hwd, hin, hrem, hvalid,
        hbound, hfeN⟩
  have hfeMτ : τ.vars "fe.m" = m :=
    (hr₁.frame_var "fe.m" (by decide)).trans hfeM
  have hxisτ : (τ.arrs "fe.xi.s").length = n := by
    rw [hr₁.frame_arr "fe.xi.s" (by decide)]
    exact hxis
  have hxinτ : (τ.arrs "fe.xi.n").length = n := by
    rw [hr₁.frame_arr "fe.xi.n" (by decide)]
    exact hxin
  have hxidτ : (τ.arrs "fe.xi.d").length = n := by
    rw [hr₁.frame_arr "fe.xi.d" (by decide)]
    exact hxid
  have hmiddle : middle = xs.drop (3 * n) :=
    (readVector_correct n xs w middle hW).2.2.symm
  have hmiddleB : middle.length < B := by
    rw [hmiddle]
    simp only [List.length_drop]
    omega
  have hmiddleWords : ∀ z ∈ middle, z ≤ M := by
    intro z hz
    rw [hmiddle] at hz
    exact hwords z (List.mem_of_mem_drop hz)
  let priorName : Fin 1 → String := fun _ => "fe.w"
  let priorValue : Fin 1 → List ℚ := fun _ => List.ofFn w
  have hfieldFrame : ∀ f ∈ ["fe.n", "fe.m"],
      f ∉ (LaxReadVectorFromRegister.readVectorFromRegister
        "fe.xi" "fe.n").wvars := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have harrayFrame : ∀ j : Fin 1, ∀ s ∈ [".s", ".n", ".d"],
      priorName j ++ s ∉
        (LaxReadVectorFromRegister.readVectorFromRegister
          "fe.xi" "fe.n").warrs := by
    intro j s hs
    fin_cases j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  obtain ⟨υ, hr₂, hXiυ, hinυ, hremυ,
      hvalidυ, hboundυ, _, hfieldsυ, hpriorυ⟩ :=
    (LaxReadVectorRawFrame.readVectorFromRegister_valid_spec_frame
      (k := 1) B M "fe.xi" "fe.n" middle rest xi
      ["fe.n", "fe.m"] priorName priorValue
      h2 hMB hM hnB hmiddleB hmiddleWords hXi
      (by decide) (by decide) hfieldFrame harrayFrame)
      τ ⟨hxisτ, hxinτ, hxidτ, hinτ, hremτ,
        hvalidτ, hboundτ, hfeNτ,
        by intro j; fin_cases j; exact hWτ⟩
  refine ⟨υ, ?_, ?_, hXiυ, hinυ, hremυ,
    hvalidυ, hboundυ, ?_, ?_⟩
  · simpa only [SpernerQPPaddedKKTReadWXiRAM.readWXi] using
      (hr₁.seq hr₂).mono (by omega)
  · simpa [priorName, priorValue] using hpriorυ 0
  · exact (hfieldsυ "fe.n" (by simp)).trans hfeNτ
  · exact (hfieldsυ "fe.m" (by simp)).trans hfeMτ

end FairDivision.FE.SpernerQPPaddedKKTRawWXiRAM
