import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadPricePositiveRAM
import ArithmeticPrograms.LinearProgramming.LaxReadVectorRawFrame

/-!
# FE price and positive-potential vectors on arbitrary valid words

The price read uses the retained item count and the positive-potential read
uses the retained agent count.  Successful raw decodes determine the suffix
and preserve the first represented vector.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawPricePositiveRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadArray
open Lax109476Proofs.RamReadBody
open FairDivision.Optimization

theorem readPricePositive_raw_valid_spec {n m : ℕ}
    (B M : ℕ) (xs middle rest : List ℕ)
    (price : Fin m → ℚ) (positiveXi : Fin n → ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B)
    (hxB : xs.length < B) (hwords : ∀ z ∈ xs, z ≤ M)
    (hPrice : Lax109476Proofs.WordDecoding.readVector m xs =
      some (price, middle))
    (hPositive : Lax109476Proofs.WordDecoding.readVector n middle =
      some (positiveXi, rest)) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.price.s").length = m ∧
        (σ.arrs "fe.price.n").length = m ∧
        (σ.arrs "fe.price.d").length = m ∧
        (σ.arrs "fe.positiveXi.s").length = n ∧
        (σ.arrs "fe.positiveXi.n").length = n ∧
        (σ.arrs "fe.positiveXi.d").length = n ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      SpernerQPPaddedKKTReadPricePositiveRAM.readPricePositive
      (fun _ τ =>
        Represents "fe.price" (List.ofFn price) τ ∧
        Represents "fe.positiveXi" (List.ofFn positiveXi) τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      ((36 * M.size + 115) * (m + n) + 52) := by
  intro σ hσ
  rcases hσ with ⟨hps, hpn, hpd, hxs, hxn,
    hxd, hin, hrem, hvalid, hbound, hfeN, hfeM⟩
  obtain ⟨τ, hr₁, hPriceτ, hinτ, hremτ,
      hvalidτ, hboundτ, _, hfeMτ⟩ :=
    (LaxReadVectorFromRegisterRaw.readVectorFromRegister_valid_spec
      B M "fe.price" "fe.m" xs middle price h2 hMB hM
      hmB hxB hwords hPrice (by decide) (by decide))
      σ ⟨hps, hpn, hpd, hin, hrem, hvalid,
        hbound, hfeM⟩
  have hfeNτ : τ.vars "fe.n" = n :=
    (hr₁.frame_var "fe.n" (by decide)).trans hfeN
  have hxsτ : (τ.arrs "fe.positiveXi.s").length = n := by
    rw [hr₁.frame_arr "fe.positiveXi.s" (by decide)]
    exact hxs
  have hxnτ : (τ.arrs "fe.positiveXi.n").length = n := by
    rw [hr₁.frame_arr "fe.positiveXi.n" (by decide)]
    exact hxn
  have hxdτ : (τ.arrs "fe.positiveXi.d").length = n := by
    rw [hr₁.frame_arr "fe.positiveXi.d" (by decide)]
    exact hxd
  have hmiddle : middle = xs.drop (3 * m) :=
    (readVector_correct m xs price middle hPrice).2.2.symm
  have hmiddleB : middle.length < B := by
    rw [hmiddle]
    simp only [List.length_drop]
    omega
  have hmiddleWords : ∀ z ∈ middle, z ≤ M := by
    intro z hz
    rw [hmiddle] at hz
    exact hwords z (List.mem_of_mem_drop hz)
  let priorName : Fin 1 → String := fun _ => "fe.price"
  let priorValue : Fin 1 → List ℚ := fun _ => List.ofFn price
  have hfieldFrame : ∀ f ∈ ["fe.n", "fe.m"],
      f ∉ (LaxReadVectorFromRegister.readVectorFromRegister
        "fe.positiveXi" "fe.n").wvars := by
    intro f hf
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have harrayFrame : ∀ j : Fin 1, ∀ s ∈ [".s", ".n", ".d"],
      priorName j ++ s ∉
        (LaxReadVectorFromRegister.readVectorFromRegister
          "fe.positiveXi" "fe.n").warrs := by
    intro j s hs
    fin_cases j
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  obtain ⟨υ, hr₂, hPositiveυ, hinυ, hremυ,
      hvalidυ, hboundυ, _, hfieldsυ, hpriorυ⟩ :=
    (LaxReadVectorRawFrame.readVectorFromRegister_valid_spec_frame
      (k := 1) B M "fe.positiveXi" "fe.n"
      middle rest positiveXi ["fe.n", "fe.m"]
      priorName priorValue h2 hMB hM hnB
      hmiddleB hmiddleWords hPositive (by decide) (by decide)
      hfieldFrame harrayFrame)
      τ ⟨hxsτ, hxnτ, hxdτ, hinτ, hremτ,
        hvalidτ, hboundτ, hfeNτ,
        by intro j; fin_cases j; exact hPriceτ⟩
  refine ⟨υ, ?_, ?_, hPositiveυ, hinυ, hremυ,
    hvalidυ, hboundυ, ?_, ?_⟩
  · simpa only [SpernerQPPaddedKKTReadPricePositiveRAM.readPricePositive]
      using (hr₁.seq hr₂).mono
        (by simp only [Nat.mul_add]; omega)
  · simpa [priorName, priorValue] using hpriorυ 0
  · exact (hfieldsυ "fe.n" (by simp)).trans hfeNτ
  · exact (hfieldsυ "fe.m" (by simp)).trans hfeMτ

end FairDivision.FE.SpernerQPPaddedKKTRawPricePositiveRAM
