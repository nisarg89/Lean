import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadScalarsRAM
import ArithmeticPrograms.LinearProgramming.LaxReadSingletonRaw

/-!
# Total three-scalar FE reader on arbitrary rational words

Each of rho, M₀, and lambda consumes three physical words or marks a
failure. The fixed command continues through all three fields, so its
suffix and validity flag are explicit even when a triple is malformed.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawScalarsTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamReadArray
open FairDivision.Optimization

private def scalarCost (M : ℕ) : ℕ :=
  (36 * M.size + 115) + 28

private def afterRho (xs : List ℕ) : List ℕ := xs.drop 3
private def afterM0 (xs : List ℕ) : List ℕ := (afterRho xs).drop 3
private def afterLam (xs : List ℕ) : List ℕ := (afterM0 xs).drop 3

private def flagRho (xs : List ℕ) (v : ℕ) : ℕ := flag xs v 1
private def flagM0 (xs : List ℕ) (v : ℕ) : ℕ :=
  flag (afterRho xs) (flagRho xs v) 1
private def flagLam (xs : List ℕ) (v : ℕ) : ℕ :=
  flag (afterM0 xs) (flagM0 xs v) 1

theorem readScalars_raw_total_spec
    (B M n m v : ℕ) (xs : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hxB : xs.length < B) (hv : v ≤ 1)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.rho.s").length = 1 ∧
        (σ.arrs "fe.rho.n").length = 1 ∧
        (σ.arrs "fe.rho.d").length = 1 ∧
        (σ.arrs "fe.M0.s").length = 1 ∧
        (σ.arrs "fe.M0.n").length = 1 ∧
        (σ.arrs "fe.M0.d").length = 1 ∧
        (σ.arrs "fe.lam.s").length = 1 ∧
        (σ.arrs "fe.lam.n").length = 1 ∧
        (σ.arrs "fe.lam.d").length = 1 ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      SpernerQPPaddedKKTReadScalarsRAM.readScalars
      (fun _ τ =>
        τ.inp = afterLam xs ∧
        τ.vars "input.remaining" = (afterLam xs).length ∧
        τ.vars "input.valid" = flagLam xs v ∧
        τ.InpBounded B ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      (3 * scalarCost M) := by
  rintro σ ⟨hρs, hρn, hρd,
    hM₀s, hM₀n, hM₀d, hlams, hlamn, hlamd,
    hin, hrem, hvalid, hbound, hfeN, hfeM⟩
  have hframe (a b : String)
      {τ υ : Env} {K : ℕ} (hr : Run B
        (LaxReadSingletonWithInit.readSingletonWithInit a) τ υ K)
      (h : (τ.arrs b).length = 1)
      (hb : b ∉
        (LaxReadSingletonWithInit.readSingletonWithInit a).warrs) :
      (υ.arrs b).length = 1 := by
    rw [hr.frame_arr b hb]
    exact h
  obtain ⟨τ₁, hr₁, _, hin₁, hrem₁,
      hvalid₁, hbound₁, _, _⟩ :=
    (LaxReadSingletonRaw.readSingletonWithInit_raw_spec
      B M "fe.rho" xs v h2 hMB hM hxB hv hwords
      (by decide))
      σ ⟨hρs, hρn, hρd, hin, hrem, hvalid, hbound⟩
  have hafterRhoB : (afterRho xs).length < B := by
    simp [afterRho, List.length_drop]
    omega
  have hafterRhoWords : ∀ z ∈ afterRho xs, z ≤ M := by
    intro z hz
    exact hwords z (List.mem_of_mem_drop hz)
  have hflagRhoBound : flagRho xs v ≤ 1 :=
    flag_le_one xs v 1 hv
  obtain ⟨τ₂, hr₂, _, hin₂, hrem₂,
      hvalid₂, hbound₂, _, _⟩ :=
    (LaxReadSingletonRaw.readSingletonWithInit_raw_spec
      B M "fe.M0" (afterRho xs) (flagRho xs v)
      h2 hMB hM hafterRhoB hflagRhoBound
      hafterRhoWords (by decide))
      τ₁ ⟨hframe _ _ hr₁ hM₀s (by decide),
        hframe _ _ hr₁ hM₀n (by decide),
        hframe _ _ hr₁ hM₀d (by decide),
        by simpa [afterRho] using hin₁,
        by simpa [afterRho] using hrem₁,
        by simpa [flagRho] using hvalid₁,
        hbound₁⟩
  have hafterM0B : (afterM0 xs).length < B := by
    simp [afterM0, afterRho, List.length_drop]
    omega
  have hafterM0Words : ∀ z ∈ afterM0 xs, z ≤ M := by
    intro z hz
    exact hafterRhoWords z (List.mem_of_mem_drop hz)
  have hflagM0Bound : flagM0 xs v ≤ 1 :=
    flag_le_one (afterRho xs) (flagRho xs v) 1 hflagRhoBound
  obtain ⟨τ₃, hr₃, _, hin₃, hrem₃,
      hvalid₃, hbound₃, _, _⟩ :=
    (LaxReadSingletonRaw.readSingletonWithInit_raw_spec
      B M "fe.lam" (afterM0 xs) (flagM0 xs v)
      h2 hMB hM hafterM0B hflagM0Bound
      hafterM0Words (by decide))
      τ₂ ⟨hframe _ _ hr₂ (hframe _ _ hr₁ hlams (by decide))
          (by decide),
        hframe _ _ hr₂ (hframe _ _ hr₁ hlamn (by decide))
          (by decide),
        hframe _ _ hr₂ (hframe _ _ hr₁ hlamd (by decide))
          (by decide),
        by simpa [afterM0, afterRho] using hin₂,
        by simpa [afterM0, afterRho] using hrem₂,
        by simpa [flagM0, flagRho] using hvalid₂,
        hbound₂⟩
  have hrun := (hr₁.seq hr₂).seq hr₃
  refine ⟨τ₃, ?_, ?_, ?_, ?_, hbound₃, ?_, ?_⟩
  · simpa only [SpernerQPPaddedKKTReadScalarsRAM.readScalars,
      SpernerQPPaddedKKTReadRhoM0RAM.readRhoM0,
      scalarCost] using
        hrun.mono (K' := 3 * scalarCost M) (by
          dsimp only [scalarCost]
          omega)
  · simpa [afterLam, afterM0, afterRho,
      List.drop_drop] using hin₃
  · simpa [afterLam, afterM0, afterRho,
      List.drop_drop] using hrem₃
  · simpa [flagLam, flagM0, flagRho] using hvalid₃
  · exact (hrun.frame_var "fe.n" (by decide)).trans hfeN
  · exact (hrun.frame_var "fe.m" (by decide)).trans hfeM

end FairDivision.FE.SpernerQPPaddedKKTRawScalarsTotalRAM
