import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceSolver
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTGapSolver
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTExistence

/-! Two canonical calls to the exact rational LP solver recover the manuscript's
real regularized price vector, with no quadratic optimizer among the inputs. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.FoldedSelectedPrices
open FairDivision.Optimization
open Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding
open Lax109476Proofs.RationalArithmeticBounds Lax109476Proofs.RamUniformSolver

theorem two_calls {n m H : ℕ} (v : Fin n → Fin m → ℚ) (rho lam V : ℚ) (w : Fin n → ℚ)
    (hV : 0 ≤ V) (hlam : 0 < lam) (hweighted : ∀ i g, |spernerRationalWeight n rho w i * v i g| ≤ V)
    (hn : n ≤ H) (hm : m ≤ H) (hv : ∀ i g, Height (v i g) H) (hrho : Height rho H)
    (hM : Height (4*V+1) H) (hlamH : Height lam H) (hw : ∀ i, Height (w i) H) :
    let M := 4*V+1
    let k := FoldedPricePrecision.depth n m H
    let P := FoldedPriceProgram.program k v (spernerRationalWeight n rho w) M lam
    ∃ a : FoldedPriceProgram.Vector n m k, ∃ d : Fin (FoldedPriceProgram.constraints n m k) → ℚ,
      solve (encodeProgram P) = encodeCertificate (.optimal a d) ∧
      let mask := spernerQPPaddedDetectedMask v rho M w (FoldedPriceProgram.unpack M a).original
        (spernerQPKKTSelectedFullCoordinateDenCap n m H) (4*H^6)
      let Q := spernerQPPaddedKKTProgram v rho M lam w mask
      ∃ z : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ, ∃ dual : Fin (spernerQPPaddedKKTRowCount n m) → ℚ,
        solve (encodeProgram Q) = encodeCertificate (.optimal z dual) ∧
        IsValidCertificate Q (.optimal z dual) ∧
        ∃ y : SpernerRationalQPPoint n m, Nonempty (SpernerRationalQPKKT v rho M lam w y) ∧
          (∀ col : SpernerQPVar n m, spernerQPVarValue y col =
            z ((spernerQPPaddedKKTSplitFinEquiv n m) (.inl (.inl col))) -
            z ((spernerQPPaddedKKTSplitFinEquiv n m) (.inr (.inl col)))) ∧
          ∀ u : SpernerRationalQPPoint n m, SpernerRationalQPKKT v rho M lam w u →
            ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) =
              ((fun i => (u.xi i : ℝ)), fun g => (u.price g : ℝ)) := by
  classical
  let M := 4*V+1
  let weight := spernerRationalWeight n rho w
  have hMp : 0 < M := by dsimp [M]; linarith
  have hH : 1 ≤ H := by have := rho.den_pos; have := hrho.2; omega
  have hMH : M ≤ H := (le_abs_self M).trans (spernerQP_abs_le_height _ H hM)
  obtain ⟨a, d, hfirst, ha, hgap⟩ := FoldedPriceSolver.first_call v weight hH hV hMH hlam hweighted
  let x := (FoldedPriceProgram.unpack M a).original
  obtain ⟨⟨y₀, cert₀⟩⟩ := exists_spernerRationalQPKKT_at_manuscript_radius v rho lam w V hV hlam.le hweighted
  let selected : DualPoint n m := ((fun i => (y₀.xi i : ℝ)), fun g => (y₀.price g : ℝ))
  have hopt₀ := cert₀.optimal_rational v rho M lam w y₀ hlam.le
  have hfeas := spernerRationalQPFeasible_realDual v weight M y₀ hopt₀.1
  have hopt := cert₀.optimal_real v rho M lam w y₀ hMp.le hlam
  let R := FiniteKKTRow (SpernerQPVar n m) (SpernerQPRow n m) cert₀.active
  let S := FiniteKKTColumn (SpernerQPVar n m) (SpernerQPRow n m) cert₀.active
  obtain ⟨y,cert,_,hcoord⟩ := exists_selected_spernerQPKKT_full_coordinate_den_cap
    v rho M lam w y₀ cert₀ (Fintype.equivFin R).symm (Fintype.equivFin S).symm
    H hn hm hv hrho hM hlamH hw hMp.le hlam selected hfeas hopt
  let D := spernerQPKKTSelectedFullCoordinateDenCap n m H
  let C := 4*H^6
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
  have hC : 1 ≤ C := by dsimp [C]; have : 0 < H^6 := pow_pos (by omega) _; omega
  have heta := spernerQPActiveResolutionEta_spec D C hD hC
  have hrhs (row : SpernerQPRow n m) :=
    spernerQPRhs_den_le_concrete_height v rho M lam w H hn hm hv hrho hM hlamH hw row
  have hy := (cert.optimal_rational v rho M lam w y hlam.le).1
  obtain ⟨z, dual, hsecond, hvalid, out, hcert, hout, hvar⟩ :=
    spernerQPPaddedKKTLaxSolver_selected_of_objective_gap v rho M lam w y x cert hMp.le hlam D C hD hC
      hcoord hrhs (spernerQPSelectedActiveResolutionEta n m H) heta.1 heta.2 ha (hgap y hy) selected hfeas hopt
  refine ⟨a, d, hfirst, z, dual, hsecond, hvalid, out, ⟨hcert⟩, hvar, ?_⟩
  intro u hu
  exact hout.trans (hu.eq_selected_real v rho M lam w u hMp.le hlam selected hfeas hopt).symm

end FairDivision.FE.MixedManna.FoldedSelectedPrices
