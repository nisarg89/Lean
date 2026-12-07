import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedSelectedPrices
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTParseSelectedWords
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPSelectedPointWord

/-! End-to-end selected-price word output of the folded and padded LP solves. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.FoldedSelectedWords
open FairDivision.Optimization
open Lax109476.RationalCertificates Lax109476.RationalEncoding
open Lax109476Proofs.RationalArithmeticBounds Lax109476Proofs.RamUniformSolver

def query {n m H : ℕ} (v : Fin n → Fin m → ℚ) (rho lam V : ℚ) (w : Fin n → ℚ)
    (x : FoldedPriceProgram.Vector n m (FoldedPricePrecision.depth n m H)) : SpernerQPPaddedKKTQuery :=
  { n := n, m := m, v := v, rho := rho, M₀ := 4*V+1, lam := lam, w := w,
    x := (FoldedPriceProgram.unpack (4*V+1) x).original,
    D := spernerQPKKTSelectedFullCoordinateDenCap n m H, C := 4*H^6 }

noncomputable def output {n m : ℕ} (H : ℕ) (v : Fin n → Fin m → ℚ)
    (rho lam V : ℚ) (w : Fin n → ℚ) : List ℕ :=
  let P := FoldedPriceProgram.program (FoldedPricePrecision.depth n m H) v
    (spernerRationalWeight n rho w) (4*V+1) lam
  match SpernerRecordedSlotLPEdgeZeroing.solveCertificate solve P with
  | some (.optimal a _) =>
    let q := query (H := H) v rho lam V w a
    match q.parseSelected (spernerQPPaddedKKTRecoverWords q.encode) with
    | some (xi,p) => encodeVector xi ++ encodeVector p
    | none => []
  | _ => []

theorem output_exact {n m H : ℕ} (v : Fin n → Fin m → ℚ) (rho lam V : ℚ) (w : Fin n → ℚ)
    (hV : 0 ≤ V) (hlam : 0 < lam) (hweighted : ∀ i g, |spernerRationalWeight n rho w i * v i g| ≤ V)
    (hn : n ≤ H) (hm : m ≤ H) (hv : ∀ i g, Height (v i g) H) (hrho : Height rho H)
    (hM : Height (4*V+1) H) (hlamH : Height lam H) (hw : ∀ i, Height (w i) H) :
    let M := 4*V+1
    let box := dualFeasibleBox (fun i g => (v i g : ℝ)) (fun i => (spernerRationalWeight n rho w i : ℝ)) (M : ℝ)
    ∃ y : SpernerRationalQPPoint n m, Nonempty (SpernerRationalQPKKT v rho M lam w y) ∧
      output H v rho lam V w = encodeVector y.xi ++ encodeVector y.price ∧
      decodeSpernerQPSelectedPointWords n m (output H v rho lam V w) = some y ∧
      ∀ z ∈ box, (∀ s ∈ box, regularizedDualObjective (lam : ℝ) z ≤ regularizedDualObjective (lam : ℝ) s) →
        ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) = z := by
  let M := 4*V+1
  have hMn : 0 ≤ M := by dsimp [M]; linarith
  obtain ⟨a,d,hfirst,z,dual,hsecond,_,y,⟨cert⟩,hcoords,_⟩ :=
    FoldedSelectedPrices.two_calls v rho lam V w hV hlam hweighted hn hm hv hrho hM hlamH hw
  let q := query (H := H) v rho lam V w a
  have hread : q.parseSelected (spernerQPPaddedKKTRecoverWords q.encode) = some (y.xi,y.price) := by
    have hxi : (fun i => spernerQPPaddedKKTSplitVar z (.xi i)) = y.xi := funext fun i => (hcoords (.xi i)).symm
    have hp : (fun g => spernerQPPaddedKKTSplitVar z (.price g)) = y.price := funext fun g => (hcoords (.price g)).symm
    simp [spernerQPPaddedKKTRecoverWords, spernerQPPaddedKKTPrepareWords_encode,
      SpernerQPPaddedKKTQuery.programWords, SpernerQPPaddedKKTQuery.parseSelected,
      q, query, hsecond, LaxCertificateDecoder.readCertificate_encode, hxi, hp]
  have hout : output H v rho lam V w = encodeVector y.xi ++ encodeVector y.price := by
    simp only [output, SpernerRecordedSlotLPEdgeZeroing.solveCertificate, hfirst,
      LaxCertificateDecoder.readCertificate_encode]
    change (match q.parseSelected (spernerQPPaddedKKTRecoverWords q.encode) with
      | some (xi,p) => encodeVector xi ++ encodeVector p
      | none => []) = _
    rw [hread]
    rfl
  refine ⟨y, ⟨cert⟩, hout, ?_, ?_⟩
  · rw [hout, decodeSpernerQPSelectedPointWords_encode,
      spernerQPCanonicalSelectedPoint_eq_optimum v _ M lam hMn y (cert.optimal_rational v rho M lam w y hlam.le)]
  · exact fun z hz hopt => cert.eq_selected_real v rho M lam w y hMn hlam z hz hopt

end FairDivision.FE.MixedManna.FoldedSelectedWords
