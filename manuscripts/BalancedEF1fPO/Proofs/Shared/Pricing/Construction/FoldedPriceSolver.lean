import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPEdgeZeroing
import Lax109476Proofs.RamUniformSolver

/-! The ordinary encoded first LP, its genuine solver output and the strict
objective gap against every feasible competitor for the original QP. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.FoldedPriceSolver
open FairDivision.Optimization.FoldedSquare
open FoldedPriceProgram
open Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding
open SpernerRecordedSlotLPEdgeZeroing
open Lax109476Proofs.RamUniformSolver

theorem first_call {n m H : ℕ} (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    {V lam : ℚ} (hH : 1 ≤ H) (hV : 0 ≤ V) (hMH : 4*V+1 ≤ H) (hlam : 0 < lam)
    (hv : ∀ i g, |weight i * v i g| ≤ V) :
    let k := FoldedPricePrecision.depth n m H
    let P := program k v weight (4*V+1) lam
    ∃ x : Vector n m k, ∃ dual : Fin (constraints n m k) → ℚ,
      solve (encodeProgram P) = encodeCertificate (.optimal x dual) ∧
      SpernerRationalQPFeasible v weight (4*V+1) (unpack (4*V+1) x).original ∧
      ∀ y : SpernerRationalQPPoint n m, SpernerRationalQPFeasible v weight (4*V+1) y →
        spernerRationalQPObjective lam (unpack (4*V+1) x).original -
          spernerRationalQPObjective lam y < lam * (spernerQPSelectedActiveResolutionEta n m H)^2 := by
  let k := FoldedPricePrecision.depth n m H
  let M := 4*V+1
  let P := program k v weight M lam
  have hM : 0 < M := by dsimp [M]; linarith
  let y₀ := spernerQPInteriorPoint n m M
  have hy : SpernerRationalQPFeasible v weight M y₀ := spernerQPInteriorPoint_feasible v weight V hV hv
  choose tr htr hrow _ using fun i => exists_scaled (k := k) hM (hy.2.1 i)
  choose tp htp hprice _ using fun g => exists_scaled (k := k) hM (hy.2.2.1 g)
  let p : FoldedPriceObjective.Point n m k := ⟨y₀,tr,tp⟩
  have hp : FoldedPriceObjective.Feasible v weight M p :=
    ⟨hy, fun i => ⟨htr i, hrow i⟩, fun g => ⟨htp g, hprice g⟩⟩
  obtain ⟨a,ha⟩ := pack_feasible v weight p hp
  have hfeas : ∃ a, PrimalFeasible P a := ⟨a,
    (feasible_iff v weight hM.le lam a).mpr (ha ▸ hp)⟩
  let B : ℚ := max 1 M
  have hbound : ∃ b, ∀ z, PrimalFeasible P z → primalValue P z ≤ b := by
    refine ⟨∑ j, |P.c j| * B, ?_⟩
    intro z hz
    have hf := (feasible_iff v weight hM.le lam z).mp hz
    have caps (j : Fin (columnCount n m k)) : z j ≤ B := by
      refine Fin.addCases (fun a => ?_) (fun i => ((hf.1.2.2.2 i).2.1).trans (le_max_right _ _)) j
      obtain ⟨⟨s,q⟩,rfl⟩ := finProdFinEquiv.surjective a
      have htrace (s : FieldIndex n m) : Rows (trace z s) :=
        Fin.addCases (fun i => (hf.2.1 i).1) (fun g => (hf.2.2 g).1) s
      exact ((htrace s).1 q).2.trans (le_max_left _ _)
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul (le_abs_self _) (caps j) (hz.1 j) (abs_nonneg _)
  obtain ⟨x,dual,hread,hvalid⟩ := solveCertificate_optimal_of_rational_feasible_bounded
    solve correct P hfeas hbound
  have hopt : IsPrimalOptimal P x := optimalCertificate_maxBound P x dual hvalid
  obtain ⟨cert,hwords,_⟩ := correct _ _ P
  unfold solveCertificate at hread
  rw [hwords, FairDivision.Optimization.LaxCertificateDecoder.readCertificate_encode] at hread
  have heq := Option.some.inj hread
  refine ⟨x, dual, hwords.trans (congrArg encodeCertificate heq), ?_, ?_⟩
  · exact ((feasible_iff v weight hM.le lam x).mp hopt.1).1
  · intro y hy
    exact classifier_gap v weight hH hM hMH hlam hopt hy

end FairDivision.FE.MixedManna.FoldedPriceSolver
