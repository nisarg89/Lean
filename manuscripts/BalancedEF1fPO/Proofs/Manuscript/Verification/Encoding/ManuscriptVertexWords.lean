import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.ManuscriptSelectedPrices
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptScoreQuery
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LabelSource
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexPacket
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerRationalLabelKKTQuery

/-! Actual chosen prices and one exact score-maximizing owner packet at a manuscript vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.ManuscriptVertexWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open Lax109476.RationalEncoding
open FairDivision.FE.MixedManna.Interval

abbrev W := List Bool

def input {n m : ℕ} (V lam rho eps delta : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :=
  pair (FoldedQueryWords.input 0 (4 * V + 1) lam rho w v) (pair (rat eps) (rat delta))

def qp := pairFst
def agents (z : W) := FoldedNativeInput.agents (pairFst (qp z))
def items (z : W) := FoldedNativeInput.items (pairFst (qp z))
def quota (z : W) := items z / agents z
def eps (z : W) := pairFst (pairSnd z)
def delta (z : W) := pairSnd (pairSnd z)

noncomputable def rankFrame (z : W) :=
  let native := FoldedQueryWords.prepare (qp z)
  let base := pair (List.replicate (agents z) true)
    (pair (List.replicate (items z) true) (pair (List.replicate (quota z + 1) true)
      (pair (pair (eps z) (rat 0)) (pair (FoldedNativeInput.weights native) (FoldedNativeInput.values native)))))
  pair base (pair (List.replicate (quota z) true) (pair (rat 0) (pair (rat 0) (rat 0))))

noncomputable def rank (z : W) :=
  VertexPacket.ranked (rankFrame z) (ManuscriptSelectedPrices.prices (qp z))

noncomputable def observed (z : W) :=
  let r := rank z
  pair (pair r (VertexAllocationOracle.solve r)) (delta z)

noncomputable def owners (z : W) := VertexAllocationOracle.ownerBits (rank z)

attribute [local irreducible] ManuscriptSelectedPrices.prices VertexAllocationOracle.solve VertexAllocationOracle.ownerBits

theorem physical : observed ∈ FP ∧ owners ∈ FP := by
  have fst := Cobham.fstBlock_mem_FP
  have snd := Cobham.sndBlock_mem_FP
  have q : qp ∈ FP := fst
  have qpSource := mem_FP_comp q fst
  have n : UnaryFn agents := FoldedNativeInput.dimensions.1.comp qpSource
  have m : UnaryFn items := FoldedNativeInput.dimensions.2.1.comp qpSource
  have k : UnaryFn quota := m.div n
  have e : eps ∈ FP := mem_FP_comp snd fst
  have d : delta ∈ FP := mem_FP_comp snd snd
  have nw := mem_FP_comp q FoldedQueryWords.prepare_fp
  have hweight := mem_FP_comp nw FoldedNativeInput.coordinates.2.2.1
  have hvaluerows := mem_FP_comp nw FoldedNativeInput.coordinates.2.2.2
  have f : rankFrame ∈ FP :=
    mem_FP_pair (mem_FP_pair n.mem_FP (mem_FP_pair m.mem_FP
      (mem_FP_pair (k.add (UnaryFn.const 1)).mem_FP (mem_FP_pair (mem_FP_pair e (constFn_mem_FP _))
        (mem_FP_pair hweight hvaluerows)))))
      (mem_FP_pair k.mem_FP (constFn_mem_FP _))
  have pr : (fun z => ManuscriptSelectedPrices.prices (qp z)) ∈ FP :=
    mem_FP_comp (g := ManuscriptSelectedPrices.prices) q ManuscriptSelectedPrices.prices_fp
  have r : rank ∈ FP := VertexPacket.poly.2.2 f pr
  exact ⟨mem_FP_pair (mem_FP_pair r (mem_FP_comp (g := VertexAllocationOracle.solve) r VertexAllocationOracle.solve_fp)) d,
    mem_FP_comp (g := VertexAllocationOracle.ownerBits) r VertexAllocationOracle.owner_fp⟩


theorem exact {n m : ℕ} (hn : 0 < n) (V lam rho eps delta : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ)
    (hV : 0 ≤ V) (hLam : 0 < lam) (hEps : 0 ≤ eps)
    (weighted : ∀ i g, |spernerRationalWeight n rho w i * v i g| ≤ V) :
    let z := input V lam rho eps delta w v
    let a := spernerRationalWeight n rho w
    ∃ Q : SpernerRationalLabelQuery v rho eps lam (4 * V + 1) w,
      Nonempty (SpernerRationalQPKKT v rho (4 * V + 1) lam w Q.dual) ∧
      owners z = allocationBits Q.allocation.1 ∧ LabelSource.Spells (observed z) v Q.allocation.1 a delta := by
  let z := input V lam rho eps delta w v
  let a := spernerRationalWeight n rho w
  let l := m / n
  obtain ⟨y, cert, printed, _⟩ := ManuscriptSelectedPrices.prices_exact v rho lam V w hV hLam weighted
  obtain ⟨center, balanced⟩ := exists_balanced_allocation n m hn
  have feasible : ∃ A : Allocation n m, IntegralFeasible l (l + 1 : ℕ) A :=
    ⟨center, (ManuscriptScoreQuery.feasible_iff hn center).mpr balanced⟩
  have originalQP : qp z = FoldedQueryWords.input 0 (4 * V + 1) lam rho w v := by
    simp [qp, z, input]
  have prepared := FoldedQueryWords.prepare_exact 0 (4*V+1) lam rho w v
  have frameExact : rankFrame z = VertexPacket.input l (l + 1) 0 0 eps 0 a v := by
    unfold rankFrame
    rw [originalQP, prepared]
    simp [agents, items, quota, z, input, qp, ManuscriptVertexWords.eps, l, a,
      VertexPacket.input, FoldedQueryWords.input, FoldedNativeInput.source, FoldedNativeInput.agents,
      FoldedNativeInput.items, FoldedNativeInput.weights, FoldedNativeInput.values,
      FoldedNativeInput.payload, FoldedNativeInput.tail]
  let packet := VertexInputs.input l (l + 1) v a y.price eps
  have rankExact : rank z = packet := by
    rw [rank, frameExact, originalQP, printed]
    exact (VertexPacket.exact_queries l (l + 1) 0 0 eps 0 a y.xi v y.price).2.2
  have dword : ManuscriptVertexWords.delta z = rat delta := by simp [ManuscriptVertexWords.delta, z, input]
  obtain ⟨S, same, hS, best⟩ := ManuscriptScoreQuery.returned hn v a y.price eps hEps
  let Q := spernerRationalLabelQueryOfKKT v rho eps lam (4*V+1) w hLam.le y cert.some S hS best
  obtain ⟨x, f, hs, good, integral, bestFlow⟩ := VertexAllocationOracle.returns l l v a y.price eps feasible
  obtain ⟨choice, chosen, _, _⟩ := VertexScoreQuery.winner l l (Nat.le_succ l) v a y.price eps hEps _
    good integral bestFlow
  have ownerReply : VertexAllocationOracle.ownerBits packet = allocationBits (VertexAssignment.owner choice) := by
    obtain ⟨hn, hm, hh, _⟩ := VertexInputs.on_input l (l + 1) v a y.price eps
    unfold VertexAllocationOracle.ownerBits
    rw [show VertexAllocationOracle.solve packet = _ from hs]
    exact VertexOwnerRead.output_exact packet hn hm hh x f choice chosen
  have sameA : VertexAssignment.owner choice = Q.allocation.1 := by
    have eq : allocationBits (VertexAssignment.owner choice) = allocationBits Q.allocation.1 :=
      ownerReply.symm.trans same
    have decoded := congrArg (decodeAllocationPrefix n m) eq
    simpa only [show ∀ A : Allocation n m, decodeAllocationPrefix n m (allocationBits A) = some (A, []) from
      fun A => by simpa using decodeAllocationPrefix_append A [], Option.some.injEq, Prod.mk.injEq, and_true]
      using decoded
  refine ⟨Q, cert, ?_, ?_⟩
  · rw [owners, rankExact]
    exact same
  · rw [observed, rankExact, dword, show VertexAllocationOracle.solve packet = _ from hs, ← sameA]
    exact LabelSource.spells l l v a y.price eps delta x f choice chosen


end FairDivision.FE.MixedManna.ManuscriptVertexWords
