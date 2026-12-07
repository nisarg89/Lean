import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Relation
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ParetoVerifier

/-! The exact rational LP checks the candidate fractional allocation and
optimizes the total gain over its weak Pareto improvements. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership.VerifierLP

open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open FairDivision.Optimization.LaxCertificateDecoder
open FairDivision.FE.MixedManna.Interval

abbrev Index (n m : ℕ) := Fin n × Fin m
abbrev Col (n m : ℕ) := Index n m ⊕ (Index n m ⊕ Fin 1)
abbrev Row (n m : ℕ) := QuotaRow n m ⊕ (QuotaRow n m ⊕
  (Index n m ⊕ (Index n m ⊕ ((Fin n × Fin n) ⊕ (Fin n ⊕ Fin 1)))))

def cols (n m : ℕ) : ℕ := n * m + (n * m + 1)
def rows (n m : ℕ) : ℕ := Interval.SampleLPReply.qRows n m + (Interval.SampleLPReply.qRows n m +
  (n * m + (n * m + (n * n + (n + 1)))))

def colCode (n m : ℕ) : Col n m ≃ Fin (cols n m) :=
  (Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    finSumFinEquiv)).trans finSumFinEquiv

def rowCode (n m : ℕ) : Row n m ≃ Fin (rows n m) :=
  let fixEF := (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans
      finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv
  let ys := (Equiv.sumCongr (Interval.SampleLPReply.qCode n m) fixEF).trans finSumFinEquiv
  (Equiv.sumCongr (Interval.SampleLPReply.qCode n m) ys).trans finSumFinEquiv

def left (n m : ℕ) {K : Type} (p : Fin (cols n m) → K) : Fin n → Fin m → K :=
  fun i g => p (colCode n m (.inl (i, g)))

def right (n m : ℕ) {K : Type} (p : Fin (cols n m) → K) : Fin n → Fin m → K :=
  fun i g => p (colCode n m (.inr (.inl (i, g))))

def gain (n m : ℕ) {K : Type} (p : Fin (cols n m) → K) : K :=
  p (colCode n m (.inr (.inr 0)))

def coeff {n m : ℕ} (v : Fin n → Fin m → ℚ) (r : Row n m) (c : Col n m) : ℚ :=
  match r, c with
  | .inl row, .inl j => quotaCoeff row j
  | .inr (.inl row), .inr (.inl j) => quotaCoeff row j
  | .inr (.inr (.inl i)), .inl j => if j = i then 1 else 0
  | .inr (.inr (.inr (.inl i))), .inl j => if j = i then -1 else 0
  | .inr (.inr (.inr (.inr (.inl (i, j))))), .inl (a, g) =>
      (if a = j then v i g else 0) - (if a = i then v i g else 0)
  | .inr (.inr (.inr (.inr (.inr (.inl i))))), .inl (a, g) => if a = i then v i g else 0
  | .inr (.inr (.inr (.inr (.inr (.inl i))))), .inr (.inl (a, g)) => if a = i then -v i g else 0
  | .inr (.inr (.inr (.inr (.inr (.inr _))))), .inl (i, g) => v i g
  | .inr (.inr (.inr (.inr (.inr (.inr _))))), .inr (.inl (i, g)) => -v i g
  | .inr (.inr (.inr (.inr (.inr (.inr _))))), .inr (.inr _) => 1
  | _, _ => 0

def rhs {n m : ℕ} (x : Fin n → Fin m → ℚ) (r : Row n m) : ℚ :=
  let q := (m : ℚ) / n
  match r with
  | .inl row => quotaRhs q q row
  | .inr (.inl row) => quotaRhs q q row
  | .inr (.inr (.inl (i, g))) => x i g
  | .inr (.inr (.inr (.inl (i, g)))) => -x i g
  | _ => 0

def program {n m : ℕ} (v x : Fin n → Fin m → ℚ) : Program ℚ (rows n m) (cols n m) where
  A i j := coeff v ((rowCode n m).symm i) ((colCode n m).symm j)
  b i := rhs x ((rowCode n m).symm i)
  c j := if (colCode n m).symm j = .inr (.inr 0) then 1 else 0

abbrev utility {n m : ℕ} (v : Fin n → Fin m → ℚ) (x : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  fractionalValue (fun i g => (v i g : ℝ)) x i

set_option maxHeartbeats 2000000 in
theorem feasible_iff {n m : ℕ} (v x : Fin n → Fin m → ℚ) (p : Fin (cols n m) → ℝ) :
    PrimalFeasible (Lax109476.RationalCertificates.toReal (program v x)) p ↔
      IsEqualMassFractional (left n m p) ∧ IsEqualMassFractional (right n m p) ∧
      left n m p = (fun i g => (x i g : ℝ)) ∧
      IsDivisibleEF (fun i g => (v i g : ℝ)) (left n m p) ∧
      (∀ i, utility v (left n m p) i ≤ utility v (right n m p) i) ∧
      0 ≤ gain n m p ∧ gain n m p ≤ ∑ i, (utility v (right n m p) i - utility v (left n m p) i) := by
  classical
  let X := left n m p
  let Y := right n m p
  let q := (m : ℝ) / n
  let code := rowCode n m
  let lp := Lax109476.RationalCertificates.toReal (program v x)
  have hrow (r : Row n m) : rowValue lp p (code r) =
      ∑ j : Col n m, (coeff v r j : ℝ) * p (colCode n m j) := by
    unfold rowValue
    rw [← (colCode n m).sum_comp (fun j : Fin (cols n m) => lp.A (code r) j * p j)]
    simp only [lp, code, program, Lax109476.RationalCertificates.toReal, Equiv.symm_apply_apply]
  have hb (r : Row n m) : lp.b (code r) = (rhs x r : ℝ) := by
    simp only [lp, code, program, Lax109476.RationalCertificates.toReal, Equiv.symm_apply_apply]
  have hQuotaCoeff (r : QuotaRow n m) (j : Index n m) :
      ((quotaCoeff r j : ℚ) : ℝ) = quotaCoeff r j := by
    rcases r with ⟨i, g⟩ | ((g | g) | (i | i)) <;> simp only [quotaCoeff] <;> split_ifs <;> norm_num
  have hQuotaRhs (r : QuotaRow n m) :
      ((quotaRhs ((m : ℚ) / n) ((m : ℚ) / n) r : ℚ) : ℝ) = quotaRhs q q r := by
    rcases r with ⟨i, g⟩ | ((g | g) | (i | i)) <;> simp [quotaRhs, q]
  have quota (w : Fin n → Fin m → ℝ) : IsEqualMassFractional w ↔
      ∀ r, quotaRow (K := ℝ) r w ≤ quotaRhs q q r := by
    have equalQuota : IsEqualMassFractional w ↔ FractionalFeasible q q w := by
      constructor
      · rintro ⟨h0, hc, hr⟩
        exact ⟨h0, hc, fun i => ⟨(hr i).ge, (hr i).le⟩⟩
      · rintro ⟨h0, hc, hr⟩
        exact ⟨h0, hc, fun i => (hr i).2.antisymm (hr i).1⟩
    exact equalQuota.trans (quotaRows_feasible q q w)
  have xQuota (r : QuotaRow n m) : rowValue lp p (code (.inl r)) ≤ lp.b (code (.inl r)) ↔
      quotaRow (K := ℝ) r X ≤ quotaRhs q q r := by
    rw [hrow, hb]
    simp only [Fintype.sum_sum_type, coeff, rhs, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
      add_zero, hQuotaCoeff, hQuotaRhs]
    change (∑ j : Index n m, quotaCoeff r j * X j.1 j.2) ≤ quotaRhs q q r ↔ _
    rw [quotaCoeff_eval]
  have yQuota (r : QuotaRow n m) :
      rowValue lp p (code (.inr (.inl r))) ≤ lp.b (code (.inr (.inl r))) ↔
      quotaRow (K := ℝ) r Y ≤ quotaRhs q q r := by
    rw [hrow, hb]
    simp only [Fintype.sum_sum_type, coeff, rhs, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, hQuotaCoeff, hQuotaRhs]
    change (∑ j : Index n m, quotaCoeff r j * Y j.1 j.2) ≤ quotaRhs q q r ↔ _
    rw [quotaCoeff_eval]
  have castIte (P : Prop) [Decidable P] (a b : ℚ) :
      (((if P then a else b) : ℚ) : ℝ) = if P then (a : ℝ) else (b : ℝ) := by
    split <;> rfl
  have xUpper (i : Fin n) (g : Fin m) :
      rowValue lp p (code (.inr (.inr (.inl (i, g))))) ≤ lp.b (code (.inr (.inr (.inl (i, g))))) ↔
      X i g ≤ (x i g : ℝ) := by
    rw [hrow, hb]
    simp only [Fintype.sum_sum_type, coeff, rhs, castIte, Rat.cast_zero, Rat.cast_one, zero_mul,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have xLower (i : Fin n) (g : Fin m) :
      rowValue lp p (code (.inr (.inr (.inr (.inl (i, g)))))) ≤
        lp.b (code (.inr (.inr (.inr (.inl (i, g)))))) ↔ (x i g : ℝ) ≤ X i g := by
    rw [hrow, hb]
    simp only [Fintype.sum_sum_type, coeff, rhs, castIte, Rat.cast_zero, Rat.cast_one, Rat.cast_neg,
      zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, neg_le_neg_iff]
    rfl
  have diagonal (w : Fin n → Fin m → ℝ) (i a : Fin n) :
      (∑ j : Index n m, (if j.1 = a then (v i j.2 : ℝ) else 0) * w j.1 j.2) =
        ∑ g : Fin m, w a g * (v i g : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [ite_mul, mul_comm]
  have hEF (i j : Fin n) :
      rowValue lp p (code (.inr (.inr (.inr (.inr (.inl (i, j))))))) ≤
        lp.b (code (.inr (.inr (.inr (.inr (.inl (i, j))))))) ↔
      (∑ g : Fin m, X j g * (v i g : ℝ)) ≤ utility v X i := by
    rw [hrow, hb]
    simp only [Fintype.sum_sum_type, coeff, rhs, Rat.cast_sub, castIte, Rat.cast_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
    change (∑ t : Index n m,
      ((if t.1 = j then (v i t.2 : ℝ) else 0) - (if t.1 = i then (v i t.2 : ℝ) else 0)) *
        X t.1 t.2) ≤ 0 ↔ _
    simp only [sub_mul, Finset.sum_sub_distrib, diagonal, sub_nonpos, utility, fractionalValue]
  have hDom (i : Fin n) :
      rowValue lp p (code (.inr (.inr (.inr (.inr (.inr (.inl i))))))) ≤
        lp.b (code (.inr (.inr (.inr (.inr (.inr (.inl i))))))) ↔ utility v X i ≤ utility v Y i := by
    rw [hrow, hb]
    simp only [Fintype.sum_sum_type, coeff, rhs, castIte, Rat.cast_neg, Rat.cast_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
    change (∑ t : Index n m, (if t.1 = i then (v i t.2 : ℝ) else 0) * X t.1 t.2) +
      (∑ t : Index n m, (if t.1 = i then -(v i t.2 : ℝ) else 0) * Y t.1 t.2) ≤ 0 ↔ _
    have hneg (j : Index n m) :
        (if j.1 = i then -(v i j.2 : ℝ) else 0) * Y j.1 j.2 =
          -((if j.1 = i then (v i j.2 : ℝ) else 0) * Y j.1 j.2) := by
      split <;> simp_all
    simp only [hneg, Finset.sum_neg_distrib, diagonal, ← sub_eq_add_neg, sub_nonpos, utility, fractionalValue]
  have hGain (j : Fin 1) :
      rowValue lp p (code (.inr (.inr (.inr (.inr (.inr (.inr j))))))) ≤
        lp.b (code (.inr (.inr (.inr (.inr (.inr (.inr j))))))) ↔
      gain n m p ≤ ∑ i, (utility v Y i - utility v X i) := by
    rw [hrow, hb]
    simp only [Fintype.sum_sum_type, coeff, rhs, Rat.cast_neg, Rat.cast_one, Rat.cast_zero,
      one_mul, neg_mul, Fin.sum_univ_one, Finset.sum_neg_distrib]
    have total (w : Fin n → Fin m → ℝ) : (∑ t : Index n m, (v t.1 t.2 : ℝ) * w t.1 t.2) =
        ∑ i, utility v w i := by
      rw [Fintype.sum_prod_type]
      simp only [utility, fractionalValue]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun g _ => mul_comm _ _))
    change (∑ t : Index n m, (v t.1 t.2 : ℝ) * X t.1 t.2) +
      (-(∑ t : Index n m, (v t.1 t.2 : ℝ) * Y t.1 t.2) + gain n m p) ≤ 0 ↔ _
    rw [total X, total Y, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  constructor
  · intro hf
    have hx := (quota X).2 (fun r => (xQuota r).mp (hf.2 _))
    have hy := (quota Y).2 (fun r => (yQuota r).mp (hf.2 _))
    refine ⟨hx, hy, ?_, fun i j => (hEF i j).mp (hf.2 _), fun i => (hDom i).mp (hf.2 _),
      hf.1 _, (hGain 0).mp (hf.2 _)⟩
    funext i g
    exact ((xUpper i g).mp (hf.2 _)).antisymm ((xLower i g).mp (hf.2 _))
  · rintro ⟨hx, hy, hfix, hfair, hdom, hnonneg, hgain⟩
    constructor
    · intro a
      obtain ⟨j, rfl⟩ := (colCode n m).surjective a
      rcases j with ⟨i, g⟩ | ⟨i, g⟩ | j
      · exact hx.1 i g
      · exact hy.1 i g
      · fin_cases j
        exact hnonneg
    · intro a
      obtain ⟨r, rfl⟩ := code.surjective a
      rcases r with r | r | ⟨i, g⟩ | ⟨i, g⟩ | ⟨i, j⟩ | i | j
      · exact (xQuota r).mpr ((quota X).1 hx r)
      · exact (yQuota r).mpr ((quota Y).1 hy r)
      · apply (xUpper i g).mpr
        change left n m p i g ≤ _
        rw [hfix]
      · apply (xLower i g).mpr
        change _ ≤ left n m p i g
        rw [hfix]
      · exact (hEF i j).mpr (hfair i j)
      · exact (hDom i).mpr (hdom i)
      · exact (hGain j).mpr hgain

theorem objective {n m : ℕ} (v x : Fin n → Fin m → ℚ) (p : Fin (cols n m) → ℝ) :
    primalValue (Lax109476.RationalCertificates.toReal (program v x)) p = gain n m p := by
  unfold primalValue
  rw [← (colCode n m).sum_comp (fun j : Fin (cols n m) =>
    (Lax109476.RationalCertificates.toReal (program v x)).c j * p j)]
  simp [program, Lax109476.RationalCertificates.toReal, Fintype.sum_sum_type, gain]

noncomputable def accepts {n m : ℕ} (v x : Fin n → Fin m → ℚ) : Prop :=
  match readCertificate (rows n m) (cols n m)
      (Lax109476Proofs.RamUniformSolver.solve (encodeProgram (program v x))) with
  | some (.optimal p _) => gain n m p = 0
  | _ => False

set_option maxHeartbeats 2000000 in
theorem correct {n m : ℕ} (v x : Fin n → Fin m → ℚ) : accepts v x ↔ isSolution v x := by
  let P := program v x
  let R := Lax109476.RationalCertificates.toReal P
  let xr : Fin n → Fin m → ℝ := fun i g => (x i g : ℝ)
  let vr : Fin n → Fin m → ℝ := fun i g => (v i g : ℝ)
  let cell (y : Fin n → Fin m → ℝ) (t : ℝ) (j : Fin (cols n m)) : ℝ :=
    match (colCode n m).symm j with
    | .inl (i, g) => xr i g
    | .inr (.inl (i, g)) => y i g
    | .inr (.inr _) => t
  have hX (y : Fin n → Fin m → ℝ) (t : ℝ) : left n m (cell y t) = xr := by
    funext i g
    simp only [cell, left, Equiv.symm_apply_apply]
  have hY (y : Fin n → Fin m → ℝ) (t : ℝ) : right n m (cell y t) = y := by
    funext i g
    simp only [cell, right, Equiv.symm_apply_apply]
  have hT (y : Fin n → Fin m → ℝ) (t : ℝ) : gain n m (cell y t) = t := by
    simp only [cell, gain, Equiv.symm_apply_apply]
  have mkFeasible (y : Fin n → Fin m → ℝ) (t : ℝ)
      (hx : IsEqualMassFractional xr) (hEF : IsDivisibleEF vr xr) (hy : IsEqualMassFractional y)
      (hweak : ∀ i, utility v xr i ≤ utility v y i) (ht : 0 ≤ t)
      (hgain : t ≤ ∑ i, (utility v y i - utility v xr i)) : PrimalFeasible R (cell y t) := by
    apply (feasible_iff v x _).2
    rw [hX, hY, hT]
    exact ⟨hx, hy, rfl, hEF, hweak, ht, hgain⟩
  have feasible (h : isSolution v x) : IsFeasible R := by
    refine ⟨cell xr 0, mkFeasible xr 0 h.1 h.2.1 h.1 (fun _ => le_rfl) le_rfl ?_⟩
    simp
  have gainNonpos (h : isSolution v x) (p : Fin (cols n m) → ℝ)
      (hp : PrimalFeasible R p) : gain n m p ≤ 0 := by
    obtain ⟨_, hy, hfix, _, hweak, _, hgain⟩ := (feasible_iff v x p).1 hp
    rw [hfix] at hweak hgain
    have hnoweak (i : Fin n) : utility v (right n m p) i ≤ utility v xr i := by
      by_contra! contra
      exact h.2.2 (right n m p) hy ⟨hweak, i, contra⟩
    exact hgain.trans (Finset.sum_nonpos (fun i _ => sub_nonpos.mpr (hnoweak i)))
  have bounded (h : isSolution v x) : IsBoundedAbove R := by
    refine ⟨0, fun p hp => ?_⟩
    rw [objective]
    exact gainNonpos h p hp
  obtain ⟨cert, hWords, hValid⟩ := Lax109476Proofs.RamUniformSolver.correct _ _ P
  have hCert := Lax109476Proofs.Certificates.certificate_soundness _ _ P cert hValid
  unfold accepts
  change (match readCertificate (rows n m) (cols n m)
      (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)) with
    | some (.optimal p _) => gain n m p = 0
    | _ => False) ↔ isSolution v x
  rw [hWords, readCertificate_encode]
  cases cert with
  | infeasible d => exact ⟨False.elim, fun h => hCert (feasible h)⟩
  | unbounded p d => exact ⟨False.elim, fun h => hCert.2 (bounded h)⟩
  | optimal p d =>
    change gain n m p = 0 ↔ isSolution v x
    let pr := realVector p
    have hOpt : PrimalFeasible R pr ∧ ∀ z, PrimalFeasible R z → primalValue R z ≤ primalValue R pr := hCert
    obtain ⟨hx, _, hfix, hEF, _, hTop, _⟩ := (feasible_iff v x pr).1 hOpt.1
    rw [hfix] at hx hEF
    have castGain : gain n m pr = ((gain n m (K := ℚ) p : ℚ) : ℝ) := rfl
    constructor
    · intro hzero
      refine ⟨hx, hEF, ?_⟩
      rintro y hy ⟨hweak, i, hstrict⟩
      let t := ∑ j, (utility v y j - utility v xr j)
      have hpos : 0 < t := by
        change 0 < ∑ j, (utility v y j - utility v xr j)
        rw [Finset.sum_sub_distrib]
        exact sub_pos.mpr (Finset.sum_lt_sum (fun j _ => hweak j) ⟨i, Finset.mem_univ _, hstrict⟩)
      have hBound := hOpt.2 _ (mkFeasible y t hx hEF hy hweak hpos.le le_rfl)
      rw [objective, objective, hT, castGain, hzero, Rat.cast_zero] at hBound
      exact (not_lt_of_ge hBound) hpos
    · intro h
      apply (Rat.cast_injective (α := ℝ))
      rw [← castGain, Rat.cast_zero]
      exact (gainNonpos h _ hOpt.1).antisymm hTop

end FairDivision.FE.MixedManna.DivisibleMembership.VerifierLP
