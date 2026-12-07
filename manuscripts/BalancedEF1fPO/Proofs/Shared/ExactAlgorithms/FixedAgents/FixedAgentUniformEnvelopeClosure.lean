import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentUniformEnvelopeData
import Lax759944Proofs.RamToTM.PolynomialBounds

/-!
# Fixed-depth arithmetic closure of the manuscript runtime ruler

All constants and polynomial degrees are chosen before the dimensions and
binary valuation length. Only fixed products, fixed powers and fixed
polynomial evaluations are closed here. Iterating a dimension-dependent
exponent over an already expanded input length is deliberately unnecessary.
-/

set_option autoImplicit false

namespace FairDivision.FE.FixedAgentUniformWorkBounds

open Polynomial Lax759944Proofs.RamToTM

theorem envelope_mono {C a d D b e : ℕ} (hC : C≤D) (ha : a≤b) (hd : d≤e)
    (n m L : ℕ) : envelope C a d n m L≤envelope D b e n m L := by
  unfold envelope
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul hC
    exact Nat.pow_le_pow_right (by have:=base_two_le n m; omega)
      (Nat.mul_le_mul_right (n+1) ha)
  · exact Nat.pow_le_pow_right (by omega) hd

theorem envelope_one (n m L : ℕ) : envelope 1 0 0 n m L=1 := by simp [envelope]

theorem envelope_const (C n m L : ℕ) : envelope C 0 0 n m L=C := by simp [envelope]

theorem one_le_envelope {C a d n m L : ℕ} (hC : 1≤C) :
    1≤envelope C a d n m L := by
  rw [←envelope_one n m L]
  exact envelope_mono hC (Nat.zero_le _) (Nat.zero_le _) n m L

theorem envelope_add_le (C a d D b e n m L : ℕ) :
    envelope C a d n m L+envelope D b e n m L≤
      envelope (C+D) (max a b) (max d e) n m L := by
  have hLeft:=envelope_mono (le_refl C) (Nat.le_max_left a b) (Nat.le_max_left d e) n m L
  have hRight:=envelope_mono (le_refl D) (Nat.le_max_right a b) (Nat.le_max_right d e) n m L
  apply (Nat.add_le_add hLeft hRight).trans_eq
  unfold envelope
  ring

theorem envelope_add_one_le (C a d n m L : ℕ) :
    envelope C a d n m L+1≤envelope (C+1) a d n m L := by
  have h:=envelope_add_le C a d 1 0 0 n m L
  simpa [envelope_one] using h

theorem envelope_pow_add_one_le (C a d r n m L : ℕ) :
    (envelope C a d n m L+1)^r≤
      envelope ((C+1)^r) (a*r) (d*r) n m L := by
  rw [←envelope_pow]
  exact Nat.pow_le_pow_left (envelope_add_one_le C a d n m L) r

/-- A fixed imported algorithm's actual runtime polynomial can be applied
to an expanded request bound while retaining an absolute exponent of L. -/
theorem polynomial_eval_envelope_le (p : Polynomial ℕ) (C a d n m L : ℕ) :
    p.eval (envelope C a d n m L)≤
      envelope (polyCoeffSum p*(C+1)^p.natDegree)
        (a*p.natDegree) (d*p.natDegree) n m L := by
  apply (polynomial_eval_le_coeffSum_mul p _).trans
  have hPower:=envelope_pow_add_one_le C a d p.natDegree n m L
  apply (Nat.mul_le_mul_left (polyCoeffSum p) hPower).trans_eq
  unfold envelope
  ring

theorem hasLinearAgentBound_const (C : ℕ) : HasLinearAgentBound (fun _ _ _=>C) := by
  refine ⟨C,0,0,?_⟩
  intro n m L hn
  simp [envelope]

theorem hasLinearAgentBound_input : HasLinearAgentBound (fun _ _ L=>L) := by
  refine ⟨1,0,1,?_⟩
  intro n m L hn
  simp [envelope]
  omega

theorem hasLinearAgentBound_agents : HasLinearAgentBound (fun n _ _=>n) := by
  refine ⟨1,0,1,?_⟩
  intro n m L hn
  simp [envelope]
  omega

theorem hasLinearAgentBound_items : HasLinearAgentBound (fun _ m _=>m) := by
  refine ⟨1,0,1,?_⟩
  intro n m L hn
  simp [envelope]
  omega

theorem hasLinearAgentBound_mono {f g : ℕ→ℕ→ℕ→ℕ}
    (hg : HasLinearAgentBound g) (h : ∀ n m L,0<n→f n m L≤g n m L) :
    HasLinearAgentBound f := by
  obtain ⟨C,a,d,hg⟩:=hg
  exact ⟨C,a,d,fun n m L hn=>(h n m L hn).trans (hg n m L hn)⟩

theorem hasLinearAgentBound_add {f g : ℕ→ℕ→ℕ→ℕ}
    (hf : HasLinearAgentBound f) (hg : HasLinearAgentBound g) :
    HasLinearAgentBound (fun n m L=>f n m L+g n m L) := by
  obtain ⟨C,a,d,hf⟩:=hf
  obtain ⟨D,b,e,hg⟩:=hg
  exact ⟨C+D,max a b,max d e,fun n m L hn=>
    (Nat.add_le_add (hf n m L hn) (hg n m L hn)).trans
      (envelope_add_le C a d D b e n m L)⟩

theorem hasLinearAgentBound_pow {f : ℕ→ℕ→ℕ→ℕ}
    (hf : HasLinearAgentBound f) (r : ℕ) :
    HasLinearAgentBound (fun n m L=>(f n m L)^r) := by
  obtain ⟨C,a,d,hf⟩:=hf
  refine ⟨C^r,a*r,d*r,?_⟩
  intro n m L hn
  rw [←envelope_pow]
  exact Nat.pow_le_pow_left (hf n m L hn) r

theorem hasLinearAgentBound_polynomial {f : ℕ→ℕ→ℕ→ℕ}
    (hf : HasLinearAgentBound f) (p : Polynomial ℕ) :
    HasLinearAgentBound (fun n m L=>p.eval (f n m L)) := by
  obtain ⟨C,a,d,hf⟩:=hf
  refine ⟨polyCoeffSum p*(C+1)^p.natDegree,a*p.natDegree,d*p.natDegree,?_⟩
  intro n m L hn
  exact (polynomial_eval_mono p (hf n m L hn)).trans
    (polynomial_eval_envelope_le p C a d n m L)

/-- Finite sums of fixed algorithmic stages keep the same quantifier order
for constants. This covers the finitely many controller and codec stages. -/
theorem hasLinearAgentBound_finset_sum {I : Type} [DecidableEq I]
    (S : Finset I) (f : I→ℕ→ℕ→ℕ→ℕ)
    (h : ∀ i∈S,HasLinearAgentBound (f i)) :
    HasLinearAgentBound (fun n m L=>∑ i∈S,f i n m L) := by
  revert h
  induction S using Finset.induction_on with
  | empty =>
      intro h
      simpa using hasLinearAgentBound_const 0
  | @insert i S hi ih =>
      intro h
      have hI:=h i (by simp)
      have hS:=ih (fun j hj=>h j (by simp [hj]))
      simpa [Finset.sum_insert hi] using hasLinearAgentBound_add hI hS

/-- A fixed polynomial change of the original input length preserves the
absolute exponent of L. The polynomial is chosen before n and m. -/
theorem envelope_polynomial_input_le (p : Polynomial ℕ) (C a d n m L : ℕ) :
    envelope C a d n m (p.eval L) ≤
      envelope (C * (polyCoeffSum p + 1)^d) a ((p.natDegree + 1) * d) n m L := by
  let S := n + m + L + 1
  let A := polyCoeffSum p
  let k := p.natDegree
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hLinear : n + m + 1 ≤ S^(k+1) := by
    apply (by dsimp [S]; omega : n+m+1 ≤ S).trans
    simpa using Nat.pow_le_pow_right hS (by omega : 1 ≤ k+1)
  have hPoly : p.eval L ≤ A * S^(k+1) := by
    apply (polynomial_eval_le_coeffSum_mul p L).trans
    apply Nat.mul_le_mul_left A
    exact (Nat.pow_le_pow_left (by dsimp [S]; omega : L+1 ≤ S) k).trans
      (Nat.pow_le_pow_right hS (by omega))
  have hSum : n+m+p.eval L+1 ≤ (A+1)*S^(k+1) := by nlinarith
  have hPower := Nat.pow_le_pow_left hSum d
  calc
    envelope C a d n m (p.eval L) ≤
        C * (base n m)^(a*(n+1)) * ((A+1)*S^(k+1))^d :=
      Nat.mul_le_mul_left _ hPower
    _ = envelope (C * (polyCoeffSum p + 1)^d) a
        ((p.natDegree+1)*d) n m L := by
      simp only [envelope, mul_pow, ← pow_mul, S, A, k]
      ring

/-- Existential interface with all constants outside the input dimensions. -/
theorem hasLinearAgentBound_polynomial_input {f : ℕ → ℕ → ℕ → ℕ}
    (hf : HasLinearAgentBound f) (p : Polynomial ℕ) :
    HasLinearAgentBound (fun n m L => f n m (p.eval L)) := by
  obtain ⟨C,a,d,hf⟩ := hf
  refine ⟨C*(polyCoeffSum p+1)^d,a,(p.natDegree+1)*d,?_⟩
  intro n m L hn
  exact (hf n m (p.eval L) hn).trans
    (envelope_polynomial_input_le p C a d n m L)

end FairDivision.FE.FixedAgentUniformWorkBounds
