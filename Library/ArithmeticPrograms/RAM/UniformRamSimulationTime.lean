import ArithmeticPrograms.WordPrograms.UniformMajorantEvaluationBounds
import ArithmeticPrograms.RAM.UniformRamInterpreterPushBound

/-!
# A pointwise quantitative ruler for the actual upstream RAM simulator

The simulator depends on its RAM program and word-budget polynomial. Its
instruction-time polynomial is used only to bound a run, so the same
machine may be analyzed with the constant polynomial equal to the actual
source instruction count. This avoids inflating a dimension-sensitive
count by first replacing it with a coarse polynomial in input length.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRamSimulationTime

open Turing Lax759944Proofs.RamToTM Lax759944Proofs.Microcode Polynomial
open Lax759944.BinaryWordEncoding
open UniformMajorantEvaluationBounds UniformRamInterpreterPushBound

noncomputable def widthRuler (w : Polynomial ℕ) (L : ℕ) : ℕ :=
  (polyCoeffSum w+1)*(L+2)^(w.natDegree+1)

noncomputable def timeRuler (p : Program) (w : Polynomial ℕ) (L t : ℕ) : ℕ :=
  10000000*(pushConstant+1)*(p.length+programArgumentBound p+2)^4*
    (w.natDegree+1)*(t+1)^2*(widthRuler w L)^2

private theorem width_ruler_bounds (w : Polynomial ℕ) (L : ℕ) :
    2≤widthRuler w L ∧ L+2≤widthRuler w L ∧
    (polynomialSimpleMajorant w).eval L≤widthRuler w L ∧
    (simpleMajorantEvalCostPolynomial w).eval L≤6*(w.natDegree+1)*widthRuler w L := by
  have hPower : L+2≤(L+2)^(w.natDegree+1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0<L+2) (by omega : 1≤w.natDegree+1)
  have hBase : (L+1)^w.natDegree≤(L+2)^(w.natDegree+1) :=
    (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hMajorant := Nat.mul_le_mul hBase (Nat.le_succ (polyCoeffSum w))
  have hEval:=simpleMajorantEvalCost_le w L
  simp only [polynomialSimpleMajorant_eval]
  dsimp only [widthRuler]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · exact Nat.mul_le_mul (Nat.le_succ _) hBase
  · simpa [Nat.mul_assoc] using hEval

/-- An explicit numerical bound on the already defined time polynomial.
All dependence on code size, width degree and binary input length is
visible. In particular this theorem asserts no fixed degree per family. -/
theorem timePolynomial_le (p : Program) (w t : Polynomial ℕ) (L : ℕ) :
    (ramToTMTimePolynomial p w t).eval L ≤ timeRuler p w L (t.eval L) := by
  let U:=widthRuler w L
  let T:=t.eval L
  let P:=programPushBound (middleProgram p (programArgumentBound p) le_rfl)
  let D:=w.natDegree+1
  obtain ⟨hU,hL,hM,hEval⟩:=width_ruler_bounds w L
  have hD : 1≤D := by dsimp [D]; omega
  change 2 ≤ U at hU
  change L + 2 ≤ U at hL
  change (polynomialSimpleMajorant w).eval L ≤ U at hM
  change (simpleMajorantEvalCostPolynomial w).eval L ≤ 6 * D * U at hEval
  let Q := (T + 1)^2 * U^2
  have hTPow : 1 ≤ (T + 1)^2 := Nat.one_le_pow 2 (T + 1) (by omega)
  have hUPow : 1 ≤ U^2 := Nat.one_le_pow 2 U (by omega)
  have hUnit : 1 ≤ Q := _root_.one_le_mul hTPow hUPow
  have hU2Q : U^2 ≤ Q := by
    simpa only [Q, one_mul] using Nat.mul_le_mul_right (U^2) hTPow
  have hTU : (T + 1) * U ≤ Q :=
    Nat.mul_le_mul (Nat.le_self_pow (n := 2) (by decide) (T + 1))
      (Nat.le_self_pow (n := 2) (by decide) U)
  have hPush : P≤pushConstant*(p.length+programArgumentBound p+2)^4 :=
    middle_programPushBound_le p (programArgumentBound p) le_rfl
  have hInput : (fullInputCostPolynomial w).eval L≤1000*D*U^2 := by
    rw [fullInputCostPolynomial_eval]
    change (4*L+(simpleMajorantEvalCostPolynomial w).eval L+5)+1+
      (2*((polynomialSimpleMajorant w).eval L+1)+3+
        (L*(2*((polynomialSimpleMajorant w).eval L+1)+4)+2))+1+
      (L+2*((polynomialSimpleMajorant w).eval L+1)+5)+
      (1+(L+1)*(3*((polynomialSimpleMajorant w).eval L+1)+5)+1)+
      ((L+1)*(((polynomialSimpleMajorant w).eval L+1)+1)+4)+
      (3*((polynomialSimpleMajorant w).eval L+1)+(L+1)+5)≤_
    have hLU : L≤U := by omega
    have hLM : L*(polynomialSimpleMajorant w).eval L≤U^2 := by
      have h:=Nat.mul_le_mul hLU hM
      simpa [pow_two] using h
    have hFirst:=hEval
    change (simpleMajorantEvalCostPolynomial w).eval L≤6*D*U at hFirst
    have hSquare : U≤U^2 := by nlinarith
    have hDSquare : U^2≤D*U^2 := by nlinarith
    have hDUSquare : D*U≤D*U^2 := Nat.mul_le_mul_left D hSquare
    nlinarith
  have hMiddle : (middleCostPolynomial w t).eval L≤20000*(T+1)^2*U^2 := by
    rw [middleCostPolynomial_eval,coreSimulationPolynomial_eval,terminalCostPolynomial_eval]
    have hWidth : (polynomialSimpleMajorant w).eval L+2≤2*U := by omega
    have hT : T≤T+1 := by omega
    have hW : (polynomialSimpleMajorant w).eval L+1≤2*U := by omega
    change 1000*T*(T+1)*((polynomialSimpleMajorant w).eval L+2)^2+
      (2*T*(12*((polynomialSimpleMajorant w).eval L+1)+22)+
        28*((polynomialSimpleMajorant w).eval L+1)+65)+1≤_
    have hCore : 1000*T*(T+1)*((polynomialSimpleMajorant w).eval L+2)^2≤
        4000*(T+1)^2*U^2 := by
      have hTimeProduct : T * (T + 1) ≤ (T + 1) ^ 2 := by nlinarith
      have hWidthSquare := Nat.pow_le_pow_left hWidth 2
      calc
        1000*T*(T+1)*((polynomialSimpleMajorant w).eval L+2)^2 =
            (1000 * (T * (T + 1))) *
              ((polynomialSimpleMajorant w).eval L+2)^2 := by ring
        _ ≤ (1000 * (T + 1)^2) * (2 * U)^2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hTimeProduct) hWidthSquare
        _ = 4000*(T+1)^2*U^2 := by ring
    have hTerminal : 2*T*(12*((polynomialSimpleMajorant w).eval L+1)+22)+
        28*((polynomialSimpleMajorant w).eval L+1)+66≤1000*(T+1)^2*U^2 := by
      have hSquare : T+1≤(T+1)^2 := by nlinarith
      have hSquareU : U≤U^2 := by nlinarith
      nlinarith [Nat.mul_le_mul hSquare hSquareU]
    nlinarith only [hCore, hTerminal, Nat.zero_le ((T + 1)^2 * U^2)]
  have hInitial : (initialCoreSizePolynomial w).eval L≤10*U^2 := by
    rw [initialCoreSizePolynomial_eval]
    have hProduct : (L+1)*((polynomialSimpleMajorant w).eval L+2)≤U*(2*U) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hOutput : (outputCostPolynomial w t).eval L≤100*(T+1)*U := by
    rw [outputCostPolynomial_eval]
    change 4+T*(3*((polynomialSimpleMajorant w).eval L+1)+3)≤_
    have hProd := Nat.mul_le_mul_left T hM
    nlinarith
  have hCleanup : (cleanupCostPolynomial p w t).eval L≤
      1000000*(P+1)*(T+1)^2*U^2 := by
    rw [cleanupCostPolynomial_eval]
    change 2*(13*((initialCoreSizePolynomial w).eval L+
      P*(middleCostPolynomial w t).eval L))+13≤_
    have hInitialQ : (initialCoreSizePolynomial w).eval L ≤ 10 * Q :=
      hInitial.trans (Nat.mul_le_mul_left 10 hU2Q)
    have hMiddleQ : (middleCostPolynomial w t).eval L ≤ 20000 * Q := by
      simpa only [Q, Nat.mul_assoc] using hMiddle
    have hProd := Nat.mul_le_mul_left P hMiddleQ
    have hBound : 2*(13*((initialCoreSizePolynomial w).eval L+
        P*(middleCostPolynomial w t).eval L))+13 ≤ 1000000 * (P + 1) * Q := by
      nlinarith only [hInitialQ, hProd, hUnit, Nat.zero_le (P * Q)]
    simpa only [Q, Nat.mul_assoc] using hBound
  rw [ramToTMTimePolynomial_eval]
  have hOverall :
      (fullInputCostPolynomial w).eval L+2+(middleCostPolynomial w t).eval L+
        (outputCostPolynomial w t).eval L+(cleanupCostPolynomial p w t).eval L+1≤
      10000000*(P+1)*D*(T+1)^2*U^2 := by
    let R := (P + 1) * D * Q
    have hDQ : D * Q ≤ R := by
      have h := Nat.mul_le_mul_right (D * Q) (by omega : 1 ≤ P + 1)
      simpa only [R, one_mul, Nat.mul_assoc] using h
    have hQDQ : Q ≤ D * Q := by
      simpa only [one_mul] using Nat.mul_le_mul_right Q hD
    have hQR : Q ≤ R := hQDQ.trans hDQ
    have hDUR : D * U^2 ≤ R :=
      (Nat.mul_le_mul_left D hU2Q).trans hDQ
    have hPQ_R : (P + 1) * Q ≤ R := by
      simpa only [R, Nat.mul_assoc] using Nat.mul_le_mul_left (P + 1) hQDQ
    have hInputR : (fullInputCostPolynomial w).eval L ≤ 1000 * R := by
      have hSource : (fullInputCostPolynomial w).eval L ≤ 1000 * (D * U^2) := by
        simpa only [Nat.mul_assoc] using hInput
      exact hSource.trans (Nat.mul_le_mul_left 1000 hDUR)
    have hMiddleR : (middleCostPolynomial w t).eval L ≤ 20000 * R := by
      have hSource : (middleCostPolynomial w t).eval L ≤ 20000 * Q := by
        simpa only [Q, Nat.mul_assoc] using hMiddle
      exact hSource.trans (Nat.mul_le_mul_left 20000 hQR)
    have hOutputR : (outputCostPolynomial w t).eval L ≤ 100 * R := by
      have hSource : (outputCostPolynomial w t).eval L ≤ 100 * ((T + 1) * U) := by
        simpa only [Nat.mul_assoc] using hOutput
      exact hSource.trans (Nat.mul_le_mul_left 100 (hTU.trans hQR))
    have hCleanupR : (cleanupCostPolynomial p w t).eval L ≤ 1000000 * R := by
      have hSource : (cleanupCostPolynomial p w t).eval L ≤ 1000000 * ((P + 1) * Q) := by
        simpa only [Q, Nat.mul_assoc] using hCleanup
      exact hSource.trans (Nat.mul_le_mul_left 1000000 hPQ_R)
    have hRUnit : 1 ≤ R := hUnit.trans hQR
    have hBound :
        (fullInputCostPolynomial w).eval L+2+(middleCostPolynomial w t).eval L+
          (outputCostPolynomial w t).eval L+(cleanupCostPolynomial p w t).eval L+1 ≤
        10000000 * R := by omega
    simpa only [R, Q, Nat.mul_assoc] using hBound
  apply hOverall.trans
  have hSize : 1≤(p.length+programArgumentBound p+2)^4 :=
    Nat.one_le_pow 4 (p.length + programArgumentBound p + 2) (by omega)
  have hPushPlus : P + 1 ≤
      (pushConstant + 1) * (p.length + programArgumentBound p + 2)^4 := by
    calc
      P + 1 ≤ pushConstant * (p.length + programArgumentBound p + 2)^4 +
          (p.length + programArgumentBound p + 2)^4 := Nat.add_le_add hPush hSize
      _ = (pushConstant + 1) * (p.length + programArgumentBound p + 2)^4 := by
        rw [add_mul, one_mul]
  have hScaled := Nat.mul_le_mul_right (D * (T + 1)^2 * U^2)
    (Nat.mul_le_mul_left 10000000 hPushPlus)
  simpa only [timeRuler, D, U, T, Nat.mul_assoc] using hScaled

/-- Reanalyze the same actual simulator using a constant time polynomial.
The machine itself has not changed or acquired an input-dependent program. -/
theorem combined_runsTo_pointwise (p : Program) (w : Polynomial ℕ)
    (input output : List ℕ) (t : ℕ)
    (hFits : Lax759944Proofs.Legacy.RamPolytime.FitsInWords
      (w.eval (bitSize input)) ((input.length::input)++output))
    (hRun : RunsTo (simulationWordWidth w input) p (input.length::input) output t) :
    ∃ steps≤timeRuler p w (bitSize input) t,
      ((fun o=>o.bind (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl w)))^[steps])
        (some (mapLabelCfg embedInputCombined
          (fullInputCfg (.inl (.inl .scan))
            (default : WrapperState (programArgumentBound p))
            (inputWidthInitialStacks (encode input))))) =
      some ⟨none,default,wrapperCoreStacks (fun _=>[]) [] (encode output)⟩ := by
  obtain ⟨steps,hTime,hMachine⟩:=combined_runsTo_bounded p w (C t) input output t
    hFits (by simp) hRun
  exact ⟨steps,hTime.trans (by simpa using timePolynomial_le p w (C t) (bitSize input)),hMachine⟩

end FairDivision.Optimization.UniformRamSimulationTime
