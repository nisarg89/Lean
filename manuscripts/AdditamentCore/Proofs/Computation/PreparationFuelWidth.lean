import AdditamentCore.Proofs.Computation.PreparationWidth

/-! Accumulate the exact one-pass arithmetic envelope through the preparation fuel. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming EF1FPO.V5RamSize

variable {n m : ℕ}

theorem preparationFuelArithmetic_of_passEnvelope (E : RationalElection n m) (q δ : ℚ)
    {L priceHeight : ℕ}
    (passEnvelope : ∀ (U : RationalSearchState n m) {D G A : ℕ},
      0<D → D≤2^G → U.amountEnvelope D A → U.PreparedAmounts E q → (n : ℚ)<U.capCost E q →
      let H := preparationStepHeight n m L priceHeight
      PreparationPassArithmetic
        (fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight 1 G A) E q δ U ∧
      ∀ d, mostUnderfunded E q U = some d →
        ∃ D', 0<D' ∧ D'≤2^(G+n*H) ∧ (rationalPreparationPass E q δ d U).1.amountEnvelope D' (A+n*H))
    (S : RationalSearchState n m) (fuel : ℕ) {D G A : ℕ}
    (hD : 0<D) (hG : D≤2^G) (hS : S.amountEnvelope D A)
    (hValid : S.PreparedAmounts E q) (hGap : (n : ℚ)<S.capCost E q) :
    let H := preparationStepHeight n m L priceHeight
    PreparationFuelArithmetic
      (fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight fuel G A) E q δ fuel S ∧
    ∀ d T, rationalPrepare E q δ fuel S = some (d,T) →
      ∃ D', 0<D' ∧ D'≤2^(G+fuel*n*H) ∧ T.amountEnvelope D' (A+fuel*n*H) := by
  intro H
  induction fuel generalizing S D G A with
  | zero =>
    refine ⟨True.intro,?_⟩
    intro d T h
    simp [rationalPrepare] at h
  | succ fuel ih =>
    obtain ⟨hNow,hResult⟩ := passEnvelope S (G:=G) (A:=A) hD hG hS hValid hGap
    let W := fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight (fuel+1) G A
    have hFirst : preparationScalarBits n m L priceHeight 1 G A ≤
        preparationScalarBits n m L priceHeight (fuel+1) G A := by
      have hCount : 0+1*n ≤ (fuel+1)*n := by
        simpa only [Nat.zero_add,Nat.one_mul] using
          (Nat.mul_le_mul_right n (show 1 ≤ fuel+1 by omega))
      simpa only [Nat.zero_mul,Nat.add_zero] using
        preparationScalarBits_shift n m L priceHeight 0 1 (fuel+1) G A hCount
    have hOne : PreparationFuelArithmetic
        (fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight 1 G A) E q δ 1 S :=
      ⟨hNow,fun _ _ _ => True.intro⟩
    have hHead : PreparationPassArithmetic W E q δ S :=
      (preparationFuelArithmetic_mono hOne (fun _ hx => hx.trans hFirst)).1
    have hTail (d : Fin m) (hMost : mostUnderfunded E q S = some d) :
        let U := (rationalPreparationPass E q δ d S).1
        PreparationFuelArithmetic
          (fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight fuel (G+n*H) (A+n*H))
          E q δ fuel U ∧
        ∀ c T, rationalPrepare E q δ fuel U = some (c,T) →
          ∃ D', 0<D' ∧ D'≤2^(G+n*H+fuel*n*H) ∧ T.amountEnvelope D' (A+n*H+fuel*n*H) := by
      intro U
      obtain ⟨c,hc,_⟩ := hNow.positive
      obtain ⟨d',hd',hD',_⟩ := mostUnderfunded_spec E q S ⟨c,hc⟩
      have hSame : d' = d := Option.some.inj (hD'.symm.trans hMost)
      have hd : d ∈ S.selected := hSame ▸ hd'
      have hP := rationalPreparationPass_preserves (δ:=δ) hValid hd
      have hCap : (n : ℚ)<U.capCost E q := by
        unfold RationalSearchState.capCost
        rw [hP.1]
        exact hGap
      obtain ⟨D',hD',hSize,hEnv⟩ := hResult d hMost
      exact ih U (G:=G+n*H) (A:=A+n*H) hD' hSize hEnv hP.2.1 hCap
    refine ⟨⟨hHead,?_⟩,?_⟩
    · intro d hMost _
      have hCount : n+fuel*n ≤ (fuel+1)*n := by rw [Nat.succ_mul]; omega
      have hWidth := preparationScalarBits_shift n m L priceHeight n fuel (fuel+1) G A hCount
      exact preparationFuelArithmetic_mono (hTail d hMost).1 (fun _ hx => hx.trans hWidth)
    · intro d T h
      cases hMost : mostUnderfunded E q S with
      | none => simp [rationalPrepare,hMost] at h
      | some c =>
        cases hPass : rationalPreparationPass E q δ c S with
        | mk U done =>
          cases done with
          | true =>
            simp [rationalPrepare,hMost,hPass] at h
            obtain ⟨_,rfl⟩ := h
            obtain ⟨D',hD',hSize,hEnv⟩ := hResult c hMost
            have hBound : n*H ≤ (fuel+1)*n*H := by
              apply Nat.mul_le_mul_right
              rw [Nat.succ_mul]
              omega
            change D' ≤ 2^(G+n*H) at hSize
            refine ⟨D',hD',hSize.trans (Nat.pow_le_pow_right (by decide)
              (Nat.add_le_add_left hBound G)),?_⟩
            intro i e
            have hNew := (hEnv i e).mono (dvd_refl D') (Nat.add_le_add_left hBound A)
            simpa only [hPass] using hNew
          | false =>
            have hRest : rationalPrepare E q δ fuel U = some (d,T) := by
              simpa [rationalPrepare,hMost,hPass] using h
            have hRest' : rationalPrepare E q δ fuel (rationalPreparationPass E q δ c S).1 = some (d,T) := by
              simpa only [hPass] using hRest
            obtain ⟨D',hD',hSize,hEnv⟩ := (hTail c hMost).2 d T hRest'
            have hG' : G+n*H+fuel*n*H = G+(fuel+1)*n*H := by ring
            have hA' : A+n*H+fuel*n*H = A+(fuel+1)*n*H := by ring
            exact ⟨D',hD',hG' ▸ hSize,hA' ▸ hEnv⟩

/-- Relate the verified machine pass widths to the current rational payment envelope. -/
theorem preparationFuelArithmetic_of_envelope (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (fuel : ℕ) {L D G A priceHeight : ℕ}
    (hL : E.inputBits+1 ≤ L) (hD : 0<D) (hG : D ≤ 2^G) (hS : S.amountEnvelope D A)
    (hValid : S.PreparedAmounts E q) (hGap : (n:ℚ) < S.capCost E q)
    (hPrice : ∀ c, Height priceHeight (q*E.cost c)) (hDelta : Height priceHeight δ) :
    let H := preparationStepHeight n m L priceHeight
    PreparationFuelArithmetic
      (fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight fuel G A) E q δ fuel S ∧
    ∀ d T, rationalPrepare E q δ fuel S = some (d,T) →
      ∃ D', 0<D' ∧ D' ≤ 2^(G+fuel*n*H) ∧ T.amountEnvelope D' (A+fuel*n*H) := by
  let passEnvelope := fun (U : RationalSearchState n m) {D G A : ℕ}
      (hDP : 0<D) (hGD : D≤2^G) (hAmounts : U.amountEnvelope D A)
      (hWell : U.PreparedAmounts E q) (hOver : (n : ℚ)<U.capCost E q) =>
    preparationPassEnvelope E q δ U hL hDP hGD hAmounts hWell hOver hPrice hDelta
  exact preparationFuelArithmetic_of_passEnvelope E q δ (L:=L) (priceHeight:=priceHeight)
    passEnvelope S fuel hD hG hS hValid hGap

end AdditamentPB.SearchRAM
