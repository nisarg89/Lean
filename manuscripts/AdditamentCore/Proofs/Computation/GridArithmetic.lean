import AdditamentCore.Proofs.Computation.GridRAM
import AdditamentCore.Proofs.Computation.OrdinaryArithmeticRAM

/-! Common-denominator growth and intermediate scalar widths across one removal grid. -/

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming EF1FPO.V5RamSize
open scoped BigOperators

variable {n m : ℕ}

def gridReserveHeight (L J : ℕ) : ℕ :=
  (L + 1) + (2 * (J + 1) + L) + 1 + L + 1

def gridRatBits (n m L J G A H : ℕ) : ℕ :=
  let R := gridReserveHeight L J
  let C := clippingCoefficientHeight m R
  let G' := G + (J*m+1)*(n*(C+L))
  let A' := A + (J*m+1)*(C+m+1)
  clipRowBits m R G' A' + (3+2*(G'+A'+n+H))

theorem MovingOfferSafe.weaken {P P' : ℚ → Prop} {E : RationalElection n m}
    {S : RationalSearchState n m} {d c : Fin m} {time : ℚ} {i : Fin n}
    (h : MovingOfferSafe P E S d c time i) (imp : ∀ x, P x → P' x) :
    MovingOfferSafe P' E S d c time i := by
  refine ⟨imp _ h.product,imp _ h.difference,imp _ h.clamp,imp _ h.reserve,?_,imp _ h.result⟩
  intro q δ s hEnc hU hA hR
  have hC := h.clip q δ s hEnc hU hA hR
  refine ⟨imp _ hC.zero,imp _ hC.one,?_,imp _ hC.numerator,imp _ hC.denominator,imp _ hC.result⟩
  intro j hj hSelected huj
  obtain ⟨hr,hReserve,hInner,hFree,hSat⟩ := hC.inner j hj hSelected huj
  exact ⟨imp _ hr,imp _ hReserve,
    fun k hk => ⟨imp _ (hInner k hk).1,imp _ (hInner k hk).2⟩,imp _ hFree,imp _ hSat⟩

theorem movingOfferColumn_envelope (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) {T D A : ℕ}
    (hT : Height T time) (hS : S.amountEnvelope D A) :
    let L := (E.inputBits+1)+(T+E.inputBits)+1+E.inputBits+1
    let C := clippingCoefficientHeight m L
    ∃ K, 0<K ∧ K ≤ 2^(n*(C+E.inputBits)) ∧
      (∀ i, RationalEnvelope (K*D) (A+C+m+1) (rationalMovingOffer E d time S i c)) ∧
      (∀ j, RationalEnvelope (K*D) (A+C+m+1+n) (movingOfferPrefix E S d c time j)) := by
  classical
  intro L C
  have hIndividual (i : Fin n) : ∃ K, 0<K ∧ K ≤ 2^(C+E.inputBits) ∧
      RationalEnvelope (K*D) (A+C+m+1) (rationalMovingOffer E d time S i c) :=
    rationalMovingOffer_envelope E S d c i hT hS
  choose K hK hB hE using hIndividual
  obtain ⟨F,hF,hFB,hFDiv⟩ := common_factor_of_finite K (fun i => ⟨hK i,hB i⟩)
  have hAll (i : Fin n) : RationalEnvelope (F*D) (A+C+m+1) (rationalMovingOffer E d time S i c) :=
    (hE i).mono (Nat.mul_dvd_mul (hFDiv i) (dvd_refl D)) le_rfl
  refine ⟨F,hF,by simpa only [Fintype.card_fin] using hFB,hAll,?_⟩
  intro j
  let rows := Finset.univ.filter (fun i : Fin n => i.val < j)
  have hCard : rows.card ≤ n := by simpa using Finset.card_le_univ rows
  exact (RationalEnvelope.sum rows (fun i => rationalMovingOffer E d time S i c)
    (fun i _ => hAll i)).mono (dvd_refl _) (by omega)

theorem MovingStepSafe.of_envelope (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (time nextTime : ℚ)
    {T D G A H : ℕ} (hT : Height T time) (hNext : Height T nextTime)
    (hD : 0<D) (hDG : D≤2^G) (hS : S.amountEnvelope D A)
    (hCap : ∀ c, Height H (q*E.cost c)) :
    let L := (E.inputBits+1)+(T+E.inputBits)+1+E.inputBits+1
    let C := clippingCoefficientHeight m L
    let G' := G+n*(C+E.inputBits)
    let A' := A+C+m+1
    MovingStepSafe (fun x => RAM.ratBits x ≤ clipRowBits m L G' A'+(3+2*(G'+A'+n+H)))
      E q S d time nextTime := by
  intro L C G' A'
  let B := clipRowBits m L G' A'+(3+2*(G'+A'+n+H))
  let P := fun x => RAM.ratBits x ≤ B
  have hOrigBits : clipRowBits m L G A ≤ B := by
    have hg : G ≤ G' := by dsimp [G']; omega
    have ha : A ≤ A' := by dsimp [A']; omega
    unfold B clipRowBits
    omega
  have hClipBits : clipRowBits m L G' A' ≤ B := by dsimp [B]; omega
  have hCapBits : 3+2*H ≤ B := by dsimp [B]; omega
  have hSumBits : 3+2*(A'+n+G') ≤ B := by dsimp [B]; omega
  have hOffers : MovingCandidatesSafe P E q S d nextTime := by
    constructor
    · intro c
      exact (hCap c).ratBits.trans hCapBits
    · intro c _ _ i
      exact (MovingOfferSafe.of_envelope E S d c nextTime i hNext hD hDG hS).weaken
        (fun _ hs => hs.trans hOrigBits)
    · intro c _ _ j _
      obtain ⟨K,hK,hKB,_,hSums⟩ := movingOfferColumn_envelope E S d c nextTime hNext hS
      have hDen : K*D ≤ 2^G' := by
        dsimp only [G']
        rw [Nat.add_comm G,pow_add]
        exact Nat.mul_le_mul hKB hDG
      exact (ratBits_of_dvd_and_abs (Nat.mul_pos hK hD) (hSums j).1 hDen (hSums j).2).trans hSumBits
  refine ⟨hOffers,?_⟩
  cases hc : movingGridChoice E q S d nextTime with
  | none => trivial
  | some c =>
    intro U _ hOther hMixed i
    obtain ⟨K,hK,hKB,hCells,_⟩ := movingOfferColumn_envelope E S d c time hT hS
    have hDen : K*D ≤ 2^G' := by
      dsimp only [G']
      rw [Nat.add_comm G,pow_add]
      exact Nat.mul_le_mul hKB hDG
    have hOld (j : Fin n) (x : Fin m) : RationalEnvelope (K*D) A' (S.amount j x) :=
      (hS j x).mono ⟨K,Nat.mul_comm _ _⟩ (by dsimp [A']; omega)
    have hU : U.amountEnvelope (K*D) A' := by
      intro j x
      by_cases hxc : x=c
      · subst x
        rcases hMixed j with he | he
        · exact he.symm ▸ hOld j c
        · exact he.symm ▸ hCells j
      · exact (hOther j x hxc).symm ▸ hOld j x
    exact (MovingOfferSafe.of_envelope E U d c time i hT (Nat.mul_pos hK hD) hDen hU).weaken
      (fun _ h => h.trans hClipBits)

theorem gridPrefix_growth (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (J steps : ℕ) (hsteps : steps ≤ J) :
    let C := clippingCoefficientHeight m (gridReserveHeight E.inputBits J)
    S.growth (gridPrefix E q S d J steps)
      (steps*(m*(n*(C+E.inputBits)))) (steps*(m*(C+m+1))) := by
  intro C D A hS
  let before := erasedGridState S d
  let advance := fun (Q : RationalSearchState n m) (j : ℕ) =>
    rationalMovingAdds E q d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) m Q
  have hStep (Q : RationalSearchState n m) (j : ℕ) (hj : j < steps) :
      Q.growth (advance Q j) (m*(n*(C+E.inputBits))) (m*(C+m+1)) := by
    have hTime : Height (2*(J+1)) ((j : ℚ)/J) := gridTime_height (hj.le.trans hsteps)
    intro D' A' hQ
    exact rationalMovingAdds_growth E q d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) m Q hTime hQ
  have hFold : before.growth (gridPrefix E q S d J steps)
      ((List.range steps).length*(m*(n*(C+E.inputBits))))
      ((List.range steps).length*(m*(C+m+1))) :=
    RationalSearchState.foldl_growth (List.range steps) advance (fun j => j < steps)
      (fun _ h => List.mem_range.mp h) _ _ hStep before
  have hBefore : before.amountEnvelope D A := by
    intro i c
    change RationalEnvelope D A (if c=d then 0 else S.amount i c)
    split
    · exact RationalEnvelope.zero _ _
    · exact hS i c
  simpa only [List.length_range] using hFold hBefore

theorem gridStep_amount_envelope (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (J j r : ℕ) {D G A : ℕ}
    (hj : j < J) (hr : r ≤ m) (hD : 0<D) (hDG : D≤2^G)
    (hS : S.amountEnvelope D A) :
    let C := clippingCoefficientHeight m (gridReserveHeight E.inputBits J)
    ∃ D', 0<D' ∧ D' ≤ 2^(G+J*m*(n*(C+E.inputBits))) ∧
      RationalSearchState.amountEnvelope
        (rationalMovingAdds E q d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) r (gridPrefix E q S d J j))
        D' (A+J*m*(C+m+1)) := by
  intro C
  let P := gridPrefix E q S d J j
  let Q := rationalMovingAdds E q d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) r P
  let R := n*(C+E.inputBits)
  let M := C+m+1
  have hBefore : S.growth P (j*(m*R)) (j*(m*M)) :=
    gridPrefix_growth E q S d J j hj.le
  have ht : Height (2*(J+1)) ((j : ℚ)/J) := gridTime_height hj.le
  have hAfter : P.growth Q (r*R) (r*M) :=
    rationalMovingAdds_growth E q d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) r P ht
  have hRun : S.growth Q ((j*m+r)*R) ((j*m+r)*M) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc j m R,Nat.mul_assoc j m M]
    intro D A hS
    exact RationalSearchState.growth_trans hBefore hAfter hS
  have hCount : j*m+r ≤ J*m := by
    calc
      _ ≤ j*m+m := Nat.add_le_add_left hr _
      _ = (j+1)*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
  have hK : (j*m+r)*R ≤ (J*m)*R := Nat.mul_le_mul_right _ hCount
  have hA : (j*m+r)*M ≤ (J*m)*M := Nat.mul_le_mul_right _ hCount
  obtain ⟨K,hK',hKBound,hQ⟩ := RationalSearchState.growth_mono hRun hK hA hS
  refine ⟨K*D,Nat.mul_pos hK' hD,?_,hQ⟩
  change K*D ≤ 2^(G+(J*m)*R)
  rw [Nat.add_comm G,pow_add]
  exact Nat.mul_le_mul hKBound hDG

set_option maxHeartbeats 1200000 in
theorem RemoveGridSafe.of_envelope (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (J : ℕ) {D G A H : ℕ}
    (hD : 0<D) (hDG : D≤2^G) (hS : S.amountEnvelope D A)
    (hCap : ∀ c, Height H (q*E.cost c)) :
    RemoveGridSafe (fun x => RAM.ratBits x ≤ gridRatBits n m E.inputBits J G A H) E q S d J := by
  let T := 2*(J+1)
  let L := gridReserveHeight E.inputBits J
  let C := clippingCoefficientHeight m L
  let R := n*(C+E.inputBits)
  let M := C+m+1
  let budget := gridRatBits n m E.inputBits J G A H
  have hT : T ≤ L := by dsimp [T,L,gridReserveHeight]; omega
  have hTimeCost : 3+2*T ≤ budget := by
    dsimp [budget,gridRatBits,clipRowBits]
    change 3+2*T ≤
      3+2*(G+(J*m+1)*R+(A+(J*m+1)*M)+m*L+4*L+2*C+m+2) +
        (3+2*(G+(J*m+1)*R+(A+(J*m+1)*M)+n+H))
    omega
  constructor
  · intro j hj
    have hCurrent : Height T ((j : ℚ)/J) := gridTime_height hj.le
    have hSucc : Height T ((Nat.succ j : ℚ)/J) := gridTime_height (Nat.succ_le_of_lt hj)
    have hNat : Height T (Nat.succ j : ℚ) := by
      have hJT : J ≤ T := by dsimp [T]; omega
      simp only [Height,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
      exact ⟨(Nat.succ_le_of_lt hj).trans ((Nat.lt_two_pow_self (n:=J)).le.trans
        (Nat.pow_le_pow_right (by decide) hJT)),Nat.one_le_pow _ _ (by decide)⟩
    exact ⟨hCurrent.ratBits.trans hTimeCost,hNat.ratBits.trans hTimeCost,hSucc.ratBits.trans hTimeCost⟩
  · intro j hj r hr
    obtain ⟨D',hD',hSize,hAmounts⟩ := gridStep_amount_envelope E q S d J j r hj hr.le hD hDG hS
    have hCurrent : Height T ((j : ℚ)/J) := gridTime_height hj.le
    have hSucc : Height T ((Nat.succ j : ℚ)/J) := gridTime_height (Nat.succ_le_of_lt hj)
    have hG : G+(J*m+1)*R = (G+J*m*R)+R := by ring
    have hA : A+(J*m+1)*M = (A+J*m*M)+M := by ring
    unfold gridRatBits
    change MovingStepSafe (fun x => RAM.ratBits x ≤
      clipRowBits m L (G+(J*m+1)*R) (A+(J*m+1)*M) +
        (3+2*((G+(J*m+1)*R)+(A+(J*m+1)*M)+n+H))) E q
      (rationalMovingAdds E q d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) r (gridPrefix E q S d J j))
      d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J)
    have hAssoc : (A+J*m*M)+M = A+J*m*M+C+m+1 := by
      simp only [M,Nat.add_assoc]
    rw [hG,hA,hAssoc]
    exact MovingStepSafe.of_envelope E q
      (rationalMovingAdds E q d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) r (gridPrefix E q S d J j))
      d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) (T:=T) (D:=D') (G:=G+J*m*R) (A:=A+J*m*M) (H:=H)
      hCurrent hSucc hD' hSize hAmounts hCap
  · intro i
    have hPrefix : S.growth (gridPrefix E q S d J J) ((J*m)*R) ((J*m)*M) := by
      rw [Nat.mul_assoc J m R,Nat.mul_assoc J m M]
      intro D A hS
      exact gridPrefix_growth E q S d J J le_rfl hS
    obtain ⟨K,hK,hKBound,hAmounts⟩ := hPrefix hS
    have hDen : K*D ≤ 2^(G+(J*m+1)*R) := by
      have hMid : K*D ≤ 2^(G+J*m*R) := by
        rw [Nat.add_comm G,pow_add]
        exact Nat.mul_le_mul hKBound hDG
      apply hMid.trans
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul]
      omega
    let Q := gridPrefix E q S d J J
    have hPay (c : Fin m) : RationalEnvelope (K*D) (A+(J*m+1)*M) (Q.amount i c) :=
      (hAmounts i c).mono (dvd_refl _) (by rw [Nat.add_mul]; omega)
    have hLarge : E.inputBits+1 ≤ L := by dsimp [L,gridReserveHeight]; omega
    have hReserve : Height L (E.reserveSize Q.selected i) :=
      (E.reserveSize_height Q.selected i).mono hLarge
    have hClip := ClippingRowSafe.of_envelope Q.selected (E.utility i) (Q.amount i)
      (E.reserveSize Q.selected i) (Nat.mul_pos hK hD) hDen hReserve
      (fun c => ⟨E.utility_nonneg i c,E.utility_le_one i c,
        (E.utility_height i c).mono ((Nat.le_succ _).trans hLarge)⟩) hPay
    exact hClip.weaken (fun _ h => h.trans (Nat.le_add_right _ _))

theorem MovingStepSafe.weaken {P P' : ℚ → Prop}
    {E : RationalElection n m} {q : ℚ} {S : RationalSearchState n m} {d : Fin m} {time nextTime : ℚ}
    (h : MovingStepSafe P E q S d time nextTime) (imp : ∀ x, P x → P' x) :
    MovingStepSafe P' E q S d time nextTime := by
  refine ⟨⟨fun c => imp _ (h.1.cap c),
    fun c hcd hcm i => (h.1.offer c hcd hcm i).weaken imp,
    fun c hcd hcm j hj => imp _ (h.1.prefixes c hcd hcm j hj)⟩,?_⟩
  cases hc : movingGridChoice E q S d nextTime with
  | none => trivial
  | some c =>
    intro U hU hOther hMix i
    have hOld : MovingInsertSafe P E S d c time := by simpa only [hc] using h.2
    exact (hOld U hU hOther hMix i).weaken imp

theorem RemoveGridSafe.weaken {P P' : ℚ → Prop}
    {E : RationalElection n m} {q : ℚ} {S : RationalSearchState n m} {d : Fin m} {J : ℕ}
    (h : RemoveGridSafe P E q S d J) (imp : ∀ x, P x → P' x) :
    RemoveGridSafe P' E q S d J := by
  refine ⟨?_,fun j hj r hr => (h.moves j hj r hr).weaken imp,
    fun i => (h.finalClip i).weaken imp⟩
  intro j hj
  obtain ⟨hTime,hIndex,hNext⟩ := h.clock j hj
  exact ⟨imp _ hTime,imp _ hIndex,imp _ hNext⟩

end AdditamentPB.SearchRAM
