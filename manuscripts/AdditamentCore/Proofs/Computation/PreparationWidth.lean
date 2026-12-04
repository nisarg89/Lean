import AdditamentCore.Proofs.Computation.PreparationPassRAM
import AdditamentCore.Proofs.Computation.ArithmeticRAM

/-! Polynomial scalar widths for the executable preparation passes. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming EF1FPO.V5RamSize

variable {n m : ℕ}

/-- Per-row allowance for the common denominator and absolute-value exponents. -/
def preparationStepHeight (n m L priceHeight : ℕ) : ℕ :=
  10*(clippingCoefficientHeight m L+priceHeight+n*m*L+L+n+m+1)

/-- Scalar bits through the last reachable preparation pass, including the demand scan. -/
def preparationScalarBits (n m L priceHeight fuel G A : ℕ) : ℕ :=
  3+2*(G+A+(2*fuel*n+n+3)*preparationStepHeight n m L priceHeight)

theorem preparationScalarBits_shift (n m L priceHeight done remaining total G A : ℕ)
    (hCount : done+remaining*n ≤ total*n) :
    preparationScalarBits n m L priceHeight remaining (G+done*preparationStepHeight n m L priceHeight)
      (A+done*preparationStepHeight n m L priceHeight) ≤
      preparationScalarBits n m L priceHeight total G A := by
  let H := preparationStepHeight n m L priceHeight
  have hEq : G+done*H+(A+done*H)+(2*remaining*n+n+3)*H =
      G+A+(2*(done+remaining*n)+n+3)*H := by ring
  unfold preparationScalarBits
  rw [show (preparationStepHeight n m L priceHeight) = H from rfl,hEq]
  have hFactor : 2*(done+remaining*n)+n+3 ≤ 2*total*n+n+3 := by
    have h := Nat.mul_le_mul_left 2 hCount
    rw [← Nat.mul_assoc] at h
    omega
  gcongr

private theorem localPrepWidth_lift (n m L priceHeight fuel G A : ℕ) {x : ℚ}
    (hx : RAM.ratBits x ≤ 3+2*(G+A+preparationStepHeight n m L priceHeight)) :
    RAM.ratBits x ≤ preparationScalarBits n m L priceHeight fuel G A := by
  let H := preparationStepHeight n m L priceHeight
  have h : 1 ≤ 2*fuel*n+n+3 := by omega
  have hm : H ≤ (2*fuel*n+n+3)*H := by
    simpa only [one_mul] using Nat.mul_le_mul_right H h
  exact hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hm (G+A))) 3)

theorem preparationRateEnvelope (E : RationalElection n m) (S : RationalSearchState n m)
    (d : Fin m) (i : Fin n) {L D A : ℕ} (hL : E.inputBits ≤ L) (hS : S.amountEnvelope D A) :
    ∃ K, 0 < K ∧ K ≤ 2^clippingCoefficientHeight m L ∧
      RationalEnvelope (K*D) (A+clippingCoefficientHeight m L+m+1) (rationalTargetRate E S d i) := by
  by_cases hx : 0 < E.utility i d
  · rw [rationalTargetRate,if_pos hx]
    exact rationalClipScanRate_envelope (S.selected.erase d) (E.utility i) (S.amount i) (E.utility i d)
      ((E.utility_height i d).mono hL) (fun c _ => ⟨E.utility_nonneg i c,(E.utility_height i c).mono hL⟩)
      (fun c _ => hS i c)
  · rw [rationalTargetRate,if_neg hx]
    exact ⟨1,by decide,Nat.one_le_pow _ _ (by decide),RationalEnvelope.zero _ _⟩

private theorem targetClipArithmetic_of_bits (P : ℚ → Prop) (E : RationalElection n m)
    (q δ : ℚ) (S : RationalSearchState n m) (i : Fin n) (d : Fin m)
    {L D G A : ℕ} (hL : E.inputBits ≤ L) (hD : 0<D) (hG : D ≤ 2^G) (hS : S.amountEnvelope D A)
    (hAccept : ∀ x, RAM.ratBits x ≤ clipRowBits m L G A → P x)
    (hProduct : P (E.utility i d*rationalTargetRate E S d i)) :
    TargetClipArithmetic P E q δ S i d := by
  refine ⟨?_,hProduct⟩
  intro v hv hAddr hReserve
  let w := rowClipMemory v
  have hU : w.index ClipRAM.Address.utilityBase = v.index Address.utilityRow := by simp [w,rowClipMemory]
  have hS' : w.index ClipRAM.Address.selectedBase = v.index Address.selectedBase := by simp [w,rowClipMemory]
  have hP : w.index ClipRAM.Address.payBase = v.index Address.amountRow := by simp [w,rowClipMemory]
  have hReserve' : w.data ClipRAM.Scalar.reserve = E.utility i d := hReserve
  have hRow : ClipRAM.EncodedRow w (S.selected.erase d) (E.utility i) (S.amount i) := by
    constructor
    · intro c
      unfold ClipRAM.rowUtility
      rw [hU,hAddr.utility]
      exact hv.utilities i c
    · intro c
      unfold ClipRAM.rowPayment
      rw [hP,hAddr.amount]
      exact hv.amounts i c
    · intro c
      unfold ClipRAM.rowSelected
      rw [hS',show w.data = v.data from rfl,hv.selected]
      by_cases hc : c ∈ S.selected.erase d <;> simp [hc]
  have hClip := ClippingRowSafe.of_envelope (S.selected.erase d) (E.utility i) (S.amount i)
    (E.utility i d) hD hG ((E.utility_height i d).mono hL)
    (fun c => ⟨E.utility_nonneg i c,E.utility_le_one i c,(E.utility_height i c).mono hL⟩) (hS i)
  change ClipRAM.ClipArithmetic P w m
  apply ClipRAM.ClipArithmetic.of_model P hRow (E.utility_nonneg i) (hAccept _ hClip.zero) (hAccept _ hClip.one)
    (fun c hc hcc => hAccept _ (hClip.ratio c hc hcc)) (fun c e hc hcc => hAccept _ (hClip.products c e hc hcc))
  · intro c hc hcu T
    rw [hReserve']
    exact hAccept _ (hClip.masses c hc hcu T)
  · intro T
    exact ⟨hAccept _ (hClip.paid T).1,hAccept _ (hClip.paid T).2⟩
  · intro T
    rw [hReserve']
    exact ⟨hAccept _ (hClip.free T).1,hAccept _ (hClip.free T).2⟩
  · rw [hReserve']
    exact hAccept _ hClip.rate

private theorem paidPrefix_envelope (S : RationalSearchState n m) (i : Fin n)
    (j : ℕ) {D A : ℕ} (hS : S.amountEnvelope D A) :
    RationalEnvelope D (A+j) (ordinaryPaidPrefixOf S i j) := by
  let f (d : ℕ) := if hd : d < m then
    if ⟨d,hd⟩ ∈ S.selected then S.amount i ⟨d,hd⟩ else 0 else 0
  have h (d : ℕ) : RationalEnvelope D A (f d) := by
    unfold f
    split
    · split
      · exact hS i _
      · exact RationalEnvelope.zero _ _
    · exact RationalEnvelope.zero _ _
  simpa only [Finset.card_range,ordinaryPaidPrefixOf,f] using
    RationalEnvelope.sum (Finset.range j) f (fun d _ => h d)

set_option maxHeartbeats 3000000 in
theorem preparationVoterEnvelope (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (i : Fin n) {L D G A priceHeight : ℕ}
    (hL : E.inputBits+1 ≤ L) (hD : 0<D) (hG : D ≤ 2^G) (hS : S.amountEnvelope D A)
    (hPrice : Height priceHeight (q*E.cost d)) :
    let H := preparationStepHeight n m L priceHeight
    (∃ D', 0<D' ∧ D' ≤ 2^(G+H) ∧
      (rationalVoterTransfer E q d (rationalTargetRate E S d i) S i).amountEnvelope D' (A+H)) ∧
    SupportingTransferArithmetic
      (fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight 0 G A) E q δ S i d := by
  let C := clippingCoefficientHeight m L
  let H := preparationStepHeight n m L priceHeight
  let Safe := fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight 0 G A
  let rate := rationalTargetRate E S d i
  have hL' : E.inputBits ≤ L := by omega
  obtain ⟨K,hK,hKG,hRate⟩ := preparationRateEnvelope E S d i hL' hS
  let D₀ := K*D
  let A₀ := A+C+m+1
  have hD₀ : 0<D₀ := Nat.mul_pos hK hD
  have hD₀G : D₀ ≤ 2^(C+G) := by
    rw [pow_add]
    exact Nat.mul_le_mul hKG hG
  have hRate' : RationalEnvelope D₀ A₀ rate := hRate
  have hState' : S.amountEnvelope D₀ A₀ :=
    fun j c => (hS j c).mono ⟨K,by dsimp [D₀]; ring⟩ (by dsimp [A₀]; omega)
  obtain ⟨U,hU,hUG,hUDiv⟩ := common_factor_of_finite (fun p : Fin n × Fin m => (E.utility p.1 p.2).den)
    (fun p => ⟨(E.utility p.1 p.2).den_pos,((E.utility_height p.1 p.2).mono hL').2⟩)
  simp only [Fintype.card_prod,Fintype.card_fin] at hUG
  let Q := n*m*L
  let D₁ := (q*E.cost d).den*U*D₀
  let G₁ := priceHeight+Q+(C+G)
  let B := A₀+priceHeight+n+m+4
  have hD₁ : 0<D₁ := Nat.mul_pos (Nat.mul_pos (q*E.cost d).den_pos hU) hD₀
  have hD₁G : D₁ ≤ 2^G₁ := by
    simp only [G₁,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hPrice.2 hUG) (by simpa only [pow_add] using hD₀G)
  have hIncG : G₁ ≤ G+H := by
    dsimp only [G₁,Q,H,preparationStepHeight,C]
    omega
  have hIncA : B ≤ A+H := by
    dsimp only [B,A₀,H,preparationStepHeight,C]
    omega
  have hDenStep (j : Fin n) (c : Fin m) : (E.utility j c).den ∣ U := hUDiv (j,c)
  have hShape := rationalVoterTransfer_intermediate_envelope E q d rate S i hState' hRate' hDenStep hPrice
  have hFinal := rationalVoterTransfer_envelope E q d rate S i hState' hRate' hDenStep hPrice
  have hH : H ≤ (n+3)*H := by
    simpa only [one_mul] using Nat.mul_le_mul_right H (show 1 ≤ n+3 by omega)
  have hFromBits (x : ℚ) (hx : RAM.ratBits x ≤ 3+2*(G+A+H)) : Safe x := by
    have hh : 3+2*(G+A+H) ≤ 3+2*(G+A+(n+3)*H) := by omega
    simpa only [Safe,preparationScalarBits,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,H] using hx.trans hh
  have hEnvelope {F g a : ℕ} {x : ℚ} (hF : 0<F) (hFg : F ≤ 2^g) (hX : RationalEnvelope F a x)
      (hBound : g+a ≤ G+A+H) : Safe x :=
    hFromBits x ((ratBits_of_dvd_and_abs hF hX.1 hFg hX.2).trans (by omega))
  have hSmall (x : ℚ) (hx : RationalEnvelope D₁ B x) : Safe x :=
    hEnvelope hD₁ hD₁G hx (by dsimp only [B,A₀,G₁,Q,H,preparationStepHeight,C]; omega)
  have hClipAccept (x : ℚ) (hx : RAM.ratBits x ≤ clipRowBits m L G A) : Safe x := by
    have hm : m*L ≤ n*m*L := by
      simpa only [one_mul] using Nat.mul_le_mul_right L (Nat.mul_le_mul_right m (show 1 ≤ n from E.voters_pos))
    apply hFromBits x (hx.trans ?_)
    dsimp only [clipRowBits,H,preparationStepHeight]
    omega
  have hUtilityVal : |E.utility i d| ≤ 1 := by
    rw [abs_of_nonneg (E.utility_nonneg i d)]
    exact E.utility_le_one i d
  have hTargetProduct : Safe (E.utility i d*rate) := by
    have hDenPos := Nat.mul_pos (E.utility i d).den_pos hD₀
    have hDen : (E.utility i d).den*D₀ ≤ 2^(L+(C+G)) := by
      rw [pow_add]
      exact Nat.mul_le_mul ((E.utility_height i d).mono hL').2 hD₀G
    exact hEnvelope hDenPos hDen (hRate'.mul_fixed_unit hUtilityVal)
      (by dsimp only [A₀,H,preparationStepHeight,C]; omega)
  have hClip := targetClipArithmetic_of_bits Safe E q δ S i d hL' hD hG hS hClipAccept hTargetProduct
  have hOrdPrefix (j : ℕ) (hj : j ≤ m) : Safe (ordinaryPaidPrefixOf S i j) :=
    hEnvelope hD hG (paidPrefix_envelope S i j hS) (by dsimp only [H,preparationStepHeight]; omega)
  have hOrdHeight : Height (B+G₁) (rationalUnspent S i) := by
    have hUnspent := hShape.1 (rationalUnspent S i) (by simp)
    exact height_of_dvd_and_abs hD₁ hUnspent.1 hD₁G hUnspent.2
  have hOrdRatio : Safe (rationalUnspent S i / E.reserveSize S.selected i) := by
    have hSmallR := (hOrdHeight.div ((E.reserveSize_height S.selected i).mono hL)).ratBits
    exact hFromBits _ (hSmallR.trans (by dsimp only [B,A₀,G₁,Q,H,preparationStepHeight,C]; omega))
  let paid := ∑ j, S.amount j d
  let deficit := q*E.cost d-paid
  let diff := E.utility i d*rate-S.amount i d
  let raise := min (max 0 deficit) (max 0 diff)
  let need := max 0 (raise-rationalUnspent S i)
  let raised : RationalSearchState n m := { S with
    selected := S.selected.erase d
    amount := Function.update S.amount i (Function.update (S.amount i) d (S.amount i d+raise)) }
  refine ⟨⟨D₁,hD₁,hD₁G.trans (Nat.pow_le_pow_right (by decide) hIncG),
    fun j c => (hFinal j c).mono (dvd_refl _) hIncA⟩,hClip,hOrdPrefix,hOrdRatio,?_,?_⟩
  · change ∀ x ∈ [rationalUnspent S i,diff,max 0 diff,deficit,max 0 deficit,raise,S.amount i d+raise,
        paid+raise,raise-rationalUnspent S i,need], Safe x
    intro x hx
    have hm : x ∈ [q*E.cost d,paid,deficit,max 0 deficit,diff,max 0 diff,raise,rationalUnspent S i,
        raise-rationalUnspent S i,need,paid+raise,S.amount i d+raise] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      tauto
    exact hSmall _ (hShape.1 x hm)
  · intro c hc
    change c ∈ S.selected.erase d at hc
    let source := fun e : Fin m => if e ∈ S.selected.erase d then
      max 0 (S.amount i e-E.utility i e*rate) else 0
    let used := ∑ e ∈ Finset.univ.filter (fun e : Fin m => e < c), source e
    let remaining := max 0 (need-used)
    let take := min (source c) remaining
    have hRaiseRow (a : Fin m) (ha : a ≠ d) : raised.amount i a = S.amount i a := by
      simp [raised,Function.update_of_ne ha]
    have hSource (e : Fin m) : availableSource E raised i rate e = source e := by
      by_cases he : e ∈ S.selected.erase d
      · have hn := (Finset.mem_erase.mp he).1
        have he' : e ∈ raised.selected := he
        simp only [availableSource,source,if_pos he,if_pos he',hRaiseRow e hn]
      · have he' : e ∉ raised.selected := he
        simp only [availableSource,source,if_neg he,if_neg he']
    have hPrev : previousSources E raised i rate c.val = used := by
      unfold previousSources used
      exact Finset.sum_congr rfl (fun e _ => hSource e)
    have hAt : raised.amount i c = S.amount i c := hRaiseRow c (Finset.mem_erase.mp hc).1
    have hSrc : max 0 (S.amount i c-E.utility i c*rate) = source c := (if_pos hc).symm
    have hStep : ∀ x ∈ [E.utility i c*rate,S.amount i c-E.utility i c*rate,source c,
        used,need-used,remaining,take,S.amount i c-take], RationalEnvelope D₁ B x := hShape.2 c
    have hRem := hStep remaining (by simp)
    have hTake := hStep take (by simp)
    let changePay := raised.amount i c-E.utility i c*rate
    let outstanding := max 0 (need-previousSources E raised i rate c.val)
    let withdraw := min (max 0 changePay) outstanding
    change ∀ x ∈ [E.utility i c*rate,changePay,max 0 changePay,withdraw,
      outstanding-withdraw,raised.amount i c-withdraw], Safe x
    dsimp only [changePay,outstanding,withdraw]
    rw [hAt,hPrev,hSrc]
    change ∀ x ∈ [E.utility i c*rate,S.amount i c-E.utility i c*rate,
      source c,take,remaining-take,S.amount i c-take], Safe x
    simp only [List.forall_mem_cons]
    exact ⟨hSmall _ (hStep _ (by simp)),hSmall _ (hStep _ (by simp)),hSmall _ (hStep _ (by simp)),
      hSmall _ hTake,hEnvelope hD₁ hD₁G (hRem.sub hTake)
        (by dsimp only [B,A₀,G₁,Q,H,preparationStepHeight,C]; omega),
      hSmall _ (hStep _ (by simp)),List.forall_mem_nil _⟩

private theorem targetClipArithmetic_mono {P Q : ℚ → Prop} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} {i : Fin n} {d : Fin m}
    (h : TargetClipArithmetic P E q δ S i d) (hPQ : ∀ x, P x → Q x) :
    TargetClipArithmetic Q E q δ S i d := by
  refine ⟨?_,hPQ _ h.2⟩
  intro v hv hAddr hReserve
  have hClip := h.1 v hv hAddr hReserve
  refine ⟨hPQ _ hClip.zero,hPQ _ hClip.one,?_,hPQ _ hClip.numerator,hPQ _ hClip.denominator,hPQ _ hClip.result⟩
  intro j hj hsel hu
  obtain ⟨hp,hq,hi,hf,hs⟩ := hClip.inner j hj hsel hu
  refine ⟨hPQ _ hp,hPQ _ hq,?_,hPQ _ hf,hPQ _ hs⟩
  intro i hi'
  exact ⟨hPQ _ (hi i hi').1,hPQ _ (hi i hi').2⟩

private theorem supportingTransferArithmetic_mono {P Q : ℚ → Prop} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} {i : Fin n} {d : Fin m}
    (h : SupportingTransferArithmetic P E q δ S i d) (hPQ : ∀ x, P x → Q x) :
    SupportingTransferArithmetic Q E q δ S i d := by
  obtain ⟨ht,hs,hr,hv,hw⟩ := h
  exact ⟨targetClipArithmetic_mono ht hPQ,fun j hj => hPQ _ (hs j hj),hPQ _ hr,
    fun x hx => hPQ x (hv x hx),fun c hc x hx => hPQ x (hw c hc x hx)⟩

private theorem preparationPassArithmetic_mono {P Q : ℚ → Prop} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (h : PreparationPassArithmetic P E q δ S) (hPQ : ∀ x, P x → Q x) :
    PreparationPassArithmetic Q E q δ S :=
  ⟨h.positive,fun c => hPQ _ (h.caps c),fun c j hj => hPQ _ (h.paid c j hj),fun c => hPQ _ (h.deficits c),
    fun d hd i => targetClipArithmetic_mono (h.target d hd i) hPQ,
    fun d hd j hj => hPQ _ (h.demand d hd j hj),fun d hd => hPQ _ (h.guard d hd),
    fun d hd i => supportingTransferArithmetic_mono (h.transfer d hd i) hPQ⟩

theorem preparationFuelArithmetic_mono {P Q : ℚ → Prop} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} {fuel : ℕ} (h : PreparationFuelArithmetic P E q δ fuel S)
    (hPQ : ∀ x, P x → Q x) : PreparationFuelArithmetic Q E q δ fuel S := by
  induction fuel generalizing S with
  | zero => trivial
  | succ k ih =>
    exact ⟨preparationPassArithmetic_mono h.1 hPQ,fun d hd hfalse => ih (h.2 d hd hfalse)⟩

private theorem positiveDeficit_of_gap (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (hValid : S.PreparedAmounts E q) (hGap : (n:ℚ) < S.capCost E q) :
    ∃ c ∈ S.selected, 0 < q*E.cost c-∑ i, S.amount i c := by
  by_contra! h
  have hTotal : (∑ c ∈ S.selected, ∑ i, S.amount i c) ≤ n := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin n, (1:ℚ) := Finset.sum_le_sum fun i _ => sub_nonneg.mp (hValid.unspent i)
      _ = _ := by simp
  have hCaps : S.capCost E q ≤ ∑ c ∈ S.selected, ∑ i, S.amount i c := by
    unfold RationalSearchState.capCost
    exact Finset.sum_le_sum (fun c hc => sub_nonpos.mp (h c hc))
  exact (not_lt_of_ge (hCaps.trans hTotal)) hGap

private theorem targetPaidPrefix_envelope (S : RationalSearchState n m) (d : Fin m) (i : ℕ)
    {D A : ℕ} (hS : S.amountEnvelope D A) : RationalEnvelope D (A+n) (targetPaidPrefix S d i) := by
  let T := Finset.univ.filter (fun j : Fin n => j.val < i)
  have hCard : T.card ≤ n := by simpa using Finset.card_le_univ T
  exact (RationalEnvelope.sum T (fun i => S.amount i d) (fun i _ => hS i d)).mono (dvd_refl _) (by omega)

private theorem targetDemandPrefix_bits (E : RationalElection n m) (S : RationalSearchState n m)
    (d : Fin m) {L D G A priceHeight : ℕ} (hL : E.inputBits ≤ L) (hD : 0<D) (hG : D ≤ 2^G)
    (hS : S.amountEnvelope D A) (j : ℕ) :
    RAM.ratBits (targetDemandPrefix E S d j) ≤ preparationScalarBits n m L priceHeight 0 G A := by
  let C := clippingCoefficientHeight m L
  let H := preparationStepHeight n m L priceHeight
  choose K hK hKB hRate using fun i : Fin n => preparationRateEnvelope E S d i hL hS
  let f (i : Fin n) := (E.utility i d).den*K i
  obtain ⟨U,hU,hUB,hUD⟩ := common_factor_of_finite f (fun i => by
    refine ⟨Nat.mul_pos (E.utility i d).den_pos (hK i),?_⟩
    rw [pow_add]
    exact Nat.mul_le_mul ((E.utility_height i d).mono hL).2 (hKB i))
  rw [Fintype.card_fin] at hUB
  let value (i : Fin n) := E.utility i d*rationalTargetRate E S d i
  have hTerm (i : Fin n) : RationalEnvelope (U*D) (A+C+m+1) (value i) := by
    have hUtil : |E.utility i d| ≤ 1 := by
      rw [abs_of_nonneg (E.utility_nonneg i d)]
      exact E.utility_le_one i d
    have hProd := (hRate i).mul_fixed_unit hUtil
    have hProd' : RationalEnvelope (f i*D) (A+C+m+1) (value i) := by
      simpa only [f,value,Nat.mul_assoc,C] using hProd
    exact hProd'.mono (Nat.mul_dvd_mul (hUD i) (dvd_refl _)) le_rfl
  let voters := Finset.univ.filter (fun i : Fin n => i.val < j)
  have hCard : voters.card ≤ n := by simpa using Finset.card_le_univ voters
  have hSum : RationalEnvelope (U*D) (A+C+m+1+n) (targetDemandPrefix E S d j) :=
    (RationalEnvelope.sum voters value (fun i _ => hTerm i)).mono (dvd_refl _) (by omega)
  have hDen : U*D ≤ 2^(n*(L+C)+G) := by
    rw [pow_add]
    exact Nat.mul_le_mul hUB hG
  have hLocal : L+C ≤ H := by dsimp [H,preparationStepHeight,C]; omega
  have hGlobal := Nat.mul_le_mul_left n hLocal
  have hAbs : C+m+1+n ≤ H := by dsimp [H,preparationStepHeight,C]; omega
  have hTotal : 3+2*((A+C+m+1+n)+(n*(L+C)+G)) ≤ 3+2*(G+A+(n+3)*H) := by
    rw [Nat.add_mul]
    omega
  have hBits := ratBits_of_dvd_and_abs (Nat.mul_pos hU hD) hSum.1 hDen hSum.2
  simpa only [preparationScalarBits,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,H] using hBits.trans hTotal

set_option maxHeartbeats 2000000 in
theorem preparationPassEnvelope (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) {L D G A priceHeight : ℕ}
    (hL : E.inputBits+1 ≤ L) (hD : 0<D) (hG : D ≤ 2^G) (hS : S.amountEnvelope D A)
    (hValid : S.PreparedAmounts E q) (hGap : (n:ℚ) < S.capCost E q)
    (hPrice : ∀ c, Height priceHeight (q*E.cost c)) (hDelta : Height priceHeight δ) :
    let H := preparationStepHeight n m L priceHeight
    PreparationPassArithmetic
      (fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight 1 G A) E q δ S ∧
    ∀ d, mostUnderfunded E q S = some d →
      ∃ D', 0<D' ∧ D' ≤ 2^(G+n*H) ∧ (rationalPreparationPass E q δ d S).1.amountEnvelope D' (A+n*H) := by
  let H := preparationStepHeight n m L priceHeight
  let Safe := fun x => RAM.ratBits x ≤ preparationScalarBits n m L priceHeight 1 G A
  have hPrefix (d : Fin m) (j : ℕ) (hj : j ≤ n) :
      ∃ D', 0<D' ∧ D' ≤ 2^(G+j*H) ∧ (preparationPrefix E q S d j).amountEnvelope D' (A+j*H) := by
    induction j with
    | zero => exact ⟨D,hD,by simpa using hG,by simpa [preparationPrefix] using hS⟩
    | succ j ih =>
      have hj' : j < n := by omega
      let i : Fin n := ⟨j,hj'⟩
      obtain ⟨F,hF,hFG,hFP⟩ := ih (by omega)
      obtain ⟨⟨K,hK,hKG,hKP⟩,_⟩ := preparationVoterEnvelope E q δ
        (preparationPrefix E q S d j) d i hL hF hFG hFP (hPrice d)
      refine ⟨K,hK,?_,?_⟩
      · simpa only [Nat.succ_mul,Nat.add_assoc] using hKG
      · have he : preparationPrefix E q S d (j+1) =
            rationalVoterTransfer E q d (rationalTargetRate E (preparationPrefix E q S d j) d i)
              (preparationPrefix E q S d j) i := preparationPrefix_succ E q S d i
        rw [he]
        simpa only [Nat.succ_mul,Nat.add_assoc] using hKP
  have hSmall (x : ℚ) (hx : RAM.ratBits x ≤ 3+2*(G+A+H)) : Safe x :=
    localPrepWidth_lift n m L priceHeight 1 G A hx
  have hShift (j : ℕ) (hj : j≤n) :
      preparationScalarBits n m L priceHeight 0 (G+j*H) (A+j*H) ≤
        preparationScalarBits n m L priceHeight 1 G A :=
    preparationScalarBits_shift n m L priceHeight j 0 1 G A (by simpa using hj)
  have hZeroShift : preparationScalarBits n m L priceHeight 0 G A ≤
      preparationScalarBits n m L priceHeight 1 G A := by simpa using hShift 0 (Nat.zero_le n)
  have hPaidHeight (d : Fin m) (j : ℕ) : Height (A+n+G) (targetPaidPrefix S d j) :=
    let h := targetPaidPrefix_envelope S d j hS
    height_of_dvd_and_abs hD h.1 hG h.2
  have hFull (d : Fin m) : targetPaidPrefix S d n = ∑ i, S.amount i d := by
    simp [targetPaidPrefix]
  refine ⟨⟨positiveDeficit_of_gap E q S hValid hGap,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro d
    exact hSmall _ ((hPrice d).ratBits.trans (by dsimp [H,preparationStepHeight]; omega))
  · intro d j hj
    exact hSmall _ ((hPaidHeight d j).ratBits.trans (by dsimp [H,preparationStepHeight]; omega))
  · intro d
    rw [← hFull]
    have he := ((hPrice d).sub (hPaidHeight d n)).ratBits
    exact hSmall _ (he.trans (by dsimp [H,preparationStepHeight]; omega))
  · intro d hd i
    have h := (preparationVoterEnvelope E q δ S d i hL hD hG hS (hPrice d)).2.1
    exact targetClipArithmetic_mono h (fun x hx => hx.trans hZeroShift)
  · intro d hd j hj
    exact (targetDemandPrefix_bits E S d (L := L) (priceHeight := priceHeight) (by omega) hD hG hS j).trans hZeroShift
  · intro d hd
    have hTwo : Height 1 (2:ℚ) := by norm_num [Height]
    have hg := ((hPrice d).sub (hDelta.div hTwo)).ratBits
    exact hSmall _ (hg.trans (by dsimp [H,preparationStepHeight]; omega))
  · intro d hd i
    obtain ⟨D',hD',hG',hS'⟩ := hPrefix d i.val i.isLt.le
    have h := (preparationVoterEnvelope E q δ (preparationPrefix E q S d i.val) d i hL hD' hG' hS' (hPrice d)).2
    exact supportingTransferArithmetic_mono h (fun x hx => hx.trans (hShift i.val i.isLt.le))
  · intro d hd
    rw [← preparationPrefix_done]
    exact hPrefix d n le_rfl

end AdditamentPB.SearchRAM
