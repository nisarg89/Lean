import AdditamentCore.Proofs.Computation.SelectionRAM
import AdditamentCore.Proofs.Computation.ArithmeticRAM
import AdditamentCore.Proofs.Computation.OrdinaryRAM

/-! Exact machine semantics for the uniform removal grid of Appendix D. -/

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming
open scoped BigOperators

variable {n m : ℕ}

def movingGridReserve (E : RationalElection n m) (S : RationalSearchState n m)
    (d : Fin m) (time : ℚ) (i : Fin n) : ℚ :=
  max 0 (E.reserveSize (insert d S.selected) i - time * E.utility i d) + E.utility i d

theorem movingGridReserve_pos (E : RationalElection n m) (S : RationalSearchState n m)
    (d : Fin m) (time : ℚ) (i : Fin n) : 0 < movingGridReserve E S d time i := by
  have hReserve : 0 < E.reserveSize (insert d S.selected) i := by
    have hR := (rationalPhantom_isPhantom E).1.trans_le
      (le_max_right (E.toElection.favorite i (insert d S.selected)) (E.phantom : ℝ))
    change 0 < E.toElection.phantomReserve (E.phantom : ℝ) (insert d S.selected) i at hR
    rw [← rationalReserve_eq] at hR
    exact_mod_cast hR
  unfold movingGridReserve
  rcases (E.utility_nonneg i d).eq_or_lt with hu | hu
  · rw [← hu, mul_zero, sub_zero, add_zero]
    exact hReserve.trans_le (le_max_right _ _)
  · exact add_pos_of_nonneg_of_pos (le_max_left _ _) hu

/-- The exact scalar values used in one moving-offer calculation. -/
structure MovingOfferSafe (P : ℚ → Prop) (E : RationalElection n m)
    (S : RationalSearchState n m) (d c : Fin m) (time : ℚ) (i : Fin n) : Prop where
  product : P (time * E.utility i d)
  difference : P (E.reserveSize (insert d S.selected) i - time * E.utility i d)
  clamp : P (max 0 (E.reserveSize (insert d S.selected) i - time * E.utility i d))
  reserve : P (movingGridReserve E S d time i)
  clip : ∀ q δ s, EncodedSearchState E q δ S s →
    s.index Address.utilityRow = s.index Address.utilityBase + i.val * m →
    s.index Address.amountRow = s.index Address.amountBase + i.val * m →
    s.data ClipRAM.Scalar.reserve = movingGridReserve E S d time i →
    ClipRAM.ClipArithmetic P (rowClipMemory s) m
  result : P (rationalMovingOffer E d time S i c)

theorem MovingOfferSafe.of_envelope (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) (i : Fin n) {T D G A : ℕ}
    (hTime : EF1FPO.V5RamSize.Height T time) (hD : 0 < D) (hG : D ≤ 2^G)
    (hS : S.amountEnvelope D A) :
    let L := (E.inputBits + 1) + (T + E.inputBits) + 1 + E.inputBits + 1
    MovingOfferSafe (fun x => RAM.ratBits x ≤ clipRowBits m L G A) E S d c time i := by
  intro L
  let C := clippingCoefficientHeight m L
  let physical := movingGridReserve E S d time i
  let delta := E.reserveSize (insert d S.selected) i - time * E.utility i d
  let Small := fun x => RAM.ratBits x ≤ clipRowBits m L G A
  have hUL : E.inputBits ≤ L := by dsimp [L]; omega
  have hProd : EF1FPO.V5RamSize.Height L (time * E.utility i d) :=
    (hTime.mul (E.utility_height i d)).mono (by dsimp [L]; omega)
  have hDelta : EF1FPO.V5RamSize.Height L delta :=
    ((E.reserveSize_height _ _).sub (hTime.mul (E.utility_height i d))).mono (by dsimp [L]; omega)
  have hMax : EF1FPO.V5RamSize.Height L (max 0 delta) := by
    rcases le_total 0 delta with hd | hd
    · rwa [max_eq_right hd]
    · rw [max_eq_left hd]
      simp [EF1FPO.V5RamSize.Height,Nat.one_le_pow]
  have hReserve : EF1FPO.V5RamSize.Height L physical :=
    rationalMovingReserve_height E S.selected i d hTime
  have hBits : 3+2*L ≤ clipRowBits m L G A := by unfold clipRowBits; omega
  have hClip :=
    ClippingRowSafe.of_envelope S.selected (E.utility i) (S.amount i) physical hD hG hReserve
      (fun a => ⟨E.utility_nonneg i a,E.utility_le_one i a,(E.utility_height i a).mono hUL⟩)
      (hS i)
  refine ⟨hProd.ratBits.trans hBits,hDelta.ratBits.trans hBits,hMax.ratBits.trans hBits,
    hReserve.ratBits.trans hBits,?_,?_⟩
  · intro q δ s hEnc hU hA hVal
    have hReal : ClippingRowSafe Small S.selected (E.utility i) (S.amount i)
        ((rowClipMemory s).data ClipRAM.Scalar.reserve) := by
      change ClippingRowSafe Small S.selected (E.utility i) (S.amount i) (s.data ClipRAM.Scalar.reserve)
      rw [hVal]
      exact hClip
    exact ClipRAM.ClipArithmetic.of_model Small (rowClipMemory_encodedRow s i hEnc hU hA)
      (E.utility_nonneg i) hReal.zero hReal.one hReal.ratio hReal.products hReal.masses hReal.paid
      hReal.free hReal.rate
  · obtain ⟨K,hK,hKLen,hOffer⟩ := rationalMovingOffer_envelope E S d c i hTime hS
    have hDen : K*D ≤ 2^(C+E.inputBits+G) := by
      rw [pow_add]
      exact Nat.mul_le_mul hKLen hG
    have hB := ratBits_of_dvd_and_abs (Nat.mul_pos hK hD) hOffer.1 hDen hOffer.2
    refine hB.trans ?_
    change 3+2*(A+C+m+1+(C+E.inputBits+G)) ≤ 3+2*(G+A+m*L+4*L+2*C+m+2)
    omega

/-- The registers modified by one moving row offer. -/
def gridOfferDataScratch (a : ℕ) : Prop :=
  a = Scalar.removedUtility ∨ a = Scalar.mask ∨ a = Scalar.utility ∨ a = Scalar.favorite ∨
    a = Scalar.temporary ∨ a = Scalar.targetUtility ∨ a = Scalar.offer

def gridOfferIndexScratch (a : ℕ) : Prop :=
  a = Address.removalUtility ∨ a = Address.offsetCounter ∨
    a = Address.rowCounter ∨ a = Address.utilityPointer ∨ a = Address.amountPointer ∨
    a = Address.scanSelected ∨ a = Address.utilityTarget ∨ a = Address.amountTarget

private def gridOfferFinish : RAM.Block :=
  .seq rowClip (.seq rowTargetPointers
    (.straight [.load Scalar.targetUtility Address.utilityTarget,
      .mul Scalar.offer Scalar.targetUtility ClipRAM.Scalar.result]))

private theorem gridOfferFinish_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d c : Fin m) (time : ℚ) (i : Fin n)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hC : s.index Address.targetOffset = c.val)
    (hU : s.index Address.utilityRow = s.index Address.utilityBase + i.val*m)
    (hA : s.index Address.amountRow = s.index Address.amountBase + i.val*m)
    (hR : s.data ClipRAM.Scalar.reserve = movingGridReserve E S d time i)
    (safe : MovingOfferSafe P E S d c time i) :
    ∃ t k, k ≤ m*(16*m+23)+8*m+25 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) gridOfferFinish s k t ∧
      t.data Scalar.offer = rationalMovingOffer E d time S i c ∧
      t.index Address.amountTarget = s.index Address.amountRow + c.val ∧
      EncodedSearchState E q δ S t ∧
      (∀ a, 55 < a → a ≠ Scalar.targetUtility → a ≠ Scalar.offer → t.data a = s.data a) ∧
      (∀ a, 50 < a → a ≠ Address.utilityTarget → a ≠ Address.amountTarget → a ≠ Address.offsetCounter →
        t.index a = s.index a) := by
  have hPos : 0 < s.data ClipRAM.Scalar.reserve := hR.symm ▸ movingGridReserve_pos E S d time i
  obtain ⟨u, k, hk, eClip, hRate, hSU, hUData, hUIndex⟩ :=
    rowClip_correct P s i hS hs hU hA hPos (safe.clip q δ s hS hU hA hR)
  have hTargetU := (hUIndex Address.targetOffset (Or.inr (by decide))).trans hC
  have hu := eClip.safe_end
  obtain ⟨v, eSeek, huPtr, hpPtr, hVData, hVIndex⟩ :=
    rowTargetPointers_correct P u c.val hu hTargetU
  have hv := eSeek.safe_end
  have he : v.data (v.index Address.utilityTarget) = E.utility i c := by
    rw [huPtr, hVData, hUIndex Address.utilityRow (Or.inr (by decide)), hU]
    rw [← hUIndex Address.utilityBase (Or.inr (by decide))]
    exact hSU.utilities i c
  let w := v.putData Scalar.targetUtility (v.data (v.index Address.utilityTarget))
  have hw : w.AllData P := hv.putData _ (hv _)
  have eLoad := RAM.Block.Eval.op_load v Scalar.targetUtility Address.utilityTarget hv hw
  have hUtilityW : w.data Scalar.targetUtility = E.utility i c :=
    (RAM.Memory.putData_same ..).trans he
  have hRateW : w.data ClipRAM.Scalar.result =
      rationalClipScanRate S.selected (E.utility i) (S.amount i) (s.data ClipRAM.Scalar.reserve) := by
    rw [show w.data ClipRAM.Scalar.result = v.data ClipRAM.Scalar.result from
      RAM.Memory.putData_ne _ (by decide : ClipRAM.Scalar.result ≠ Scalar.targetUtility) _, hVData, hRate]
  have hOW : w.data Scalar.targetUtility * w.data ClipRAM.Scalar.result =
      rationalMovingOffer E d time S i c := by
    rw [hUtilityW, hRateW, hR]
    rfl
  let t := w.putData Scalar.offer (w.data Scalar.targetUtility * w.data ClipRAM.Scalar.result)
  have ht : t.AllData P := hw.putData _ (hOW.symm ▸ safe.result)
  have eMul := RAM.Block.Eval.op_mul w Scalar.offer Scalar.targetUtility ClipRAM.Scalar.result hw ht
  have hTD (a) (h1 : a ≠ Scalar.targetUtility) (h2 : a ≠ Scalar.offer) : t.data a = u.data a := by
    simp only [t, w, RAM.Memory.putData_ne _ h1, RAM.Memory.putData_ne _ h2, hVData]
  have hFrame : SelectionFrame u t := by
    refine ⟨?_, ?_, hTD _ (by decide) (by decide), ?_⟩
    · intro a ha
      exact hVIndex a (by change a ≠ 93; change a ≤ 83 at ha; omega)
        (by change a ≠ 94; change a ≤ 83 at ha; omega)
        (by change a ≠ 99; change a ≤ 83 at ha; omega)
    · intro a ha
      exact hTD a (by change a ≠ 82; change a ≤ 64 at ha; omega)
        (by change a ≠ 74; change a ≤ 64 at ha; omega)
    · intro a ha
      exact hTD a (by change a ≠ 82; omega) (by change a ≠ 74; omega)
  have hAmount : t.index Address.amountTarget = s.index Address.amountRow + c.val :=
    hpPtr.trans (congrArg (· + c.val) (hUIndex Address.amountRow (Or.inr (by decide))))
  have hIdx : ∀ a, 50 < a → a ≠ Address.utilityTarget → a ≠ Address.amountTarget →
      a ≠ Address.offsetCounter → t.index a = s.index a :=
    fun a ha ha1 ha2 ha3 => (hVIndex a ha1 ha2 ha3).trans (hUIndex a (Or.inr ha))
  have hCount : c.val ≤ m := c.isLt.le
  refine ⟨t, k + (8*c.val+6+(1+(1+0))), by omega,
    eClip.seq (eSeek.seq (eLoad.seq (eMul.seq (.skip ht)))),
    (RAM.Memory.putData_same ..).trans hOW, hAmount, hFrame.preserves hSU,
    fun a ha ha1 ha2 => (hTD a ha1 ha2).trans (hUData a ha), hIdx⟩

private def movingReserveBlock : RAM.Block :=
  .seq (.straight [.store Address.removalSelected Scalar.zero,
    .mul Scalar.temporary Scalar.gridTime Scalar.removedUtility,
    .sub ClipRAM.Scalar.reserve Scalar.favorite Scalar.temporary])
    (.seq (.branch (.scalarLT ClipRAM.Scalar.reserve Scalar.zero)
      (.op (.const ClipRAM.Scalar.reserve 0)) .skip)
      (.op (.add ClipRAM.Scalar.reserve ClipRAM.Scalar.reserve Scalar.removedUtility)))

private theorem movingReserveBlock_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d c : Fin m) (time : ℚ) (i : Fin n)
    (hS : EncodedSearchState E q δ { S with selected := insert d S.selected } s)
    (hs : s.AllData P) (hd : d ∉ S.selected)
    (hMask : s.index Address.removalSelected = s.index Address.selectedBase + d.val)
    (hD : s.data Scalar.removedUtility = E.utility i d)
    (hF : s.data Scalar.favorite = E.reserveSize (insert d S.selected) i)
    (hT : s.data Scalar.gridTime = time) (safe : MovingOfferSafe P E S d c time i) :
    ∃ t k, k ≤ 7 ∧ RAM.Block.Eval (RAM.Memory.AllData P) movingReserveBlock s k t ∧
      t.data ClipRAM.Scalar.reserve = movingGridReserve E S d time i ∧
      EncodedSearchState E q δ S t ∧ t.index = s.index ∧
      (∀ a, a ≠ s.index Address.removalSelected → a ≠ Scalar.temporary → a ≠ ClipRAM.Scalar.reserve →
        t.data a = s.data a) := by
  let raw := E.reserveSize (insert d S.selected) i - time * E.utility i d
  let s1 := s.putData (s.index Address.removalSelected) (s.data Scalar.zero)
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_store s Address.removalSelected Scalar.zero hs hs1
  have hMaskHigh : 106 < s.index Address.removalSelected := by
    rw [hMask, hS.selectedBase]
    unfold stagedInputBase
    omega
  have hKeep (a) (ha : a ≤ 106) : s1.data a = s.data a :=
    RAM.Memory.putData_ne _ (Nat.ne_of_lt (ha.trans_lt hMaskHigh)) _
  have hErased : (insert d S.selected).erase d = S.selected := by
    ext c
    by_cases hc : c = d
    · subst c
      simp [hd]
    · simp [hc]
  have hS1 : EncodedSearchState E q δ S s1 := by
    simpa [s1, hMask, hS.zero, hErased] using hS.writeSelection d false
  let s2 := s1.putData Scalar.temporary (s1.data Scalar.gridTime * s1.data Scalar.removedUtility)
  have hProduct : s1.data Scalar.gridTime * s1.data Scalar.removedUtility = time * E.utility i d := by
    rw [hKeep _ (by decide), hKeep _ (by decide), hT, hD]
  have hs2 : s2.AllData P := hs1.putData _ (hProduct.symm ▸ safe.product)
  have e2 := RAM.Block.Eval.op_mul s1 Scalar.temporary Scalar.gridTime Scalar.removedUtility hs1 hs2
  let s3 := s2.putData ClipRAM.Scalar.reserve (s2.data Scalar.favorite - s2.data Scalar.temporary)
  have hRaw' : s2.data Scalar.favorite - s2.data Scalar.temporary = raw := by
    rw [show s2.data Scalar.favorite = s1.data Scalar.favorite from
      RAM.Memory.putData_ne _ (by decide : Scalar.favorite ≠ Scalar.temporary) _,
      hKeep _ (by decide), hF, show s2.data Scalar.temporary = _ from RAM.Memory.putData_same ..,
      hProduct]
  have hs3 : s3.AllData P := hs2.putData _ (hRaw'.symm ▸ safe.difference)
  have e3 := RAM.Block.Eval.op_sub s2 ClipRAM.Scalar.reserve Scalar.favorite Scalar.temporary hs2 hs3
  have hRaw : s3.data ClipRAM.Scalar.reserve = raw :=
    (RAM.Memory.putData_same ..).trans hRaw'
  have hZero : s3.data Scalar.zero = 0 := by
    simp only [s3, s2, RAM.Memory.putData_ne _ (by decide : Scalar.zero ≠ ClipRAM.Scalar.reserve),
      RAM.Memory.putData_ne _ (by decide : Scalar.zero ≠ Scalar.temporary)]
    exact (hKeep _ (by decide)).trans hS.zero
  let clamp := RAM.Block.branch (.scalarLT ClipRAM.Scalar.reserve Scalar.zero)
    (.op (.const ClipRAM.Scalar.reserve 0)) .skip
  have hClamp : ∃ u k, k ≤ 3 ∧ RAM.Block.Eval (RAM.Memory.AllData P) clamp s3 k u ∧
      u.data ClipRAM.Scalar.reserve = max 0 raw ∧ u.index = s3.index ∧
      ∀ a, a ≠ ClipRAM.Scalar.reserve → u.data a = s3.data a := by
    by_cases hNeg : raw < 0
    · let u := s3.putData ClipRAM.Scalar.reserve 0
      have hu : u.AllData P := hs3.putData _ (hZero ▸ hs3 Scalar.zero)
      have hCond : (RAM.Cond.scalarLT ClipRAM.Scalar.reserve Scalar.zero).test s3 = true := by
        simp [RAM.Cond.test, hRaw, hZero, hNeg]
      exact ⟨u, 3, le_rfl, .branchTrue hCond (RAM.Block.Eval.op_const s3 ClipRAM.Scalar.reserve 0 hs3 hu),
        (RAM.Memory.putData_same ..).trans (max_eq_left hNeg.le).symm, rfl,
        fun a ha => RAM.Memory.putData_ne _ ha _⟩
    · have hCond : (RAM.Cond.scalarLT ClipRAM.Scalar.reserve Scalar.zero).test s3 = false := by
        simp [RAM.Cond.test, hRaw, hZero, hNeg]
      exact ⟨s3, 1, by decide, .branchFalse hCond (.skip hs3),
        hRaw.trans (max_eq_right (le_of_not_gt hNeg)).symm, rfl, fun _ _ => rfl⟩
  obtain ⟨u, k, hk, eC, hUC, hUI, hUD⟩ := hClamp
  have hDU : u.data Scalar.removedUtility = E.utility i d := by
    rw [hUD _ (by decide)]
    simp only [s3, s2,
      RAM.Memory.putData_ne _ (by decide : Scalar.removedUtility ≠ ClipRAM.Scalar.reserve),
      RAM.Memory.putData_ne _ (by decide : Scalar.removedUtility ≠ Scalar.temporary)]
    exact (hKeep _ (by decide)).trans hD
  let t := u.putData ClipRAM.Scalar.reserve (u.data ClipRAM.Scalar.reserve + u.data Scalar.removedUtility)
  have hR : u.data ClipRAM.Scalar.reserve + u.data Scalar.removedUtility = movingGridReserve E S d time i := by
    rw [hUC, hDU]
    rfl
  have ht : t.AllData P := eC.safe_end.putData _ (hR.symm ▸ safe.reserve)
  have e4 := RAM.Block.Eval.op_add u ClipRAM.Scalar.reserve ClipRAM.Scalar.reserve
    Scalar.removedUtility eC.safe_end ht
  have hData (a) (hr : a ≠ ClipRAM.Scalar.reserve) (hTmp : a ≠ Scalar.temporary) :
      t.data a = s1.data a := by
    simp only [t, RAM.Memory.putData_ne _ hr, hUD _ hr, s3, s2, RAM.Memory.putData_ne _ hTmp]
  have hSI : t.index = s1.index := hUI
  have hST : EncodedSearchState E q δ S t := by
    apply hS1.frame
    · intro a ha
      have hMore : a = Scalar.zero ∨ a = Scalar.one ∨ a = Scalar.voters ∨
          a = Scalar.candidates ∨ a = Scalar.budget ∨ a = Scalar.q ∨ a = Scalar.delta ∨
          a = Scalar.halfDelta ∨ a = Scalar.phantom ∨ 106 < a := by
        simpa [encodedScalars, or_assoc] using ha
      rcases hMore with h | h | h | h | h | h | h | h | h | h
      all_goals first
        | subst a; exact hData _ (by decide) (by decide)
        | exact hData _ (by change a ≠ 40; omega) (by change a ≠ 90; omega)
    · intro a _
      rw [hSI]
  have eStart : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.store Address.removalSelected Scalar.zero,
        .mul Scalar.temporary Scalar.gridTime Scalar.removedUtility,
        .sub ClipRAM.Scalar.reserve Scalar.favorite Scalar.temporary]) s 3 s3 :=
    e1.seq (e2.seq (e3.seq (.skip hs3)))
  refine ⟨t, 3+(k+1), by omega, eStart.seq (eC.seq e4),
    (RAM.Memory.putData_same ..).trans hR, hST, hSI, ?_⟩
  intro a ha hb hc
  exact (hData a hc hb).trans (RAM.Memory.putData_ne _ ha _)

private theorem gridOfferSetup_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d : Fin m) (i : Fin n)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hRem : s.index Address.removalOffset = d.val)
    (hMask : s.index Address.removalSelected = s.index Address.selectedBase + d.val)
    (hU : s.index Address.utilityRow = s.index Address.utilityBase + i.val*m) :
    ∃ u t,
      RAM.Block.Eval (RAM.Memory.AllData P)
        (RAM.seekBlock Address.utilityRow Address.removalUtility Address.offsetCounter Address.removalOffset)
        s (4*d.val+3) u ∧
      RAM.Block.Eval (RAM.Memory.AllData P)
        (.straight [.load Scalar.removedUtility Address.removalUtility, .store Address.removalSelected Scalar.one])
        u 2 t ∧
      t.data Scalar.removedUtility = E.utility i d ∧
      EncodedSearchState E q δ { S with selected := insert d S.selected } t ∧
      (∀ a, a ≠ Scalar.removedUtility → a ≠ s.index Address.removalSelected → t.data a = s.data a) ∧
      (∀ a, a ≠ Address.removalUtility → a ≠ Address.offsetCounter → t.index a = s.index a) := by
  obtain ⟨u, eSeek, huData, _, huPtr, huIdx⟩ := RAM.seekBlock_correct P s
    Address.utilityRow Address.removalUtility Address.offsetCounter Address.removalOffset d.val
    (by decide) (by decide) (by decide) hRem hs
  have hu : u.AllData P := eSeek.safe_end
  have hRead : u.data (u.index Address.removalUtility) = E.utility i d := by
    rw [huPtr, huData, hU]
    exact hS.utilities i d
  let v := u.putData Scalar.removedUtility (u.data (u.index Address.removalUtility))
  have hv : v.AllData P := hu.putData _ (hu _)
  have eLoad := RAM.Block.Eval.op_load u Scalar.removedUtility Address.removalUtility hu hv
  have hData (a) (ha : a ≠ Scalar.removedUtility) : v.data a = s.data a := by
    rw [show v.data a = u.data a from RAM.Memory.putData_ne _ ha _, huData]
  have hIndex (a) (h1 : a ≠ Address.removalUtility) (h2 : a ≠ Address.offsetCounter) :
      v.index a = s.index a := huIdx a h2 h1
  have hFrame : SelectionFrame s v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      exact hIndex a (by change a ≠ 109; change a ≤ 83 at ha; omega)
        (by change a ≠ 99; change a ≤ 83 at ha; omega)
    · intro a ha
      exact hData a (by change a ≠ 104; change a ≤ 64 at ha; omega)
    · exact hData _ (by decide)
    · intro a ha
      exact hData a (by change a ≠ 104; omega)
  have hV := hFrame.preserves hS
  have hMaskV : v.index Address.removalSelected = v.index Address.selectedBase + d.val := by
    rw [hIndex _ (by decide) (by decide), hMask, hIndex _ (by decide) (by decide)]
  let t := v.putData (v.index Address.removalSelected) (v.data Scalar.one)
  have ht : t.AllData P := hv.putData _ (hv _)
  have eStore := RAM.Block.Eval.op_store v Address.removalSelected Scalar.one hv ht
  have hEnc : EncodedSearchState E q δ { S with selected := insert d S.selected } t := by
    simpa [t, hMaskV, hV.one] using hV.writeSelection d true
  have hIdxRem := hIndex Address.removalSelected (by decide) (by decide)
  have hMaskHigh : 106 < v.index Address.removalSelected := by
    rw [hIdxRem, hMask, hS.selectedBase]
    unfold stagedInputBase
    omega
  have hD : t.data Scalar.removedUtility = E.utility i d :=
    (RAM.Memory.putData_ne _
      (Nat.ne_of_lt ((show Scalar.removedUtility ≤ 106 by decide).trans_lt hMaskHigh)) _).trans
      ((RAM.Memory.putData_same ..).trans hRead)
  refine ⟨u, t, eSeek, eLoad.seq (eStore.seq (.skip ht)), hD, hEnc, ?_, hIndex⟩
  intro a ha hb
  exact (RAM.Memory.putData_ne _ (hIdxRem.symm ▸ hb) _).trans (hData a ha)

private theorem reserveEval_append {P : ℚ → Prop} {s u t : RAM.Memory ℚ} {k l : ℕ}
    (h : RAM.Block.Eval (RAM.Memory.AllData P) movingReserveBlock s k u)
    (h' : RAM.Block.Eval (RAM.Memory.AllData P) gridOfferFinish u l t) :
    RAM.Block.Eval (RAM.Memory.AllData P)
      (.seq (.straight [.store Address.removalSelected Scalar.zero,
        .mul Scalar.temporary Scalar.gridTime Scalar.removedUtility,
        .sub ClipRAM.Scalar.reserve Scalar.favorite Scalar.temporary])
        (.seq (.branch (.scalarLT ClipRAM.Scalar.reserve Scalar.zero)
          (.op (.const ClipRAM.Scalar.reserve 0)) .skip)
          (.seq (.op (.add ClipRAM.Scalar.reserve ClipRAM.Scalar.reserve Scalar.removedUtility))
            gridOfferFinish))) s (k+l) t := by
  unfold movingReserveBlock at h
  cases h with
  | seq eFront eRest =>
    cases eRest with
    | seq eClamp eAdd =>
      simpa only [Nat.add_assoc] using eFront.seq (eClamp.seq (eAdd.seq h'))

theorem gridOffer_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d c : Fin m) (time : ℚ) (i : Fin n)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hd : d ∉ S.selected)
    (hRem : s.index Address.removalOffset = d.val)
    (hRemMask : s.index Address.removalSelected = s.index Address.selectedBase + d.val)
    (hC : s.index Address.targetOffset = c.val)
    (hU : s.index Address.utilityRow = s.index Address.utilityBase + i.val*m)
    (hA : s.index Address.amountRow = s.index Address.amountBase + i.val*m)
    (hT : s.data Scalar.gridTime = time) (safe : MovingOfferSafe P E S d c time i) :
    ∃ t k, k ≤ m*(16*m+100)+100 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) gridOffer s k t ∧
      t.data Scalar.offer = rationalMovingOffer E d time S i c ∧
      t.index Address.amountTarget = s.index Address.amountRow + c.val ∧
      EncodedSearchState E q δ S t ∧
      (∀ a, 55 < a → ¬ gridOfferDataScratch a → t.data a = s.data a) ∧
      (∀ a, 50 < a → ¬ gridOfferIndexScratch a → t.index a = s.index a) := by
  obtain ⟨u, v, eSeek, eSetup, hRemoved, hEncV, hVData, hVIndex⟩ :=
    gridOfferSetup_correct P E q δ S s d i hS hs hRem hRemMask hU
  have hUV : v.index Address.utilityRow = v.index Address.utilityBase + i.val*m := by
    rw [hVIndex _ (by decide) (by decide), hVIndex _ (by decide) (by decide)]
    exact hU
  obtain ⟨w, k, hk, eFavorite, hFavorite, hEncW, hWData, hWIndex⟩ :=
    rowFavorite_correct P v i hEncV eSetup.safe_end hUV
  have hIdxW (a) (hNo : ¬ ordinaryScanIndex a)
      (h1 : a ≠ Address.removalUtility) (h2 : a ≠ Address.offsetCounter) :
      w.index a = s.index a :=
    (hWIndex a hNo).trans (hVIndex a h1 h2)
  have hWMask : w.index Address.removalSelected = w.index Address.selectedBase + d.val := by
    rw [hIdxW _ (by simp [ordinaryScanIndex]) (by decide) (by decide), hRemMask,
      hIdxW _ (by simp [ordinaryScanIndex]) (by decide) (by decide)]
  have hWRemoved : w.data Scalar.removedUtility = E.utility i d :=
    (hWData _ (by simp [favoriteScratch])).trans hRemoved
  have hMaskHigh : 106 < s.index Address.removalSelected := by
    rw [hRemMask, hS.selectedBase]
    unfold stagedInputBase
    omega
  have hMaskTime : Scalar.gridTime ≠ s.index Address.removalSelected :=
    Nat.ne_of_lt ((show Scalar.gridTime ≤ 106 by decide).trans_lt hMaskHigh)
  have hWTime : w.data Scalar.gridTime = time :=
    (hWData _ (by simp [favoriteScratch])).trans ((hVData _ (by decide) hMaskTime).trans hT)
  obtain ⟨z, l, hl, eReserve, hR, hEncZ, hZIndex, hZData⟩ :=
    movingReserveBlock_correct P E q δ S w d c time i hEncW eFavorite.safe_end
      hd hWMask hWRemoved hFavorite hWTime safe
  have hIndexZ (a) (hNo : ¬ ordinaryScanIndex a)
      (h1 : a ≠ Address.removalUtility) (h2 : a ≠ Address.offsetCounter) :
      z.index a = s.index a := by rw [hZIndex, hIdxW a hNo h1 h2]
  have hTargetZ := (hIndexZ Address.targetOffset (by simp [ordinaryScanIndex]) (by decide) (by decide)).trans hC
  have hUtilityZ : z.index Address.utilityRow = z.index Address.utilityBase+i.val*m := by
    rw [hIndexZ _ (by simp [ordinaryScanIndex]) (by decide) (by decide),
      hIndexZ _ (by simp [ordinaryScanIndex]) (by decide) (by decide)]
    exact hU
  have hAmountZ : z.index Address.amountRow = z.index Address.amountBase+i.val*m := by
    rw [hIndexZ _ (by simp [ordinaryScanIndex]) (by decide) (by decide),
      hIndexZ _ (by simp [ordinaryScanIndex]) (by decide) (by decide)]
    exact hA
  obtain ⟨t, r, hr, eFinish, hOffer, hTarget, hEncT, hTData, hTIndex⟩ :=
    gridOfferFinish_correct P E q δ S z d c time i hEncZ eReserve.safe_end
      hTargetZ hUtilityZ hAmountZ hR safe
  have hAmount : t.index Address.amountTarget = s.index Address.amountRow + c.val :=
    hTarget.trans (congrArg (· + c.val)
      (hIndexZ Address.amountRow (by simp [ordinaryScanIndex]) (by decide) (by decide)))
  have hBound : m * (16*m+100) = m * (16*m+23) + 77*m := by ring
  have hdSize : d.val ≤ m := d.isLt.le
  refine ⟨t, (4*d.val+3) + (2 + (k + (l+r))), by rw [hBound]; omega,
    eSeek.seq (eSetup.seq (eFavorite.seq (reserveEval_append eReserve eFinish))),
    hOffer, hAmount, hEncT, ?_, ?_⟩
  · intro a ha hScratch
    by_cases hMask : a = s.index Address.removalSelected
    · subst a
      rw [hRemMask, hS.selected, if_neg hd]
      have hBase := hEncT.selectedBase.trans hS.selectedBase.symm
      rw [← hBase, hEncT.selected, if_neg hd]
    · have hn (b) (hb : gridOfferDataScratch b) : a ≠ b := fun h => hScratch (h.symm ▸ hb)
      have hFav : ¬ favoriteScratch a := by
        intro h
        rcases h with h | h | h <;> subst a <;> exact hScratch (by simp [gridOfferDataScratch])
      have hWRem := hIdxW Address.removalSelected (by simp [ordinaryScanIndex]) (by decide) (by decide)
      rw [hTData a ha (hn _ (by simp [gridOfferDataScratch])) (hn _ (by simp [gridOfferDataScratch])),
        hZData a (hWRem.symm ▸ hMask) (hn _ (by simp [gridOfferDataScratch]))
          (by change a ≠ 40; omega),
        hWData a hFav, hVData a (hn _ (by simp [gridOfferDataScratch])) hMask]
  · intro a ha hScratch
    have hn (b) (hb : gridOfferIndexScratch b) : a ≠ b := fun h => hScratch (h.symm ▸ hb)
    have hNo : ¬ ordinaryScanIndex a := by
      intro h
      rcases h with h | h | h | h <;> subst a <;> exact hScratch (by simp [gridOfferIndexScratch])
    rw [hTIndex a ha (hn _ (by simp [gridOfferIndexScratch])) (hn _ (by simp [gridOfferIndexScratch]))
      (hn _ (by simp [gridOfferIndexScratch])),
      hIndexZ a hNo (hn _ (by simp [gridOfferIndexScratch])) (hn _ (by simp [gridOfferIndexScratch]))]

def movingGridChoice (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (time : ℚ) : Option (Fin m) :=
  (List.finRange m).find? fun c =>
    decide (c ≠ d ∧ c ∉ S.selected ∧ q * E.cost c < ∑ i, rationalMovingOffer E d time S i c)

def movingGridInsert (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) : RationalSearchState n m :=
  ⟨insert c S.selected, fun i x =>
    if x = c then rationalMovingOffer E d time S i c else S.amount i x⟩

def movingOfferPrefix (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j), rationalMovingOffer E d time S i c

theorem movingOfferPrefix_succ (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) (i : Fin n) :
    movingOfferPrefix E S d c time (i.val + 1) =
      movingOfferPrefix E S d c time i.val + rationalMovingOffer E d time S i c := by
  exact targetPaidPrefix_succ (⟨S.selected, fun i x => rationalMovingOffer E d time S i x⟩
    : RationalSearchState n m) c i

theorem movingOfferPrefix_all (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) :
    movingOfferPrefix E S d c time n = ∑ i, rationalMovingOffer E d time S i c := by
  unfold movingOfferPrefix
  rw [Finset.filter_eq_self.mpr (fun i _ => i.isLt)]

theorem movingGridChoice_spec (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) (h : movingGridChoice E q S d time = some c) :
    c ≠ d ∧ c ∉ S.selected ∧ q * E.cost c < ∑ i, rationalMovingOffer E d time S i c := by
  unfold movingGridChoice at h
  have hTrue := List.find?_some h
  exact of_decide_eq_true hTrue

theorem rationalMovingAdds_succ (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (time nextTime : ℚ) (fuel : ℕ) :
    rationalMovingAdds E q d time nextTime (fuel + 1) S =
      match movingGridChoice E q S d nextTime with
      | none => S
      | some c => rationalMovingAdds E q d time nextTime fuel (movingGridInsert E S d c time) := by
  rfl

structure MovingCandidatesSafe (P : ℚ → Prop) (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (time : ℚ) : Prop where
  cap : ∀ c, P (q * E.cost c)
  offer : ∀ c, c ≠ d → c ∉ S.selected → ∀ i, MovingOfferSafe P E S d c time i
  prefixes : ∀ c, c ≠ d → c ∉ S.selected → ∀ j ≤ n, P (movingOfferPrefix E S d c time j)

private def excessiveGridOffer (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (time : ℚ) (c : Fin m) : Bool :=
  decide (c ≠ d ∧ c ∉ S.selected ∧ q * E.cost c < ∑ i, rationalMovingOffer E d time S i c)

private def gridChoicePrefix (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (time : ℚ) (j : ℕ) : Option (Fin m) :=
  ((List.finRange m).take j).find? (excessiveGridOffer E q S d time)

private theorem gridChoicePrefix_succ (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d c : Fin m) (time : ℚ) :
    gridChoicePrefix E q S d time (c.val + 1) =
      (gridChoicePrefix E q S d time c.val).orElse
        (fun _ => if excessiveGridOffer E q S d time c then some c else none) := by
  have hc : c.val < (List.finRange m).length := by simpa only [List.length_finRange] using c.isLt
  rw [gridChoicePrefix, List.take_succ_eq_append_getElem hc, List.find?_append]
  simp only [gridChoicePrefix, List.getElem_finRange, List.find?_singleton]
  cases ((List.finRange m).take c.val).find? (excessiveGridOffer E q S d time) <;> rfl

private theorem gridChoicePrefix_all (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (time : ℚ) :
    gridChoicePrefix E q S d time m = movingGridChoice E q S d time := by
  unfold gridChoicePrefix
  rw [List.take_of_length_le (by simp)]
  rfl

private def gridOfferSumBlock : RAM.Block :=
  forVoters (.seq gridOffer (.op (.add Scalar.offerSum Scalar.offerSum Scalar.offer)))

private def gridSumData (a : ℕ) : Prop :=
  a ∈ ([Scalar.gridTime, Scalar.time, Scalar.nextTime, Scalar.grid, Scalar.gridIndex,
    Scalar.columnCap, Scalar.found, Scalar.passFuel, Scalar.outerRemaining, Scalar.inserting] : List ℕ)

private def gridSumIndex (a : ℕ) : Prop :=
  a ∈ ([Address.removalOffset, Address.removalSelected, Address.targetOffset, Address.targetSelected,
    Address.insertionCounter, Address.column, Address.costPointer, Address.selectedPointer] : List ℕ)

private theorem gridOfferSumBlock_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d c : Fin m) (time : ℚ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hd : d ∉ S.selected)
    (hRem : s.index Address.removalOffset = d.val)
    (hMask : s.index Address.removalSelected = s.index Address.selectedBase + d.val)
    (hTarget : s.index Address.targetOffset = c.val)
    (hTime : s.data Scalar.gridTime = time) (hZero : s.data Scalar.offerSum = 0)
    (hOffer : ∀ i, MovingOfferSafe P E S d c time i)
    (hSum : ∀ j ≤ n, P (movingOfferPrefix E S d c time j)) :
    ∃ t k, k ≤ n*(m*(16*m+108)+120)+4 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) gridOfferSumBlock s k t ∧
      EncodedSearchState E q δ S t ∧ t.data Scalar.offerSum = ∑ i, rationalMovingOffer E d time S i c ∧
      (∀ a, gridSumData a → t.data a = s.data a) ∧ (∀ a, gridSumIndex a → t.index a = s.index a) := by
  let B := m*(16*m+100)+101
  let I (j : ℕ) (u : RAM.Memory ℚ) : Prop :=
    EncodedSearchState E q δ S u ∧ u.data Scalar.offerSum = movingOfferPrefix E S d c time j ∧
    (∀ a, gridSumData a → u.data a = s.data a) ∧ (∀ a, gridSumIndex a → u.index a = s.index a)
  have hData (a) (ha : gridSumData a) : 55 < a ∧ ¬ gridOfferDataScratch a ∧ a ≠ Scalar.offerSum := by
    simp [gridSumData] at ha
    rcases ha with h | h | h | h | h | h | h | h | h | h <;> subst a <;>
      unfold gridOfferDataScratch <;> decide
  have hIndex (a) (ha : gridSumIndex a) : 50 < a ∧ ¬ gridOfferIndexScratch a ∧
      a ≠ Address.utilityRow ∧ a ≠ Address.amountRow ∧ a ≠ Address.row ∧ a ≠ Address.offsetCounter := by
    simp [gridSumIndex] at ha
    rcases ha with h | h | h | h | h | h | h | h <;> subst a <;>
      unfold gridOfferIndexScratch <;> decide
  have hInit : I 0 (voterScanStart s) := by
    refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
    · apply hS.frame
      · exact fun _ _ => rfl
      · intro a ha
        simp [encodedPointers] at ha
        rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
    · simpa [voterScanStart, movingOfferPrefix] using hZero
    · intro a ha
      have h := hIndex a ha
      simp [voterScanStart, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]
  obtain ⟨t, k, hk, e, _, H⟩ :=
    forVoters_correct P s n m B (.seq gridOffer (.op (.add Scalar.offerSum Scalar.offerSum Scalar.offer)))
      I hs hS.voters hS.candidates hInit (by
      intro j hj u hu hCur H
      let i : Fin n := ⟨j, hj⟩
      obtain ⟨hEnc, hAcc, hID, hII⟩ := H
      have huA : u.index Address.utilityRow = u.index Address.utilityBase + i.val*m := by
        rw [hCur.utility, hEnc.utilityBase, hS.utilityBase]
      have hpA : u.index Address.amountRow = u.index Address.amountBase + i.val*m := by
        rw [hCur.amount, hEnc.amountBase, hS.amountBase]
      have huRem : u.index Address.removalOffset = d.val := (hII _ (by simp [gridSumIndex])).trans hRem
      have huMask : u.index Address.removalSelected = u.index Address.selectedBase + d.val := by
        rw [hII _ (by simp [gridSumIndex]), hMask, hS.selectedBase, hEnc.selectedBase]
      have huTarget : u.index Address.targetOffset = c.val := (hII _ (by simp [gridSumIndex])).trans hTarget
      have huTime : u.data Scalar.gridTime = time := (hID _ (by simp [gridSumData])).trans hTime
      obtain ⟨v, l, hl, eOffer, hVal, _, hEncV, hVD, hVI⟩ :=
        gridOffer_correct P E q δ S u d c time i hEnc hu hd huRem huMask huTarget huA hpA huTime (hOffer i)
      have hSafeV := eOffer.safe_end
      let w := v.putData Scalar.offerSum (v.data Scalar.offerSum + v.data Scalar.offer)
      have hNew : v.data Scalar.offerSum + v.data Scalar.offer = movingOfferPrefix E S d c time (j+1) := by
        rw [hVD _ (by decide) (by simp [gridOfferDataScratch]), hAcc, hVal]
        exact (movingOfferPrefix_succ E S d c time i).symm
      have hw : w.AllData P := hSafeV.putData _ (hNew.symm ▸ hSum (j+1) (by omega))
      have eAdd := RAM.Block.Eval.op_add v Scalar.offerSum Scalar.offerSum Scalar.offer hSafeV hw
      have hCurW : VoterCursor s n m j w := by
        exact ⟨hEncV.voters, hEncV.candidates,
          (hVI _ (by decide) (by simp [gridOfferIndexScratch])).trans hCur.row,
          (hVI _ (by decide) (by simp [gridOfferIndexScratch])).trans hCur.utility,
          (hVI _ (by decide) (by simp [gridOfferIndexScratch])).trans hCur.amount⟩
      refine ⟨w, l+1, by dsimp [B]; omega, eOffer.seq eAdd, hCurW, ?_, ?_, ?_, ?_⟩
      · apply hEncV.frame
        · intro a ha
          have hne : a ≠ Scalar.offerSum := by
            rcases ha with h | h
            · simp at h
              rcases h with h | h | h | h | h | h | h | h | h <;> subst a <;> decide
            · change a ≠ 75
              omega
          exact RAM.Memory.putData_ne _ hne _
        · intro a ha
          simp [encodedPointers] at ha
          rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
      · change w.data Scalar.offerSum = _
        exact (RAM.Memory.putData_same v Scalar.offerSum _).trans hNew
      · intro a ha
        obtain ⟨h1, h2, h3⟩ := hData a ha
        change w.data a = s.data a
        exact (RAM.Memory.putData_ne _ h3 _).trans ((hVD _ h1 h2).trans (hID a ha))
      · intro a ha
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hIndex a ha
        simp only [voterScanAdvance, RAM.Memory.putIndex_ne _ h3, RAM.Memory.putIndex_ne _ h4,
          RAM.Memory.putIndex_ne _ h5, RAM.Memory.putIndex_ne _ h6]
        exact (hVI a h1 h2).trans (hII a ha))
  have hBound : B+8*m+9 = m*(16*m+108)+110 := by dsimp [B]; ring
  have hk' : n * (B+8*m+9) ≤ n*(m*(16*m+108)+120) := by
    rw [hBound]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨t, k, by omega, e, H.1, H.2.1.trans (movingOfferPrefix_all E S d c time), H.2.2⟩

private theorem gridFindCandidate_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (start s : RAM.Memory ℚ) (d c : Fin m) (time : ℚ)
    (hStart : EncodedSearchState E q δ S start) (hS : EncodedSearchState E q δ S s)
    (hs : s.AllData P) (hd : d ∉ S.selected) (hc : c ∉ S.selected) (hcd : c ≠ d)
    (hCursor : ColumnCursor start m c.val s)
    (hRem : s.index Address.removalOffset = d.val)
    (hMask : s.index Address.removalSelected = s.index Address.selectedBase + d.val)
    (hTime : s.data Scalar.gridTime = time) (hFound : s.data Scalar.found = 0)
    (safe : MovingCandidatesSafe P E q S d time) :
    ∃ t k, k ≤ n*(m*(16*m+108)+120)+20 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) gridFindCandidate s k t ∧
      EncodedSearchState E q δ S t ∧ ColumnCursor start m c.val t ∧
      t.data Scalar.found = (if excessiveGridOffer E q S d time c then 1 else 0) ∧
      t.index Address.targetOffset = c.val ∧
      (excessiveGridOffer E q S d time c → t.index Address.targetSelected = s.index Address.selectedPointer) ∧
      (∀ a, gridSumData a → a ≠ Scalar.columnCap → a ≠ Scalar.found → t.data a = s.data a) ∧
      (∀ a, gridSumIndex a → a ≠ Address.targetOffset → a ≠ Address.targetSelected →
        t.index a = s.index a) := by
  have hCost : s.data (s.index Address.costPointer) = E.cost c := by
    rw [hCursor.cost, hStart.costBase, ← hS.costBase, hS.costs]
  let s1 := s.putIndex Address.targetOffset (s.index Address.column)
  have hs1 : s1.AllData P := hs
  have e1 := RAM.Block.Eval.op_addrCopy s Address.targetOffset Address.column hs hs1
  let s2 := s1.putData Scalar.cost (s1.data (s1.index Address.costPointer))
  have hs2 : s2.AllData P := hs1.putData _ (hs1 _)
  have e2 := RAM.Block.Eval.op_load s1 Scalar.cost Address.costPointer hs1 hs2
  have hQ : s2.data Scalar.q = q := by simpa [s2, s1] using hS.rate
  have hC : s2.data Scalar.cost = E.cost c := by simpa [s2, s1] using hCost
  let s3 := s2.putData Scalar.columnCap (s2.data Scalar.q * s2.data Scalar.cost)
  have hs3 : s3.AllData P := hs2.putData _ (by rw [hQ, hC]; exact safe.cap c)
  have e3 := RAM.Block.Eval.op_mul s2 Scalar.columnCap Scalar.q Scalar.cost hs2 hs3
  let s4 := s3.putData Scalar.offerSum 0
  have hs4 : s4.AllData P := hs3.putData _ (by
    have hZeroS : s3.data Scalar.zero = 0 := by simpa [s3, s2, s1] using hS.zero
    exact hZeroS ▸ hs3 Scalar.zero)
  have e4 := RAM.Block.Eval.op_const s3 Scalar.offerSum 0 hs3 hs4
  have hSData (a) (h1 : a ≠ Scalar.offerSum) (h2 : a ≠ Scalar.columnCap) (h3 : a ≠ Scalar.cost) :
      s4.data a = s.data a := by simp [s4, s3, s2, s1, h1, h2, h3]
  have hSIndex (a) (ha : a ≠ Address.targetOffset) : s4.index a = s.index a := by
    simp [s4, s3, s2, s1, ha]
  have hFrame : SelectionFrame s s4 := by
    refine ⟨?_, ?_, hSData _ (by decide) (by decide) (by decide), ?_⟩
    · intro a ha
      exact hSIndex a (by change a ≠ 98; change a ≤ 83 at ha; omega)
    · intro a ha
      change a ≤ 64 at ha
      exact hSData a (by change a ≠ 75; omega) (by change a ≠ 70; omega) (by change a ≠ 69; omega)
    · intro a ha
      exact hSData a (by change a ≠ 75; omega) (by change a ≠ 70; omega) (by change a ≠ 69; omega)
  have hs4Enc := hFrame.preserves hS
  have hRem' := (hSIndex Address.removalOffset (by decide)).trans hRem
  have hMask' : s4.index Address.removalSelected = s4.index Address.selectedBase + d.val := by
    rw [hSIndex _ (by decide), hMask, hSIndex _ (by decide)]
  have hTarget : s4.index Address.targetOffset = c.val := by
    simp [s4, s3, s2, s1, hCursor.column]
  have hTime' := (hSData Scalar.gridTime (by decide) (by decide) (by decide)).trans hTime
  obtain ⟨v, k, hk, eSum, hEncV, hSum, hVD, hVI⟩ :=
    gridOfferSumBlock_correct P E q δ S s4 d c time hs4Enc hs4 hd hRem' hMask'
      hTarget hTime' (RAM.Memory.putData_same ..) (safe.offer c hcd hc) (safe.prefixes c hcd hc)
  have hCap : v.data Scalar.columnCap = q * E.cost c := by
    rw [hVD _ (by simp [gridSumData])]
    simp [s4, s3, hQ, hC]
  have hFoundV := (hVD Scalar.found (by simp [gridSumData])).trans
    ((hSData _ (by decide) (by decide) (by decide)).trans hFound)
  have hTargetV := (hVI Address.targetOffset (by simp [gridSumIndex])).trans hTarget
  have hDataV (a) (ha : gridSumData a) (h1 : a ≠ Scalar.columnCap) :
      v.data a = s.data a := by
    rw [hVD a ha]
    simp [gridSumData] at ha
    have h₂ : a ≠ Scalar.offerSum := by
      rcases ha with h | h | h | h | h | h | h | h | h | h <;> subst a <;> decide
    have h₃ : a ≠ Scalar.cost := by
      rcases ha with h | h | h | h | h | h | h | h | h | h <;> subst a <;> decide
    exact hSData a h₂ h1 h₃
  have hIndexV (a) (ha : gridSumIndex a) (hx : a ≠ Address.targetOffset) :
      v.index a = s.index a :=
    (hVI a ha).trans (hSIndex a hx)
  have hCurV : ColumnCursor start m c.val v :=
    ⟨hEncV.candidates,
      (hIndexV _ (by simp [gridSumIndex]) (by decide)).trans hCursor.column,
      (hIndexV _ (by simp [gridSumIndex]) (by decide)).trans hCursor.cost,
      (hIndexV _ (by simp [gridSumIndex]) (by decide)).trans hCursor.selected⟩
  have hSafeV := eSum.safe_end
  have eStart : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.addrCopy Address.targetOffset Address.column, .load Scalar.cost Address.costPointer,
        .mul Scalar.columnCap Scalar.q Scalar.cost, .const Scalar.offerSum 0]) s 4 s4 :=
    e1.seq (e2.seq (e3.seq (e4.seq (.skip hs4))))
  let guard := RAM.Cond.scalarLT Scalar.columnCap Scalar.offerSum
  by_cases hBad : q * E.cost c < ∑ i, rationalMovingOffer E d time S i c
  · have hTrue : guard.test v = true := by simp [guard, RAM.Cond.test, hCap, hSum, hBad]
    let u := v.putData Scalar.found 1
    have hOne : P 1 := hEncV.one ▸ hSafeV Scalar.one
    have hu : u.AllData P := hSafeV.putData _ hOne
    let t := u.putIndex Address.targetSelected (u.index Address.selectedPointer)
    have ht : t.AllData P := hu
    have e5 := RAM.Block.Eval.op_const v Scalar.found 1 hSafeV hu
    have e6 := RAM.Block.Eval.op_addrCopy u Address.targetSelected Address.selectedPointer hu ht
    have hFrameT : SelectionFrame v t := by
      refine ⟨?_, ?_, by simp [t,u], ?_⟩
      · intro a ha
        have hn : a ≠ Address.targetSelected := by change a ≠ 97; change a ≤ 83 at ha; omega
        simp [t,u,hn]
      · intro a ha
        have hn : a ≠ Scalar.found := by change a ≠ 78; change a ≤ 64 at ha; omega
        simp [t,u,hn]
      · intro a ha
        have hn : a ≠ Scalar.found := by change a ≠ 78; omega
        simp [t,u,hn]
    have hCurT : ColumnCursor start m c.val t := by
      constructor <;> simp [t, u, hCurV.width, hCurV.column, hCurV.cost, hCurV.selected]
    refine ⟨t, 4+(k+(1+(1+(1+0))+1)), by omega,
      eStart.seq (eSum.seq (.branchTrue hTrue (e5.seq (e6.seq (.skip ht))))),
      hFrameT.preserves hEncV, hCurT, ?_, ?_, ?_, ?_, ?_⟩
    · simp [t,u,excessiveGridOffer,hc,hcd,hBad]
    · simp [t,u,hTargetV]
    · intro _
      simp [t,u,hIndexV Address.selectedPointer (by simp [gridSumIndex]) (by decide)]
    · intro a ha h1 h2
      simp only [t, u, RAM.Memory.putIndex_data, RAM.Memory.putData_ne _ h2]
      exact hDataV a ha h1
    · intro a ha h1 h2
      simp only [t, u, RAM.Memory.putData_index, RAM.Memory.putIndex_ne _ h2]
      exact hIndexV a ha h1
  · have hFalse : guard.test v = false := by simp [guard, RAM.Cond.test, hCap, hSum, hBad]
    refine ⟨v, 4+(k+(1+0)), by omega,
      eStart.seq (eSum.seq (.branchFalse hFalse (.skip hSafeV))), hEncV, hCurV, ?_, hTargetV,
      ?_, fun a ha hb _ => hDataV a ha hb, fun a ha hb _ => hIndexV a ha hb⟩
    · simpa [excessiveGridOffer,hc,hcd,hBad] using hFoundV
    · simp [excessiveGridOffer,hc,hcd,hBad]

theorem gridFind_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d : Fin m) (nextTime : ℚ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hd : d ∉ S.selected)
    (hRem : s.index Address.removalOffset = d.val)
    (hRemMask : s.index Address.removalSelected = s.index Address.selectedBase + d.val)
    (hT : s.data Scalar.nextTime = nextTime)
    (safe : MovingCandidatesSafe P E q S d nextTime) :
    ∃ t k, k ≤ m*(n*(m*(16*m+120)+140)+50)+10 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) gridFind s k t ∧ EncodedSearchState E q δ S t ∧
      t.index Address.removalOffset = d.val ∧
      t.index Address.removalSelected = t.index Address.selectedBase + d.val ∧
      t.data Scalar.time = s.data Scalar.time ∧ t.data Scalar.nextTime = nextTime ∧
      t.data Scalar.grid = s.data Scalar.grid ∧ t.data Scalar.gridIndex = s.data Scalar.gridIndex ∧
      t.data Scalar.passFuel = s.data Scalar.passFuel ∧ t.data Scalar.outerRemaining = s.data Scalar.outerRemaining ∧
      t.data Scalar.inserting = s.data Scalar.inserting ∧
      t.index Address.insertionCounter = s.index Address.insertionCounter ∧
      match movingGridChoice E q S d nextTime with
      | none => t.data Scalar.found = 0
      | some c => t.data Scalar.found = 1 ∧ t.index Address.targetOffset = c.val ∧
        t.index Address.targetSelected = t.index Address.selectedBase + c.val := by
  classical
  let s1 := s.putData Scalar.found 0
  have hs1 : s1.AllData P := hs.putData _ (hS.zero ▸ hs Scalar.zero)
  have e1 := RAM.Block.Eval.op_const s Scalar.found 0 hs hs1
  let start := s1.putData Scalar.gridTime (s1.data Scalar.nextTime)
  have hStart : start.AllData P := hs1.putData _ (hs1 _)
  have e2 := RAM.Block.Eval.op_copy s1 Scalar.gridTime Scalar.nextTime hs1 hStart
  have hStartFrame : SelectionFrame s start := by
    refine ⟨fun _ _ => rfl, ?_, by simp [start,s1], ?_⟩
    · intro a ha
      have h1 : a ≠ Scalar.found := by change a ≠ 78; change a ≤ 64 at ha; omega
      have h2 : a ≠ Scalar.gridTime := by change a ≠ 105; change a ≤ 64 at ha; omega
      simp [start,s1,h1,h2]
    · intro a ha
      have h1 : a ≠ Scalar.found := by change a ≠ 78; omega
      have h2 : a ≠ Scalar.gridTime := by change a ≠ 105; omega
      simp [start,s1,h1,h2]
  have hStartEnc := hStartFrame.preserves hS
  let stableData (a : ℕ) : Prop :=
    a ∈ ([Scalar.gridTime, Scalar.time, Scalar.nextTime, Scalar.grid, Scalar.gridIndex,
      Scalar.passFuel, Scalar.outerRemaining, Scalar.inserting] : List ℕ)
  let stableIndex (a : ℕ) : Prop :=
    a ∈ ([Address.removalOffset, Address.removalSelected, Address.insertionCounter] : List ℕ)
  have stableDataFacts (a) (ha : stableData a) : gridSumData a ∧ a ≠ Scalar.mask ∧
      a ≠ Scalar.columnCap ∧ a ≠ Scalar.found := by
    simp [stableData] at ha
    rcases ha with h | h | h | h | h | h | h | h <;> subst a <;> simp [gridSumData]
  have stableIndexFacts (a) (ha : stableIndex a) : gridSumIndex a ∧
      a ≠ Address.costPointer ∧ a ≠ Address.selectedPointer ∧ a ≠ Address.column ∧
      a ≠ Address.targetOffset ∧ a ≠ Address.targetSelected := by
    simp [stableIndex] at ha
    rcases ha with h | h | h <;> subst a <;> simp [gridSumIndex]
  let I (j : ℕ) (u : RAM.Memory ℚ) : Prop :=
    EncodedSearchState E q δ S u ∧ EqualityRegisters u (gridChoicePrefix E q S d nextTime j) ∧
      (∀ a, stableData a → u.data a = start.data a) ∧
      (∀ a, stableIndex a → u.index a = start.index a)
  have hAdvance (j : ℕ) (v : RAM.Memory ℚ) (hEnc : EncodedSearchState E q δ S v)
      (hReg : EqualityRegisters v (gridChoicePrefix E q S d nextTime j))
      (hData : ∀ a, stableData a → v.data a = start.data a)
      (hIndex : ∀ a, stableIndex a → v.index a = start.index a) :
      I j (columnScanAdvance v) := by
    refine ⟨?_, ?_, hData, ?_⟩
    · apply hEnc.frame
      · exact fun _ _ => rfl
      · intro a ha
        simp [encodedPointers] at ha
        rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
    · cases h : gridChoicePrefix E q S d nextTime j <;>
        simpa [h, EqualityRegisters, columnScanAdvance] using hReg
    · intro a ha
      obtain ⟨_, h1, h2, h3, _, _⟩ := stableIndexFacts a ha
      simpa [columnScanAdvance, h1, h2, h3] using hIndex a ha
  have hInit : I 0 (columnScanStart start) := by
    refine ⟨?_, by simp [EqualityRegisters, gridChoicePrefix, columnScanStart, start, s1],
      fun _ _ => rfl, ?_⟩
    · apply hStartEnc.frame
      · exact fun _ _ => rfl
      · intro a ha
        simp [encodedPointers] at ha
        rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
    · intro a ha
      obtain ⟨_, h1, h2, h3, _, _⟩ := stableIndexFacts a ha
      simp [columnScanStart, h1, h2, h3]
  let foundTest := RAM.Cond.scalarLT Scalar.zero Scalar.found
  let maskTest := RAM.Cond.scalarLT Scalar.zero Scalar.mask
  let leftTest := RAM.Cond.addrLT Address.column Address.removalOffset
  let rightTest := RAM.Cond.addrLT Address.removalOffset Address.column
  let examine := RAM.Block.branch leftTest gridFindCandidate (.branch rightTest gridFindCandidate .skip)
  let body := RAM.Block.seq (.op (.load Scalar.mask Address.selectedPointer))
    (.branch foundTest .skip (.branch maskTest .skip examine))
  let B := n*(m*(16*m+108)+120)+26
  obtain ⟨t, k, hk, hEval, _, hIt⟩ := forColumns_correct P start m B body I hStart hStartEnc.candidates
    hInit (by
      intro j hj u hu hCursor H
      let c : Fin m := ⟨j, hj⟩
      obtain ⟨hEnc, hReg, hD, hI⟩ := H
      have hMaskRead : u.data (u.index Address.selectedPointer) = if c ∈ S.selected then 1 else 0 := by
        rw [hCursor.selected, hStartEnc.selectedBase, ← hEnc.selectedBase]
        exact hEnc.selected c
      let v := u.putData Scalar.mask (u.data (u.index Address.selectedPointer))
      have hv : v.AllData P := hu.putData _ (hu _)
      have eLoad := RAM.Block.Eval.op_load u Scalar.mask Address.selectedPointer hu hv
      have hVEnc : EncodedSearchState E q δ S v := by
        apply hEnc.frame
        · intro a ha
          have hn : a ≠ Scalar.mask := by
            rcases ha with h | h
            · simp at h
              rcases h with h | h | h | h | h | h | h | h | h <;> subst a <;> decide
            · change a ≠ 67
              omega
          exact RAM.Memory.putData_ne _ hn _
        · exact fun _ _ => rfl
      have hCurV : ColumnCursor start m j v :=
        ⟨hCursor.width, hCursor.column, hCursor.cost, hCursor.selected⟩
      have hVD (a) (ha : stableData a) : v.data a = start.data a :=
        (RAM.Memory.putData_ne _ (stableDataFacts a ha).2.1 _).trans (hD a ha)
      have hVI (a) (ha : stableIndex a) : v.index a = start.index a := hI a ha
      have hRegV : EqualityRegisters v (gridChoicePrefix E q S d nextTime j) := by
        cases h : gridChoicePrefix E q S d nextTime j <;> simpa [h, EqualityRegisters, v] using hReg
      have hNext : gridChoicePrefix E q S d nextTime (j+1) =
          (gridChoicePrefix E q S d nextTime j).orElse
            (fun _ => if excessiveGridOffer E q S d nextTime c then some c else none) :=
        gridChoicePrefix_succ E q S d c nextTime
      cases hPrev : gridChoicePrefix E q S d nextTime j with
      | some b =>
        have hSome : EqualityRegisters v (some b) := hPrev ▸ hRegV
        have hOne : v.data Scalar.found = 1 := hSome.1
        have hTest : foundTest.test v = true := by simp [foundTest, RAM.Cond.test, hVEnc.zero, hOne]
        refine ⟨v, 3, by dsimp [B]; omega, eLoad.seq (.branchTrue hTest (.skip hv)), hCurV, ?_⟩
        apply hAdvance _ _ hVEnc _ hVD hVI
        rw [hNext, hPrev]
        simpa [hPrev] using hRegV
      | none =>
        have hNo : v.data Scalar.found = 0 := by simpa [hPrev, EqualityRegisters] using hRegV
        have hFoundTest : foundTest.test v = false := by simp [foundTest, RAM.Cond.test, hVEnc.zero, hNo]
        by_cases hc : c ∈ S.selected
        · have hM : v.data Scalar.mask = 1 := by simp [v,hMaskRead,hc]
          have hMaskTest : maskTest.test v = true := by simp [maskTest,RAM.Cond.test,hVEnc.zero,hM]
          refine ⟨v, 4, by dsimp [B]; omega,
            eLoad.seq (.branchFalse hFoundTest (.branchTrue hMaskTest (.skip hv))), hCurV, ?_⟩
          apply hAdvance _ _ hVEnc _ hVD hVI
          simpa [hNext,hPrev,excessiveGridOffer,hc,EqualityRegisters] using hNo
        · have hM : v.data Scalar.mask = 0 := by simp [v,hMaskRead,hc]
          have hMaskTest : maskTest.test v = false := by simp [maskTest,RAM.Cond.test,hVEnc.zero,hM]
          have hvRem : v.index Address.removalOffset = d.val :=
            (hVI _ (by simp [stableIndex])).trans hRem
          have hvMask : v.index Address.removalSelected = v.index Address.selectedBase + d.val := by
            rw [hVI _ (by simp [stableIndex]), show start.index Address.removalSelected =
              s.index Address.removalSelected from rfl, hRemMask, hS.selectedBase, hVEnc.selectedBase]
          by_cases hcd : c = d
          · have hEq : v.index Address.column = v.index Address.removalOffset := by
              rw [hCurV.column, hvRem]
              exact congrArg Fin.val hcd
            have hL : leftTest.test v = false := by simp [leftTest,RAM.Cond.test,hEq]
            have hR : rightTest.test v = false := by simp [rightTest,RAM.Cond.test,hEq]
            refine ⟨v, 5, by dsimp [B]; omega,
              eLoad.seq (.branchFalse hFoundTest (.branchFalse hMaskTest
                (.branchFalse hL (.branchFalse hR (.skip hv))))), hCurV, ?_⟩
            apply hAdvance _ _ hVEnc _ hVD hVI
            simpa [hNext,hPrev,excessiveGridOffer,hcd,EqualityRegisters] using hNo
          · have hvTime : v.data Scalar.gridTime = nextTime := by
              rw [hVD _ (by simp [stableData])]
              simpa [start,s1] using hT
            obtain ⟨w, l, hl, eProbe, hEncW, hCurW, hFoundW, hOffsetW, hSelW, hDW, hIW⟩ :=
              gridFindCandidate_correct P E q δ S start v d c nextTime hStartEnc hVEnc hv hd hc hcd
                hCurV hvRem hvMask hvTime hNo safe
            have hExamine : ∃ l', l' ≤ l+3 ∧ RAM.Block.Eval (RAM.Memory.AllData P) examine v l' w := by
              have hne : v.index Address.column ≠ v.index Address.removalOffset :=
                fun he => hcd (Fin.ext ((hCurV.column.symm.trans he).trans hvRem))
              rcases lt_or_gt_of_ne hne with hLt | hGt
              · have hL : leftTest.test v = true := by simp [leftTest,RAM.Cond.test,hLt]
                exact ⟨1+l+1, by omega, .branchTrue hL eProbe⟩
              · have hL : leftTest.test v = false := by simp [leftTest,RAM.Cond.test,not_lt_of_gt hGt]
                have hR : rightTest.test v = true := by simp [rightTest,RAM.Cond.test,hGt]
                exact ⟨1+(1+l+1), by omega, .branchFalse hL (.branchTrue hR eProbe)⟩
            obtain ⟨l', hl', eProbe'⟩ := hExamine
            refine ⟨w, 1+(1+(1+l')), by dsimp [B]; omega,
              eLoad.seq (.branchFalse hFoundTest (.branchFalse hMaskTest eProbe')), hCurW, ?_⟩
            apply hAdvance _ _ hEncW
            · rw [hNext,hPrev]
              by_cases hBad : excessiveGridOffer E q S d nextTime c
              · have hF : w.data Scalar.found = 1 := by simpa [hBad] using hFoundW
                have hAddr : w.index Address.targetSelected = w.index Address.selectedBase + c.val :=
                  (hSelW hBad).trans (hCurV.selected.trans
                    (congrArg (· + c.val) (hStartEnc.selectedBase.trans hEncW.selectedBase.symm)))
                simpa [EqualityRegisters,hBad] using And.intro hF (And.intro hOffsetW hAddr)
              · simpa [EqualityRegisters,hBad] using hFoundW
            · intro a ha
              obtain ⟨h1, _, h2, h3⟩ := stableDataFacts a ha
              exact (hDW a h1 h2 h3).trans (hVD a ha)
            · intro a ha
              obtain ⟨h1, _, _, _, h2, h3⟩ := stableIndexFacts a ha
              exact (hIW a h1 h2 h3).trans (hVI a ha))
  obtain ⟨hEncT,hRegT,hDataT,hIndexT⟩ := hIt
  have hBound : n*(m*(16*m+108)+120) ≤ n*(m*(16*m+120)+140) := by
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by decide))
  have hBound' : m*(B+5) ≤ m*(n*(m*(16*m+120)+140)+50) :=
    Nat.mul_le_mul_left _ (by dsimp [B]; omega)
  have hExec : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.const Scalar.found 0, .copy Scalar.gridTime Scalar.nextTime]) s 2 start :=
    e1.seq (e2.seq (.skip hStart))
  refine ⟨t, 2+k, by omega, hExec.seq hEval, hEncT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hIndexT _ (by simp [stableIndex])).trans hRem
  · rw [hIndexT _ (by simp [stableIndex]), show start.index Address.removalSelected =
      s.index Address.removalSelected from rfl, hRemMask, hS.selectedBase, hEncT.selectedBase]
  · simpa [start,s1] using hDataT Scalar.time (by simp [stableData])
  · exact (hDataT Scalar.nextTime (by simp [stableData])).trans (by simpa [start,s1] using hT)
  · simpa [start,s1] using hDataT Scalar.grid (by simp [stableData])
  · simpa [start,s1] using hDataT Scalar.gridIndex (by simp [stableData])
  · simpa [start,s1] using hDataT Scalar.passFuel (by simp [stableData])
  · simpa [start,s1] using hDataT Scalar.outerRemaining (by simp [stableData])
  · simpa [start,s1] using hDataT Scalar.inserting (by simp [stableData])
  · exact hIndexT _ (by simp [stableIndex])
  · exact gridChoicePrefix_all E q S d nextTime ▸ hRegT

def movingInsertedPrefix (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) (j : ℕ) : RationalSearchState n m :=
  { S with amount := fun i x =>
    if i.val < j ∧ x = c then rationalMovingOffer E d time S i c else S.amount i x }

theorem movingInsertedPrefix_row (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) (i : Fin n) :
    (movingInsertedPrefix E S d c time i.val).amount i = S.amount i := by
  funext x
  simp [movingInsertedPrefix]

theorem movingInsertedPrefix_write (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) (i : Fin n) :
    let U := movingInsertedPrefix E S d c time i.val
    { U with amount := (Function.update U.amount i
      (Function.update (U.amount i) c (rationalMovingOffer E d time S i c))) } =
      movingInsertedPrefix E S d c time (i.val + 1) := by
  classical
  intro U
  apply congrArg (RationalSearchState.mk S.selected)
  funext j x
  by_cases hji : j = i
  · subst j
    rw [Function.update_self]
    by_cases hx : x = c
    · subst x
      simp [movingInsertedPrefix]
    · simp [Function.update_of_ne hx, U, movingInsertedPrefix, hx]
  · rw [Function.update_of_ne hji]
    have hle : j < i ↔ j ≤ i := ⟨le_of_lt, fun h => lt_of_le_of_ne h hji⟩
    simp [U, movingInsertedPrefix, hle]

theorem movingInsertedPrefix_all (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) :
    { movingInsertedPrefix E S d c time n with selected := insert c S.selected } =
      movingGridInsert E S d c time := by
  apply congrArg (RationalSearchState.mk (insert c S.selected))
  funext i c'
  simp [movingInsertedPrefix, i.isLt]

theorem insertOnGrid_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d c : Fin m) (time : ℚ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hd : d ∉ S.selected) (hc : c ∉ S.selected) (hcd : c ≠ d)
    (hRem : s.index Address.removalOffset = d.val)
    (hRemMask : s.index Address.removalSelected = s.index Address.selectedBase + d.val)
    (hTarget : s.index Address.targetOffset = c.val)
    (hTargetMask : s.index Address.targetSelected = s.index Address.selectedBase + c.val)
    (hT : s.data Scalar.time = time)
    (safe : ∀ (U : RationalSearchState n m),
      U.selected = S.selected →
      (∀ i x, x ≠ c → U.amount i x = S.amount i x) →
      (∀ i, U.amount i c = S.amount i c ∨ U.amount i c = rationalMovingOffer E d time S i c) →
      ∀ i, MovingOfferSafe P E U d c time i) :
    ∃ t k, k ≤ n*(m*(16*m+120)+140)+10 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) insertOnGrid s k t ∧
      EncodedSearchState E q δ (movingGridInsert E S d c time) t ∧
      t.index Address.removalOffset = d.val ∧
      t.index Address.removalSelected = t.index Address.selectedBase + d.val ∧
      t.data Scalar.time = time ∧ t.data Scalar.nextTime = s.data Scalar.nextTime ∧
      t.data Scalar.grid = s.data Scalar.grid ∧ t.data Scalar.gridIndex = s.data Scalar.gridIndex ∧
      t.data Scalar.passFuel = s.data Scalar.passFuel ∧ t.data Scalar.outerRemaining = s.data Scalar.outerRemaining ∧
      t.data Scalar.inserting = s.data Scalar.inserting ∧
      t.index Address.insertionCounter = s.index Address.insertionCounter := by
  classical
  let start := s.putData Scalar.gridTime (s.data Scalar.time)
  have hStart : start.AllData P := hs.putData _ (hs _)
  have eStart := RAM.Block.Eval.op_copy s Scalar.gridTime Scalar.time hs hStart
  have hStartFrame : SelectionFrame s start := by
    refine ⟨fun _ _ => rfl, ?_, by simp [start], ?_⟩
    · intro a ha
      have hn : a ≠ Scalar.gridTime := by change a ≠ 105; change a ≤ 64 at ha; omega
      exact RAM.Memory.putData_ne _ hn _
    · intro a ha
      have hn : a ≠ Scalar.gridTime := by change a ≠ 105; omega
      exact RAM.Memory.putData_ne _ hn _
  have hStartEnc := hStartFrame.preserves hS
  let B := m*(16*m+100)+101
  let I (j : ℕ) (u : RAM.Memory ℚ) : Prop :=
    EncodedSearchState E q δ (movingInsertedPrefix E S d c time j) u ∧
    (∀ a, gridSumData a → u.data a = start.data a) ∧ (∀ a, gridSumIndex a → u.index a = start.index a)
  have hData (a) (ha : gridSumData a) : 55 < a ∧ ¬ gridOfferDataScratch a ∧ a ≤ 106 := by
    simp [gridSumData] at ha
    rcases ha with h | h | h | h | h | h | h | h | h | h <;> subst a <;>
      unfold gridOfferDataScratch <;> decide
  have hIndex (a) (ha : gridSumIndex a) : 50 < a ∧ ¬ gridOfferIndexScratch a ∧
      a ≠ Address.utilityRow ∧ a ≠ Address.amountRow ∧ a ≠ Address.row ∧ a ≠ Address.offsetCounter := by
    simp [gridSumIndex] at ha
    rcases ha with h | h | h | h | h | h | h | h <;> subst a <;>
      unfold gridOfferIndexScratch <;> decide
  have hInit : I 0 (voterScanStart start) := by
    refine ⟨?_, fun _ _ => rfl, ?_⟩
    · have hEq : movingInsertedPrefix E S d c time 0 = S := by
        cases S
        simp [movingInsertedPrefix]
      rw [hEq]
      apply hStartEnc.frame
      · exact fun _ _ => rfl
      · intro a ha
        simp [encodedPointers] at ha
        rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
    · intro a ha
      obtain ⟨_, _, hu, hp, hr, _⟩ := hIndex a ha
      simp [voterScanStart, hu,hp,hr]
  obtain ⟨v,k,hk,eVoters,_,hLast⟩ := forVoters_correct P start n m B
    (.seq gridOffer (.op (.store Address.amountTarget Scalar.offer))) I
    hStart hStartEnc.voters hStartEnc.candidates hInit (by
      intro j hj u hu hCur H
      let i : Fin n := ⟨j,hj⟩
      let U := movingInsertedPrefix E S d c time j
      obtain ⟨hEnc,hIData,hIIndex⟩ := H
      have hSel : U.selected = S.selected := rfl
      have hDAbs : d ∉ U.selected := hSel.symm ▸ hd
      have hU : u.index Address.utilityRow = u.index Address.utilityBase+i.val*m := by
        rw [hCur.utility, hEnc.utilityBase, hStartEnc.utilityBase]
      have hP : u.index Address.amountRow = u.index Address.amountBase+i.val*m := by
        rw [hCur.amount, hEnc.amountBase, hStartEnc.amountBase]
      have hUOffset := (hIIndex Address.removalOffset (by simp [gridSumIndex])).trans hRem
      have hUMask : u.index Address.removalSelected = u.index Address.selectedBase+d.val := by
        rw [hIIndex _ (by simp [gridSumIndex]), show start.index Address.removalSelected =
          s.index Address.removalSelected from rfl, hRemMask, hS.selectedBase, hEnc.selectedBase]
      have hUC := (hIIndex Address.targetOffset (by simp [gridSumIndex])).trans hTarget
      have hUT : u.data Scalar.gridTime = time := by rw [hIData _ (by simp [gridSumData])]; exact hT
      have hOther (v : Fin n) (x : Fin m) (hx : x ≠ c) :
          U.amount v x = S.amount v x := by simp [U,movingInsertedPrefix,hx]
      have hThis (v : Fin n) : U.amount v c = S.amount v c ∨
          U.amount v c = rationalMovingOffer E d time S v c := by
        by_cases hv : v.val < j <;> simp [U,movingInsertedPrefix,hv]
      obtain ⟨w,l,hl,eOffer,hOffer,hTargetW,hEncW,hDW,hIW⟩ :=
        gridOffer_correct P E q δ U u d c time i hEnc hu hDAbs hUOffset hUMask hUC hU hP hUT
          (safe U hSel hOther hThis i)
      have hAddr : w.index Address.amountTarget = w.index Address.amountBase+i.val*m+c.val := by
        rw [hTargetW,hP,hEncW.amountBase,hEnc.amountBase]
      have hVal : w.data Scalar.offer = rationalMovingOffer E d time S i c := by
        rw [hOffer]
        have hRow : U.amount i = S.amount i := movingInsertedPrefix_row E S d c time i
        simp only [rationalMovingOffer,hSel,hRow]
      have hAddrLarge : 106 < w.index Address.amountTarget := by
        rw [hAddr,hEncW.amountBase]
        unfold stagedInputBase
        omega
      let x := w.putData (w.index Address.amountTarget) (w.data Scalar.offer)
      have hx : x.AllData P := eOffer.safe_end.putData _ (eOffer.safe_end _)
      have eStore := RAM.Block.Eval.op_store w Address.amountTarget Scalar.offer eOffer.safe_end hx
      have hEncX : EncodedSearchState E q δ (movingInsertedPrefix E S d c time (j+1)) x := by
        have hWrite := hEncW.writeAmount i c (rationalMovingOffer E d time S i c)
        rw [movingInsertedPrefix_write E S d c time i] at hWrite
        simpa only [x,hAddr,hVal] using hWrite
      have hCurX : VoterCursor start n m j x :=
        ⟨hEncW.voters,hEncW.candidates,
          (hIW _ (by decide) (by simp [gridOfferIndexScratch])).trans hCur.row,
          (hIW _ (by decide) (by simp [gridOfferIndexScratch])).trans hCur.utility,
          (hIW _ (by decide) (by simp [gridOfferIndexScratch])).trans hCur.amount⟩
      refine ⟨x,l+1,by dsimp [B]; omega,eOffer.seq eStore,hCurX,?_,?_,?_⟩
      · apply hEncX.frame
        · exact fun _ _ => rfl
        · intro a ha
          simp [encodedPointers] at ha
          rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
      · intro a ha
        obtain ⟨h1,h2,h3⟩ := hData a ha
        exact (RAM.Memory.putData_ne _ (Nat.ne_of_lt (h3.trans_lt hAddrLarge)) _).trans
          ((hDW a h1 h2).trans (hIData a ha))
      · intro a ha
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hIndex a ha
        simp only [voterScanAdvance,RAM.Memory.putIndex_ne _ h3,RAM.Memory.putIndex_ne _ h4,
          RAM.Memory.putIndex_ne _ h5,RAM.Memory.putIndex_ne _ h6]
        exact (hIW a h1 h2).trans (hIIndex a ha))
  obtain ⟨hEncV,hVData,hVIndex⟩ := hLast
  have hVMask : v.index Address.targetSelected = v.index Address.selectedBase+c.val := by
    rw [hVIndex _ (by simp [gridSumIndex]), show start.index Address.targetSelected =
      s.index Address.targetSelected from rfl,hTargetMask,hS.selectedBase,hEncV.selectedBase]
  have hVLarge : 106 < v.index Address.targetSelected := by
    rw [hVMask,hEncV.selectedBase]
    unfold stagedInputBase
    omega
  let t := v.putData (v.index Address.targetSelected) (v.data Scalar.one)
  have ht : t.AllData P := eVoters.safe_end.putData _ (eVoters.safe_end _)
  have eLast := RAM.Block.Eval.op_store v Address.targetSelected Scalar.one eVoters.safe_end ht
  have hEncT : EncodedSearchState E q δ (movingGridInsert E S d c time) t := by
    have hWrite := hEncV.writeSelection c true
    have hEq : { movingInsertedPrefix E S d c time n with selected :=
        (insert c (movingInsertedPrefix E S d c time n).selected) } = movingGridInsert E S d c time :=
      movingInsertedPrefix_all E S d c time
    simpa [t,hVMask,hEncV.one,hEq] using hWrite
  have hTD (a) (ha : gridSumData a) : t.data a = start.data a :=
    (RAM.Memory.putData_ne _ (Nat.ne_of_lt ((hData a ha).2.2.trans_lt hVLarge)) _).trans (hVData a ha)
  have hBound : B+8*m+9 = m*(16*m+108)+110 := by dsimp [B]; ring
  have hStep : n*(B+8*m+9) ≤ n*(m*(16*m+120)+140) := by
    rw [hBound]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by decide))
  refine ⟨t,1+(k+1),by omega,eStart.seq (eVoters.seq eLast),hEncT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hVIndex _ (by simp [gridSumIndex])).trans hRem
  · have hx := hVIndex Address.removalSelected (by simp [gridSumIndex])
    change t.index Address.removalSelected = s.index Address.removalSelected at hx
    rw [hx,hRemMask,hS.selectedBase,hEncT.selectedBase]
  · simpa [start] using (hTD Scalar.time (by simp [gridSumData])).trans hT
  · simpa [start] using hTD Scalar.nextTime (by simp [gridSumData])
  · simpa [start] using hTD Scalar.grid (by simp [gridSumData])
  · simpa [start] using hTD Scalar.gridIndex (by simp [gridSumData])
  · simpa [start] using hTD Scalar.passFuel (by simp [gridSumData])
  · simpa [start] using hTD Scalar.outerRemaining (by simp [gridSumData])
  · simpa [start] using hTD Scalar.inserting (by simp [gridSumData])
  · exact hVIndex _ (by simp [gridSumIndex])

/-- The states visible during in-place writes of the new candidate column. -/
def MovingInsertSafe (P : ℚ → Prop) (E : RationalElection n m) (S : RationalSearchState n m)
    (d c : Fin m) (time : ℚ) : Prop :=
  ∀ (U : RationalSearchState n m),
    U.selected = S.selected →
    (∀ i x, x ≠ c → U.amount i x = S.amount i x) →
    (∀ i, U.amount i c = S.amount i c ∨ U.amount i c = rationalMovingOffer E d time S i c) →
    ∀ i, MovingOfferSafe P E U d c time i

def MovingStepSafe (P : ℚ → Prop) (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (time nextTime : ℚ) : Prop :=
  MovingCandidatesSafe P E q S d nextTime ∧
    match movingGridChoice E q S d nextTime with
    | none => True
    | some c => MovingInsertSafe P E S d c time

theorem rationalMovingAdds_append (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (time nextTime : ℚ) (first second : ℕ) :
    rationalMovingAdds E q d time nextTime (first + second) S =
      rationalMovingAdds E q d time nextTime second
        (rationalMovingAdds E q d time nextTime first S) := by
  induction first generalizing S with
  | zero => simp [rationalMovingAdds]
  | succ first ih =>
    rw [Nat.succ_add, rationalMovingAdds_succ, rationalMovingAdds_succ E q S d time nextTime first]
    cases hChoice : movingGridChoice E q S d nextTime with
    | none =>
      cases second with
      | zero => rfl
      | succ second =>
        rw [rationalMovingAdds_succ, hChoice]
    | some c => exact ih _

theorem rationalMovingAdds_removed (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (time nextTime : ℚ) (fuel : ℕ)
    (hd : d ∉ S.selected) :
    d ∉ (rationalMovingAdds E q d time nextTime fuel S).selected := by
  induction fuel generalizing S with
  | zero => exact hd
  | succ fuel ih =>
    rw [rationalMovingAdds_succ]
    cases hChoice : movingGridChoice E q S d nextTime with
    | none => exact hd
    | some c =>
      have hCd := (movingGridChoice_spec E q S d c nextTime hChoice).1
      exact ih _ (by
        change d ∉ insert c S.selected
        simp [Ne.symm hCd, hd])

theorem gridMoves_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d : Fin m) (time nextTime : ℚ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hd : d ∉ S.selected)
    (hRem : s.index Address.removalOffset = d.val)
    (hRemMask : s.index Address.removalSelected = s.index Address.selectedBase + d.val)
    (hT : s.data Scalar.time = time) (hN : s.data Scalar.nextTime = nextTime)
    (safe : ∀ j < m, MovingStepSafe P E q
      (rationalMovingAdds E q d time nextTime j S) d time nextTime) :
    ∃ t k, k ≤ m * (m*(n*(m*(16*m+120)+140)+50) +
      n*(m*(16*m+120)+140) + 100) + 10 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) gridMoves s k t ∧
      EncodedSearchState E q δ (rationalMovingAdds E q d time nextTime m S) t ∧
      t.index Address.removalOffset = d.val ∧
      t.index Address.removalSelected = t.index Address.selectedBase + d.val ∧
      t.data Scalar.time = time ∧ t.data Scalar.nextTime = nextTime ∧
      t.data Scalar.grid = s.data Scalar.grid ∧ t.data Scalar.gridIndex = s.data Scalar.gridIndex ∧
      t.data Scalar.passFuel = s.data Scalar.passFuel ∧ t.data Scalar.outerRemaining = s.data Scalar.outerRemaining := by
  classical
  let Q (j : ℕ) := rationalMovingAdds E q d time nextTime j S
  let start := s.putData Scalar.inserting 1
  have hStart : start.AllData P := hs.putData _ (hS.one ▸ hs Scalar.one)
  have eStart := RAM.Block.Eval.op_const s Scalar.inserting 1 hs hStart
  let value := n*(m*(16*m+120)+140)
  let B := m*(value+50)+value+30
  let test := RAM.Cond.scalarLT Scalar.zero Scalar.inserting
  let found := RAM.Cond.scalarLT Scalar.zero Scalar.found
  let body : RAM.Block := .branch test
    (.seq gridFind (.branch found insertOnGrid (.op (.const Scalar.inserting 0)))) .skip
  let I (j : ℕ) (u : RAM.Memory ℚ) : Prop :=
    u.AllData P ∧ EncodedSearchState E q δ (Q j) u ∧ u.index Address.insertionCounter = j ∧
    u.index Address.removalOffset = d.val ∧
    u.index Address.removalSelected = u.index Address.selectedBase+d.val ∧
    u.data Scalar.time = time ∧ u.data Scalar.nextTime = nextTime ∧
    u.data Scalar.grid = s.data Scalar.grid ∧ u.data Scalar.gridIndex = s.data Scalar.gridIndex ∧
    u.data Scalar.passFuel = s.data Scalar.passFuel ∧ u.data Scalar.outerRemaining = s.data Scalar.outerRemaining ∧
    (u.data Scalar.inserting = 1 ∨
      (u.data Scalar.inserting = 0 ∧ movingGridChoice E q (Q j) d nextTime = none))
  have hData (u : RAM.Memory ℚ) (b : ℚ) (a) (ha : encodedScalars a) :
      (u.putData Scalar.inserting b).data a = u.data a := by
    refine RAM.Memory.putData_ne _ ?_ _
    rcases ha with ha | ha
    · simp at ha
      rcases ha with h | h | h | h | h | h | h | h | h <;> subst a <;> decide
    · change a ≠ 106
      omega
  have hEncStart : EncodedSearchState E q δ (Q 0) start := by
    apply hS.frame
    · exact hData s 1
    · exact fun _ _ => rfl
  have hAdvance (j : ℕ) (u : RAM.Memory ℚ) (hu : u.AllData P)
      (hEnc : EncodedSearchState E q δ (Q (j+1)) u) (hCursor : u.index Address.insertionCounter = j)
      (hRem : u.index Address.removalOffset = d.val)
      (hMask : u.index Address.removalSelected = u.index Address.selectedBase+d.val)
      (hT : u.data Scalar.time = time) (hN : u.data Scalar.nextTime = nextTime)
      (hG : u.data Scalar.grid = s.data Scalar.grid) (hJ : u.data Scalar.gridIndex = s.data Scalar.gridIndex)
      (hP : u.data Scalar.passFuel = s.data Scalar.passFuel)
      (hO : u.data Scalar.outerRemaining = s.data Scalar.outerRemaining)
      (hFlag : u.data Scalar.inserting = 1 ∨
        (u.data Scalar.inserting = 0 ∧ movingGridChoice E q (Q (j+1)) d nextTime = none)) :
      I (j+1) (u.putIndex Address.insertionCounter (u.index Address.insertionCounter+1)) := by
    refine ⟨hu, ?_, ?_, ?_, ?_, hT,hN,hG,hJ,hP,hO,hFlag⟩
    · apply hEnc.frame
      · exact fun _ _ => rfl
      · intro a ha
        simp [encodedPointers] at ha
        rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
    · simp [hCursor]
    · simpa using hRem
    · simpa using hMask
  have hInit : I 0 (start.putIndex Address.insertionCounter 0) := by
    refine ⟨hStart, ?_, RAM.Memory.putIndex_same .., ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
    · apply hEncStart.frame
      · exact fun _ _ => rfl
      · intro a ha
        simp [encodedPointers] at ha
        rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
    · simpa [start] using hRem
    · simpa [start] using hRemMask
    · simpa [start] using hT
    · simpa [start] using hN
    all_goals simp [start]
  have hNext (j : ℕ) : Q (j+1) =
      match movingGridChoice E q (Q j) d nextTime with
      | none => Q j
      | some c => movingGridInsert E (Q j) d c time := by
    change rationalMovingAdds E q d time nextTime (j+1) S = _
    rw [rationalMovingAdds_append E q S d time nextTime j 1,
      rationalMovingAdds_succ E q (Q j) d time nextTime 0]
    split <;> rfl
  obtain ⟨t,k,hk,eRange,hEnd⟩ := RAM.Block.Eval.forRange_invariant
    (safe := RAM.Memory.AllData P) (body := body) Address.insertionCounter Address.candidates m B
    I start hStart hInit
    (fun _ _ H => ⟨H.1, H.2.2.1, H.2.1.candidates⟩) (by
      intro j hj u H
      obtain ⟨hu,hEnc,hCursor,hURem,hUMask,hUTime,hUNext,hUGrid,hUGridIndex,hUPass,hUOuter,hFlag⟩ := H
      rcases hFlag with hGo | ⟨hStop,hNone⟩
      · have hTrue : test.test u = true := by simp [test,RAM.Cond.test,hEnc.zero,hGo]
        have hAbsent := rationalMovingAdds_removed E q S d time nextTime j hd
        have hSafe : MovingStepSafe P E q (Q j) d time nextTime := safe j hj
        obtain ⟨v,l,hl,eFind,hEncV,hVRem,hVMask,hVTime,hVNext,hVGrid,hVGridIndex,hVPass,hVOuter,
            hVFlag,hVCursor,hFound⟩ :=
          gridFind_correct P E q δ (Q j) u d nextTime hEnc hu hAbsent hURem hUMask hUNext hSafe.1
        have hv := eFind.safe_end
        cases hChoice : movingGridChoice E q (Q j) d nextTime with
        | none =>
          have hNo : v.data Scalar.found = 0 := by simpa [hChoice] using hFound
          have hFalse : found.test v = false := by simp [found,RAM.Cond.test,hEncV.zero,hNo]
          let z := v.putData Scalar.inserting 0
          have hz : z.AllData P := hv.putData _ (hEncV.zero ▸ hv Scalar.zero)
          have eStop := RAM.Block.Eval.op_const v Scalar.inserting 0 hv hz
          have hEq : Q (j+1) = Q j := by rw [hNext,hChoice]
          have hEncZ : EncodedSearchState E q δ (Q (j+1)) z := by
            rw [hEq]
            exact hEncV.frame (hData v 0) (fun _ _ => rfl)
          have hZFlag : z.data Scalar.inserting=0 ∧ movingGridChoice E q (Q (j+1)) d nextTime = none :=
            ⟨RAM.Memory.putData_same .., hEq.symm ▸ hChoice⟩
          refine ⟨z,1+(l+(1+1))+1,by dsimp [B,value]; omega,
            .branchTrue hTrue (eFind.seq (.branchFalse hFalse eStop)), ?_⟩
          exact hAdvance j z hz hEncZ (hVCursor.trans hCursor) hVRem hVMask
            (by simpa [z] using hVTime.trans hUTime) (by simpa [z] using hVNext)
            (by simpa [z] using hVGrid.trans hUGrid) (by simpa [z] using hVGridIndex.trans hUGridIndex)
            (by simpa [z] using hVPass.trans hUPass) (by simpa [z] using hVOuter.trans hUOuter) (Or.inr hZFlag)
        | some c =>
          have hFoundC : v.data Scalar.found=1 ∧ v.index Address.targetOffset=c.val ∧
              v.index Address.targetSelected = v.index Address.selectedBase+c.val := by
            simpa [hChoice] using hFound
          obtain ⟨hc,hCOffset,hCMask⟩ := hFoundC
          have hFoundTrue : found.test v = true := by simp [found,RAM.Cond.test,hEncV.zero,hc]
          have hCSpec := movingGridChoice_spec E q (Q j) d c nextTime hChoice
          have hISafe : MovingInsertSafe P E (Q j) d c time := by simpa [hChoice] using hSafe.2
          obtain ⟨w,r,hr,eInsert,hEncW,hWRem,hWMask,hWTime,hWNext,hWGrid,hWGridIndex,hWPass,hWOuter,
              hWFlag,hWCursor⟩ :=
            insertOnGrid_correct P E q δ (Q j) v d c time hEncV hv hAbsent hCSpec.2.1 hCSpec.1
              hVRem hVMask hCOffset hCMask (hVTime.trans hUTime) hISafe
          have hEq : Q (j+1) = movingGridInsert E (Q j) d c time := by rw [hNext,hChoice]
          refine ⟨w,1+(l+(1+r+1))+1,by dsimp [B,value]; omega,
            .branchTrue hTrue (eFind.seq (.branchTrue hFoundTrue eInsert)), ?_⟩
          exact hAdvance j w eInsert.safe_end (hEq.symm ▸ hEncW) (hWCursor.trans (hVCursor.trans hCursor))
            hWRem hWMask hWTime (hWNext.trans hVNext) (hWGrid.trans (hVGrid.trans hUGrid))
            (hWGridIndex.trans (hVGridIndex.trans hUGridIndex)) (hWPass.trans (hVPass.trans hUPass))
            (hWOuter.trans (hVOuter.trans hUOuter)) (Or.inl (hWFlag.trans (hVFlag.trans hGo)))
      · have hFalse : test.test u = false := by simp [test,RAM.Cond.test,hEnc.zero,hStop]
        have hEq : Q (j+1) = Q j := by rw [hNext,hNone]
        refine ⟨u,1,by dsimp [B]; omega,.branchFalse hFalse (.skip hu),?_⟩
        exact hAdvance j u hu (hEq.symm ▸ hEnc) hCursor hURem hUMask hUTime hUNext hUGrid hUGridIndex
          hUPass hUOuter (Or.inr ⟨hStop,hEq.symm ▸ hNone⟩))
  obtain ⟨_,hEnc,_,hRemT,hMaskT,hTimeT,hNextT,hGridT,hGridIndexT,hPassT,hOuterT,_⟩ := hEnd
  have hB : m*(B+3) ≤ m*(m*(n*(m*(16*m+120)+140)+50)+n*(m*(16*m+120)+140)+100) :=
    Nat.mul_le_mul_left _ (by dsimp [B,value]; omega)
  exact ⟨t,1+k,by omega,eStart.seq eRange,hEnc,hRemT,hMaskT,hTimeT,hNextT,
    hGridT,hGridIndexT,hPassT,hOuterT⟩

/-- Amounts immediately after the removed candidate's column has been cleared. -/
def erasedGridState (S : RationalSearchState n m) (d : Fin m) : RationalSearchState n m :=
  ⟨S.selected.erase d, fun i c => if c = d then 0 else S.amount i c⟩

def gridPrefix (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (J steps : ℕ) : RationalSearchState n m :=
  (List.range steps).foldl (fun current (j : ℕ) =>
    rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m current)
    (erasedGridState S d)

theorem gridPrefix_succ (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (J j : ℕ) :
    gridPrefix E q S d J (j + 1) =
      rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m
        (gridPrefix E q S d J j) := by
  simp only [gridPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

structure RemoveGridSafe (P : ℚ → Prop) (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (J : ℕ) : Prop where
  clock : ∀ j < J, P ((j : ℚ) / J) ∧ P (Nat.succ j : ℚ) ∧ P ((Nat.succ j : ℚ) / J)
  moves : ∀ j < J, ∀ r < m, MovingStepSafe P E q
    (rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) r (gridPrefix E q S d J j))
    d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J)
  finalClip : ∀ i, ClippingRowSafe P (gridPrefix E q S d J J).selected
    (E.utility i) ((gridPrefix E q S d J J).amount i)
    (E.reserveSize (gridPrefix E q S d J J).selected i)

private def gridClockAdvance : RAM.Block :=
  .straight [.div Scalar.time Scalar.gridIndex Scalar.grid,
    .add Scalar.gridIndex Scalar.gridIndex Scalar.one,
    .div Scalar.nextTime Scalar.gridIndex Scalar.grid]

private theorem gridClockAdvance_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (j J : ℕ)
    (hs : s.AllData P) (hj : j < J)
    (hI : s.data Scalar.gridIndex = j) (hJ : s.data Scalar.grid = J)
    (h1 : s.data Scalar.one = 1)
    (hT : P ((j : ℚ) / J)) (hN : P (Nat.succ j : ℚ)) (hNext : P ((Nat.succ j : ℚ) / J)) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) gridClockAdvance s 3 t ∧
      t.data Scalar.time = (j : ℚ) / J ∧ t.data Scalar.gridIndex = Nat.succ j ∧
      t.data Scalar.nextTime = (Nat.succ j : ℚ) / J ∧ t.index = s.index ∧
      (∀ a, a ≠ Scalar.time → a ≠ Scalar.gridIndex → a ≠ Scalar.nextTime → t.data a = s.data a) := by
  have hPosJ : (0 : ℚ) < J := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  let s1 := s.putData Scalar.time (s.data Scalar.gridIndex / s.data Scalar.grid)
  have hs1 : s1.AllData P := hs.putData _ (by rw [hI,hJ]; exact hT)
  have e1 := RAM.Block.Eval.op_div s Scalar.time Scalar.gridIndex Scalar.grid
    (hJ.symm ▸ hPosJ.ne') hs hs1
  have hJ1 : s1.data Scalar.grid = J := by simpa [s1] using hJ
  have hVal : s1.data Scalar.gridIndex + s1.data Scalar.one = (Nat.succ j : ℚ) := by
    simpa [s1,hI,h1]
  let s2 := s1.putData Scalar.gridIndex (s1.data Scalar.gridIndex + s1.data Scalar.one)
  have hs2 : s2.AllData P := hs1.putData _ (hVal.symm ▸ hN)
  have e2 := RAM.Block.Eval.op_add s1 Scalar.gridIndex Scalar.gridIndex Scalar.one hs1 hs2
  have hJ2 : s2.data Scalar.grid = J := by simpa [s2] using hJ1
  have hI2 : s2.data Scalar.gridIndex = Nat.succ j := (RAM.Memory.putData_same ..).trans hVal
  let t := s2.putData Scalar.nextTime (s2.data Scalar.gridIndex / s2.data Scalar.grid)
  have ht : t.AllData P := hs2.putData _ (by rw [hI2,hJ2]; exact hNext)
  have e3 := RAM.Block.Eval.op_div s2 Scalar.nextTime Scalar.gridIndex Scalar.grid
    (hJ2.symm ▸ hPosJ.ne') hs2 ht
  refine ⟨t,e1.seq (e2.seq (e3.seq (.skip ht))),?_,?_,?_,rfl,?_⟩
  · simp [t,s2,s1,hI,hJ]
  · simpa [t] using hI2
  · simp [t,hI2,hJ2]
  · intro a hX hY hZ
    simp [t,s2,s1,hX,hY,hZ]

private def clearedGridPrefix (S : RationalSearchState n m) (d : Fin m) (j : ℕ) :
    RationalSearchState n m :=
  ⟨S.selected.erase d, fun i c => if i.val < j ∧ c = d then 0 else S.amount i c⟩

private theorem clearedGridPrefix_write (S : RationalSearchState n m) (d : Fin m) (i : Fin n) :
    let U := clearedGridPrefix S d i.val
    { U with amount := (Function.update U.amount i (Function.update (U.amount i) d 0)) } =
      clearedGridPrefix S d (i.val+1) := by
  classical
  intro U
  apply congrArg (RationalSearchState.mk (S.selected.erase d))
  funext j x
  by_cases hji : j = i
  · subst j
    rw [Function.update_self]
    by_cases hx : x = d
    · subst x
      simp
    · simp [U,clearedGridPrefix,hx]
  · rw [Function.update_of_ne hji]
    have hle : j < i ↔ j ≤ i := ⟨le_of_lt, fun h => lt_of_le_of_ne h hji⟩
    simp [U,clearedGridPrefix,hle]

private def clearGridColumn : RAM.Block :=
  forVoters (.seq rowTargetPointers (.op (.store Address.amountTarget Scalar.zero)))

private theorem clearGridColumn_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d : Fin m)
    (hS : EncodedSearchState E q δ { S with selected := S.selected.erase d } s) (hs : s.AllData P)
    (hd : s.index Address.targetOffset = d.val) :
    ∃ t k, k ≤ n*(16*m+16)+4 ∧ RAM.Block.Eval (RAM.Memory.AllData P) clearGridColumn s k t ∧
      EncodedSearchState E q δ (erasedGridState S d) t ∧
      (∀ a, SearchControl a ∨ a = Scalar.gridIndex → t.data a = s.data a) ∧
      (∀ a, a = Address.removalOffset ∨ a = Address.removalSelected ∨ a = Address.targetOffset →
        t.index a = s.index a) := by
  let B := 8*d.val+7
  let keepData (a : ℕ) : Prop := SearchControl a ∨ a = Scalar.gridIndex
  let keepIndex (a : ℕ) : Prop :=
    a = Address.removalOffset ∨ a = Address.removalSelected ∨ a = Address.targetOffset
  let I (j : ℕ) (u : RAM.Memory ℚ) : Prop :=
    EncodedSearchState E q δ (clearedGridPrefix S d j) u ∧
      (∀ a, keepData a → u.data a = s.data a) ∧ (∀ a, keepIndex a → u.index a = s.index a)
  have hInit : I 0 (voterScanStart s) := by
    refine ⟨?_,fun _ _ => rfl,?_⟩
    · have hEq : clearedGridPrefix S d 0 = { S with selected := S.selected.erase d } := by
        cases S
        simp [clearedGridPrefix]
      rw [hEq]
      apply hS.frame
      · exact fun _ _ => rfl
      · intro a ha
        simp [encodedPointers] at ha
        rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
    · intro a ha
      rcases ha with h | h | h <;> subst a <;> rfl
  obtain ⟨t,k,hk,eVoters,_,hI⟩ := forVoters_correct P s n m B
    (.seq rowTargetPointers (.op (.store Address.amountTarget Scalar.zero))) I
    hs hS.voters hS.candidates hInit (by
      intro j hj u hu hCursor H
      let i : Fin n := ⟨j,hj⟩
      obtain ⟨hEnc,hData,hIndex⟩ := H
      have hTarget := (hIndex Address.targetOffset (Or.inr (Or.inr rfl))).trans hd
      obtain ⟨v,eSeek,_,hAt,hFrameData,hFrameIndex⟩ :=
        rowTargetPointers_correct P u d.val hu hTarget
      have hv := eSeek.safe_end
      have hEncV : EncodedSearchState E q δ (clearedGridPrefix S d j) v := by
        apply hEnc.frame
        · exact fun a _ => congrFun hFrameData a
        · intro a ha
          simp [encodedPointers] at ha
          rcases ha with h | h | h | h | h | h <;> subst a <;>
            exact hFrameIndex _ (by decide) (by decide) (by decide)
      have hAddr : v.index Address.amountTarget = v.index Address.amountBase+i.val*m+d.val := by
        rw [hAt,hCursor.amount,hS.amountBase,hEncV.amountBase]
      have hHigh : 106 < v.index Address.amountTarget := by
        rw [hAddr,hEncV.amountBase]
        unfold stagedInputBase
        omega
      let w := v.putData (v.index Address.amountTarget) (v.data Scalar.zero)
      have hw : w.AllData P := hv.putData _ (hv _)
      have eStore := RAM.Block.Eval.op_store v Address.amountTarget Scalar.zero hv hw
      have hEncW : EncodedSearchState E q δ (clearedGridPrefix S d (j+1)) w := by
        have h := hEncV.writeAmount i d 0
        rw [clearedGridPrefix_write S d i] at h
        simpa only [w,hAddr,hEncV.zero] using h
      have hCurW : VoterCursor s n m j w := by
        exact ⟨hEncV.voters,hEncV.candidates,
          (hFrameIndex _ (by decide) (by decide) (by decide)).trans hCursor.row,
          (hFrameIndex _ (by decide) (by decide) (by decide)).trans hCursor.utility,
          (hFrameIndex _ (by decide) (by decide) (by decide)).trans hCursor.amount⟩
      refine ⟨w,8*d.val+6+1,by dsimp [B]; omega,eSeek.seq eStore,hCurW,?_,?_,?_⟩
      · apply hEncW.frame
        · exact fun _ _ => rfl
        · intro a ha
          simp [encodedPointers] at ha
          rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
      · intro a ha
        have hle : a ≤ 106 := by
          rcases ha with h | rfl
          · exact searchControl_le h
          · decide
        change w.data a = s.data a
        exact (RAM.Memory.putData_ne _ (Nat.ne_of_lt (hle.trans_lt hHigh)) _).trans
          ((congrFun hFrameData a).trans (hData a ha))
      · intro a ha
        rcases ha with h | h | h <;> subst a <;>
          exact (hFrameIndex _ (by decide) (by decide) (by decide)).trans
            (hIndex _ (by simp [keepIndex])))
  have hdSize := d.isLt.le
  have hB : n*(B+8*m+9) ≤ n*(16*m+16) :=
    Nat.mul_le_mul_left _ (by dsimp [B]; omega)
  have hEq : clearedGridPrefix S d n = erasedGridState S d := by
    apply congrArg (RationalSearchState.mk (S.selected.erase d))
    funext i c
    simp [clearedGridPrefix,erasedGridState]
  exact ⟨t,k,by omega,eVoters,hEq ▸ hI.1,hI.2.1,hI.2.2⟩

theorem removeGridBlock_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (d : Fin m) (J : ℕ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hD : s.index Address.targetCandidate = d.val)
    (hMask : s.index Address.targetSelected = s.index Address.selectedBase + d.val)
    (hJ : s.data Scalar.grid = J)
    (safe : RemoveGridSafe P E q S d J) :
    ∃ t k, k ≤ J * (m * (m*(n*(m*(16*m+120)+140)+50) +
        n*(m*(16*m+120)+140) + 100) + 30) +
      n*(m*(16*m+80)+80)+40 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) removeGridBlock s k t ∧
      EncodedSearchState E q δ (rationalRemoveOnGrid E q d J S) t ∧
      t.data Scalar.grid = s.data Scalar.grid ∧ t.data Scalar.passFuel = s.data Scalar.passFuel ∧
      t.data Scalar.outerRemaining = s.data Scalar.outerRemaining := by
  classical
  let s1 := s.putIndex Address.removalOffset (s.index Address.targetCandidate)
  have hs1 : s1.AllData P := hs
  have e1 := RAM.Block.Eval.op_addrCopy s Address.removalOffset Address.targetCandidate hs hs1
  let s2 := s1.putIndex Address.removalSelected (s1.index Address.targetSelected)
  have hs2 : s2.AllData P := hs1
  have e2 := RAM.Block.Eval.op_addrCopy s1 Address.removalSelected Address.targetSelected hs1 hs2
  let s3 := s2.putIndex Address.targetOffset (s2.index Address.targetCandidate)
  have hs3 : s3.AllData P := hs2
  have e3 := RAM.Block.Eval.op_addrCopy s2 Address.targetOffset Address.targetCandidate hs2 hs3
  let s4 := s3.putData (s3.index Address.removalSelected) (s3.data Scalar.zero)
  have hs4 : s4.AllData P := hs3.putData _ (hs3 _)
  have e4 := RAM.Block.Eval.op_store s3 Address.removalSelected Scalar.zero hs3 hs4
  let s5 := s4.putData Scalar.gridIndex 0
  have hs5 : s5.AllData P := hs4.putData _ (hS.zero ▸ hs Scalar.zero)
  have e5 := RAM.Block.Eval.op_const s4 Scalar.gridIndex 0 hs4 hs5
  have hS3 : EncodedSearchState E q δ S s3 := by
    apply hS.frame
    · exact fun _ _ => rfl
    · intro a ha
      simp [encodedPointers] at ha
      rcases ha with h | h | h | h | h | h <;> subst a <;> rfl
  have hRem3 : s3.index Address.removalOffset = d.val := by simp [s3,s2,s1,hD]
  have hTarget3 : s3.index Address.targetOffset = d.val := by simp [s3,s2,s1,hD]
  have hMask3 : s3.index Address.removalSelected = s3.index Address.selectedBase+d.val := by
    simpa [s3,s2,s1] using hMask
  have hHigh : 106 < s3.index Address.removalSelected := by
    rw [hMask3,hS3.selectedBase]
    unfold stagedInputBase
    omega
  have hS4 : EncodedSearchState E q δ { S with selected := S.selected.erase d } s4 := by
    simpa [s4,hMask3,hS3.zero] using hS3.writeSelection d false
  have hS5 : EncodedSearchState E q δ { S with selected := S.selected.erase d } s5 := by
    apply hS4.frame
    · intro a ha
      have hn : a ≠ Scalar.gridIndex := by
        rcases ha with h | h
        · simp at h
          rcases h with h | h | h | h | h | h | h | h | h <;> subst a <;> decide
        · change a ≠ 92
          omega
      exact RAM.Memory.putData_ne _ hn _
    · exact fun _ _ => rfl
  have hS5Control (a) (ha : SearchControl a) : s5.data a = s.data a := by
    have hn : a ≠ Scalar.gridIndex := by
      rcases ha with h | h | h <;> subst a <;> decide
    simp only [s5,s4,RAM.Memory.putData_ne _ hn,
      RAM.Memory.putData_ne _ (Nat.ne_of_lt ((searchControl_le ha).trans_lt hHigh))]
    rfl
  have hS5Index : s5.data Scalar.gridIndex = 0 := RAM.Memory.putData_same ..
  have eFront : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.addrCopy Address.removalOffset Address.targetCandidate,
        .addrCopy Address.removalSelected Address.targetSelected, .addrCopy Address.targetOffset Address.targetCandidate,
        .store Address.removalSelected Scalar.zero, .const Scalar.gridIndex 0]) s 5 s5 :=
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (.skip hs5)))))
  obtain ⟨u,r,hr,eClear,hEncU,hUData,hUIndex⟩ :=
    clearGridColumn_correct P E q δ S s5 d hS5 hs5 hTarget3
  have hu := eClear.safe_end
  let Q (j : ℕ) := gridPrefix E q S d J j
  let body := RAM.Block.seq gridClockAdvance gridMoves
  let test := RAM.Cond.scalarLT Scalar.gridIndex Scalar.grid
  let value := n*(m*(16*m+120)+140)
  let B := m*(m*(value+50)+value+100)+13
  let I (j : ℕ) (v : RAM.Memory ℚ) : Prop :=
    v.AllData P ∧ EncodedSearchState E q δ (Q j) v ∧
    v.index Address.removalOffset=d.val ∧ v.index Address.removalSelected=v.index Address.selectedBase+d.val ∧
    v.data Scalar.grid=J ∧ v.data Scalar.gridIndex=j ∧
    v.data Scalar.passFuel=s.data Scalar.passFuel ∧ v.data Scalar.outerRemaining=s.data Scalar.outerRemaining
  have hNot (j : ℕ) : d ∉ (Q j).selected := by
    induction j with
    | zero =>
      change d ∉ S.selected.erase d
      simp
    | succ j ih =>
      change d ∉ (gridPrefix E q S d J (j+1)).selected
      rw [gridPrefix_succ]
      exact rationalMovingAdds_removed E q (Q j) d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) m ih
  have hInit : I 0 u := by
    refine ⟨hu,hEncU,?_,?_,?_,?_,?_,?_⟩
    · exact (hUIndex _ (Or.inl rfl)).trans hRem3
    · have hb : s5.index Address.selectedBase = u.index Address.selectedBase :=
        hS5.selectedBase.trans hEncU.selectedBase.symm
      exact (hUIndex _ (Or.inr (Or.inl rfl))).trans (hMask3.trans (congrArg (·+d.val) hb))
    · exact (hUData _ (Or.inl (Or.inl rfl))).trans ((hS5Control _ (Or.inl rfl)).trans hJ)
    · exact (hUData _ (Or.inr rfl)).trans hS5Index
    · exact (hUData _ (Or.inl (Or.inr (Or.inl rfl)))).trans (hS5Control _ (Or.inr (Or.inl rfl)))
    · exact (hUData _ (Or.inl (Or.inr (Or.inr rfl)))).trans (hS5Control _ (Or.inr (Or.inr rfl)))
  obtain ⟨v,k,hk,eLoop,hLast⟩ := RAM.Block.Eval.loop_invariant (safe:=RAM.Memory.AllData P)
    (c:=test) (body:=body) I u J B hInit (by
      intro j hj w H
      obtain ⟨hw,hEncW,hWRem,hWMask,hWGrid,hWIdx,hWPass,hWOuter⟩ := H
      have hJLT : (j : ℚ) < J := by exact_mod_cast hj
      have hTest : test.test w = true := by simp [test,RAM.Cond.test,hWIdx,hWGrid,hJLT]
      obtain ⟨hTime,hNextIndex,hNextTime⟩ := safe.clock j hj
      obtain ⟨x,eTime,hXTime,hXIdx,hXNext,hXIndex,hXData⟩ :=
        gridClockAdvance_correct P w j J hw hj hWIdx hWGrid hEncW.one hTime hNextIndex hNextTime
      have hEncX : EncodedSearchState E q δ (Q j) x := by
        apply hEncW.frame
        · intro a ha
          rcases ha with h | h
          · simp at h
            rcases h with h | h | h | h | h | h | h | h | h <;> subst a <;>
              exact hXData _ (by decide) (by decide) (by decide)
          · exact hXData _ (by change a ≠ 93; omega) (by change a ≠ 92; omega)
              (by change a ≠ 94; omega)
        · exact fun a _ => congrFun hXIndex a
      have hXRem := (congrFun hXIndex Address.removalOffset).trans hWRem
      have hXMask : x.index Address.removalSelected = x.index Address.selectedBase+d.val := by
        rw [hXIndex]
        exact hWMask
      obtain ⟨y,l,hl,eMoves,hEncY,hYRem,hYMask,_,_,hYGrid,hYIndex,hYPass,hYOuter⟩ :=
        gridMoves_correct P E q δ (Q j) x d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) hEncX eTime.safe_end
          (hNot j) hXRem hXMask hXTime hXNext (safe.moves j hj)
      have hQ : Q (j+1) =
          rationalMovingAdds E q d ((j : ℚ)/J) ((Nat.succ j : ℚ)/J) m (Q j) :=
        gridPrefix_succ E q S d J j
      refine ⟨hTest,y,3+l,by dsimp [B,value]; omega,eTime.seq eMoves,
        eMoves.safe_end,hQ.symm ▸ hEncY,hYRem,hYMask,?_,?_,?_,?_⟩
      · exact hYGrid.trans ((hXData _ (by decide) (by decide) (by decide)).trans hWGrid)
      · exact hYIndex.trans hXIdx
      · exact hYPass.trans ((hXData _ (by decide) (by decide) (by decide)).trans hWPass)
      · exact hYOuter.trans ((hXData _ (by decide) (by decide) (by decide)).trans hWOuter))
    (by
      intro w H
      obtain ⟨hw,_,_,_,hg,hi,_,_⟩ := H
      exact ⟨by simp [test,RAM.Cond.test,hg,hi],hw⟩)
  obtain ⟨hv,hEncV,_,_,hVGrid,_,hVPass,hVOuter⟩ := hLast
  obtain ⟨t,l,hl,eClip,hEncT,hFrame⟩ :=
    clipAllRows_with_control P v hEncV hv safe.finalClip
  have hLoopBound : J*(B+2) ≤ J*(m*(m*(value+50)+value+100)+30) :=
    Nat.mul_le_mul_left _ (by dsimp [B]; omega)
  have hInitialBound : n*(16*m+16) + n*(m*(16*m+58)+36) ≤ n*(m*(16*m+80)+80) := by
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have hh : m*(16*m+58) + 16*m = m*(16*m+74) := by ring
    have hb : m*(16*m+74) ≤ m*(16*m+80) := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨t,5+(r+(k+l)),by dsimp [value] at hLoopBound; omega,
    eFront.seq (eClear.seq (eLoop.seq eClip)),hEncT,?_,?_,?_⟩
  · exact (hFrame _ (Or.inl rfl)).trans (hVGrid.trans hJ.symm)
  · exact (hFrame _ (Or.inr (Or.inl rfl))).trans hVPass
  · exact (hFrame _ (Or.inr (Or.inr rfl))).trans hVOuter

end AdditamentPB.SearchRAM
