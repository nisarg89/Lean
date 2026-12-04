import AdditamentCore.Proofs.Computation.ArithmeticRAM
import AdditamentCore.Proofs.Computation.OrdinaryRAM
import AdditamentCore.Proofs.Computation.SelectionRAM

/-! Common-denominator and scalar-width bounds for the exact-equality search. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming EF1FPO.V5RamSize
open scoped BigOperators

def ordinaryScanBits (n m L G A H : ℕ) : ℕ :=
  3 + 2*(G+A+(n+1)*(2*L+1)+m+n+H+5)

private theorem ordinaryPaidPrefixOf_eq_sum {n m : ℕ} (S : RationalSearchState n m)
    (i : Fin n) (j : ℕ) (hj : j ≤ m) :
    ordinaryPaidPrefixOf S i j = ∑ c ∈ S.selected.filter (fun c => c.val < j), S.amount i c := by
  let f (d : ℕ) : ℚ := if h : d < m then
    (if ⟨d,h⟩ ∈ S.selected then S.amount i ⟨d,h⟩ else 0) else 0
  have hr : Finset.range j = (Finset.range m).filter (fun k => k < j) := by
    ext k
    simp only [Finset.mem_range,Finset.mem_filter]
    omega
  unfold ordinaryPaidPrefixOf
  change (∑ d ∈ Finset.range j, f d) = _
  rw [hr,Finset.sum_filter,← Fin.sum_univ_eq_sum_range]
  simp only [f, dif_pos (Fin.isLt _)]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext c
  simp [and_comm]

theorem OrdinaryScanSafe.of_envelope {n m D G A H : ℕ} (E : RationalElection n m)
    (q : ℚ) (S : RationalSearchState n m) (hD : 0 < D) (hG : D ≤ 2^G)
    (hS : S.amountEnvelope D A) (hPrice : ∀ c, Height H (q * E.cost c)) :
    OrdinaryScanSafe
      (fun x => RAM.ratBits x ≤ ordinaryScanBits n m E.inputBits G A H) E q S := by
  let L := E.inputBits
  have small {x : ℚ} {F B g : ℕ}
      (hf : 0 < F) (hg : F ≤ 2^g) (he : RationalEnvelope F B x)
      (hc : B+g ≤ G+A+(n+1)*(2*L+1)+m+n+H+5) :
      RAM.ratBits x ≤ ordinaryScanBits n m L G A H := by
    apply (ratBits_of_dvd_and_abs hf he.1 hg he.2).trans
    unfold ordinaryScanBits
    omega
  have hPaid (i : Fin n) (T : Finset (Fin m)) :
      RationalEnvelope D (A+m) (∑ c ∈ T, S.amount i c) := by
    have hcard : T.card ≤ m := by simpa using Finset.card_le_univ T
    exact (RationalEnvelope.sum T (S.amount i) (fun c _ => hS i c)).mono (dvd_refl D) (by omega)
  have hUnspent (i : Fin n) : RationalEnvelope D (A+m+1) (rationalUnspent S i) := by
    have hOne : RationalEnvelope D (A+m) 1 := by
      exact ⟨by simp,by simpa only [abs_one] using
        (one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n := A+m))⟩
    exact hOne.sub (hPaid i S.selected)
  have hCoeff (i : Fin n) (c : Fin m) :
      Height (2*L+1) (E.utility i c / E.reserveSize S.selected i) := by
    simpa only [L,two_mul,Nat.add_assoc] using
      (E.utility_height i c).div (E.reserveSize_height S.selected i)
  have hCMul (c : Fin m) : ∃ K, 0 < K ∧ K ≤ 2^(n*(2*L+1)) ∧
      ∀ i : Fin n, RationalEnvelope (K*D) (A+m+1+(2*L+1)) (rationalOffer E S i c) := by
    obtain ⟨K,hK,hKB,hKd⟩ := common_factor_of_finite
      (fun i : Fin n => (E.utility i c / E.reserveSize S.selected i).den)
      (fun i => ⟨(E.utility i c / E.reserveSize S.selected i).den_pos,(hCoeff i c).2⟩)
    rw [Fintype.card_fin] at hKB
    refine ⟨K,hK,hKB,?_⟩
    intro i
    have he : rationalOffer E S i c =
        (E.utility i c / E.reserveSize S.selected i) * rationalUnspent S i := by
      unfold rationalOffer
      rw [div_mul_eq_mul_div]
    rw [he]
    refine ((hUnspent i).mul_fixed (hCoeff i c)).mono ?_ le_rfl
    exact Nat.mul_dvd_mul (hKd i) (dvd_refl D)
  have hMul : n*(2*L+1)+(2*L+1) = (n+1)*(2*L+1) := by ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change RAM.ratBits (0:ℚ) ≤ _
    rw [show RAM.ratBits (0:ℚ)=3 by decide]
    unfold ordinaryScanBits
    omega
  · change RAM.ratBits (1:ℚ) ≤ _
    rw [show RAM.ratBits (1:ℚ)=3 by decide]
    unfold ordinaryScanBits
    omega
  · intro c
    have := (hPrice c).ratBits
    unfold ordinaryScanBits
    omega
  · intro i j hj
    rw [ordinaryPaidPrefixOf_eq_sum S i j hj]
    exact small hD hG (hPaid _ _) (by omega)
  · intro i
    exact small hD hG (hUnspent i) (by omega)
  · intro i
    let inv := (E.reserveSize S.selected i)⁻¹
    have hInv : Height (L+1) inv := (E.reserveSize_height S.selected i).inv
    have hB : inv.den*D ≤ 2^(L+1+G) := by
      rw [pow_add]
      exact Nat.mul_le_mul hInv.2 hG
    rw [div_eq_mul_inv, mul_comm]
    exact small (Nat.mul_pos inv.den_pos hD) hB ((hUnspent i).mul_fixed hInv)
      (by omega)
  · intro i c
    obtain ⟨K,hK,hKB,hE⟩ := hCMul c
    have h' : K*D ≤ 2^(n*(2*L+1)+G) := by
      rw [pow_add]
      exact Nat.mul_le_mul hKB hG
    exact small (Nat.mul_pos hK hD) h' (hE i) (by rw [← hMul]; omega)
  · intro c j hj
    obtain ⟨K,hK,hKB,hE⟩ := hCMul c
    have h' : K*D ≤ 2^(n*(2*L+1)+G) := by
      rw [pow_add]
      exact Nat.mul_le_mul hKB hG
    let T := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j)
    have hcard : T.card ≤ n := by simpa using Finset.card_le_univ T
    have hsum : RationalEnvelope (K*D) (A+m+1+(2*L+1)+n)
        (ordinaryOfferPrefix E S c j) :=
      (RationalEnvelope.sum T (fun i => rationalOffer E S i c) (fun i _ => hE i)).mono
        (dvd_refl _) (by omega)
    exact small (Nat.mul_pos hK hD) h' hsum (by rw [← hMul]; omega)

theorem OrdinaryScanSafe.weaken {n m : ℕ} {E : RationalElection n m} {q : ℚ}
    {S : RationalSearchState n m} {P Q : ℚ → Prop} (h : OrdinaryScanSafe P E q S)
    (imp : ∀ x, P x → Q x) : OrdinaryScanSafe Q E q S :=
  ⟨imp _ h.zero,imp _ h.one,fun c => imp _ (h.caps c),
    fun i j hj => imp _ (h.paid i j hj),fun i => imp _ (h.unspent i),
    fun i => imp _ (h.rates i),fun i c => imp _ (h.offers i c),fun c j hj => imp _ (h.totals c j hj)⟩

theorem ClippingRowSafe.weaken {m : ℕ} {W : Finset (Fin m)} {u p : Fin m → ℚ} {t : ℚ}
    {P Q : ℚ → Prop} (h : ClippingRowSafe P W u p t) (imp : ∀ x, P x → Q x) :
    ClippingRowSafe Q W u p t :=
  ⟨imp _ h.zero,imp _ h.one,fun c hc hp => imp _ (h.ratio c hc hp),
    fun c e hc hp => imp _ (h.products c e hc hp),
    fun c hc hp T => imp _ (h.masses c hc hp T),
    fun T => ⟨imp _ (h.paid T).1,imp _ (h.paid T).2⟩,
    fun T => ⟨imp _ (h.free T).1,imp _ (h.free T).2⟩,
    imp _ h.rate,fun c hc => imp _ (h.resultProducts c hc)⟩

def insertionClipBits (n m L G A : ℕ) : ℕ :=
  clipRowBits m (L+1) (G+n*(2*L+1)) (A+2*L+m+2)

/-- Bounds the actual clipping writes immediately following an equality insertion. -/
theorem ordinaryInsertion_clip_safe {n m D G A : ℕ} (E : RationalElection n m)
    (S : RationalSearchState n m) (c : Fin m) (hD : 0 < D) (hG : D ≤ 2^G)
    (hS : S.amountEnvelope D A) :
    let A' : RationalSearchState n m :=
      ⟨insert c S.selected, fun i d => if d = c then rationalOffer E S i c else S.amount i d⟩
    ∀ i, ClippingRowSafe (fun x => RAM.ratBits x ≤ insertionClipBits n m E.inputBits G A)
      A'.selected (E.utility i) (A'.amount i) (E.reserveSize A'.selected i) := by
  intro A' i
  let L := E.inputBits
  have hOffers (i : Fin n) : ∃ K : ℕ, 0 < K ∧ K ≤ 2^(2*L+1) ∧
      RationalEnvelope (K*D) (A+(2*L+m+2)) (rationalOffer E S i c) := by
    obtain ⟨K,hK,hKB,hOffer⟩ := rationalOrdinaryOffer_envelope E S i c hS
    exact ⟨K,hK,hKB,by simpa only [L,Nat.add_assoc] using hOffer⟩
  obtain ⟨K,hK,hKB,hKE⟩ := RationalSearchState.replaceColumn_growth S c
    (fun i => rationalOffer E S i c) hS hOffers
  have hA : A'.amountEnvelope (K*D) (A+2*L+m+2) := by simpa only [Nat.add_assoc] using hKE
  have hKD : K*D ≤ 2^(G+n*(2*L+1)) := by
    rw [pow_add,Nat.mul_comm K D]
    exact Nat.mul_le_mul hG hKB
  exact ClippingRowSafe.of_envelope A'.selected (E.utility i) (A'.amount i)
    (E.reserveSize A'.selected i) (Nat.mul_pos hK hD) hKD (E.reserveSize_height A'.selected i)
    (fun d => ⟨E.utility_nonneg i d,E.utility_le_one i d,(E.utility_height i d).mono (by omega)⟩)
    (hA i)

def selectionBits (n m H G A : ℕ) : ℕ :=
  3+2*(A+H+n+m+1+(m*H+G))

/-- Scalar values of the cost, target-payment, and maximum-deficit sweeps. -/
theorem selectionScalars_ratBits {n m D G A H : ℕ} (E : RationalElection n m)
    (q : ℚ) (S : RationalSearchState n m) (hD : 0 < D) (hG : D ≤ 2^G)
    (hS : S.amountEnvelope D A) (hPrice : ∀ c, Height H (q * E.cost c)) :
    (∀ c, RAM.ratBits (q*E.cost c) ≤ selectionBits n m H G A) ∧
    (∀ j, RAM.ratBits (selectedCostPrefix E q S j) ≤ selectionBits n m H G A) ∧
    (∀ c j, RAM.ratBits (targetPaidPrefix S c j) ≤ selectionBits n m H G A) ∧
    (∀ c, RAM.ratBits (q*E.cost c - ∑ i, S.amount i c) ≤ selectionBits n m H G A) := by
  obtain ⟨K,hK,hKB,hC,hS',hP,hD'⟩ := selectionScalars_envelope E q S hS hPrice
  have hKD : K*D ≤ 2^(m*H+G) := by
    rw [pow_add]
    exact Nat.mul_le_mul hKB hG
  have hBits {x : ℚ} (hx : RationalEnvelope (K*D) (A+H+n+m+1) x) :
      RAM.ratBits x ≤ selectionBits n m H G A :=
    ratBits_of_dvd_and_abs (Nat.mul_pos hK hD) hx.1 hKD hx.2
  exact ⟨fun c => hBits (hC c),fun j => hBits (hS' j),
    fun c j => hBits (hP c j),fun c => hBits (hD' c)⟩

end AdditamentPB.SearchRAM
