import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdWirePaymentIdentity

/-!
# Signed ideal-wire error in the threshold account

The wire identity has a signed error for every incoming and outgoing edge.
This file bounds the signed total without losing the exact self-loop
convention. The price-window and graph-degree premises remain visible.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Two prices in the same enlarged Claim 2 interval differ by at most
its width plus twice the tolerance. -/
theorem commonPriceWindow_abs_diff_le
    (L U η p q : ℝ)
    (hpLo : L - η ≤ p) (hpHi : p ≤ U + η)
    (hqLo : L - η ≤ q) (hqHi : q ≤ U + η) :
    |p - q| ≤ U - L + 2 * η := by
  apply abs_le.mpr
  constructor <;> linarith

/-- The concrete high/low price separation gives the denominator `12/5`.
The numerator requires only an encoded value in `[0,1]` and a bound on
the two high-price difference. -/
theorem idealWireHighError_abs_le_of_price_window
    (ξ pSource pTarget D : ℝ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hP : 7 / 2 ≤ pTarget) (hQ : pSource ≤ 22 / 5)
    (hD : 0 ≤ D) (hdiff : |pSource - pTarget| ≤ D) :
    |idealWireHighError ξ pSource pTarget| ≤ (5 / 16) * D := by
  have hmain : |3 - 2 * ξ| ≤ 3 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hden : (17 / 5 : ℝ) - 1 ≤ pTarget - pSource / 4 := by
    linarith
  have h := idealWireHighError_abs_le ξ pSource pTarget (17 / 5) D
    hD hmain hdiff (by norm_num) hden
  convert h using 1 <;> ring
 
/-- The Claim 2 high-price window alone gives a per-edge ideal-wire
error bound. Its lower and upper numerical cutoffs are exactly those
needed for the wire denominator. -/
theorem idealWireHighError_abs_le_of_common_window
    (ξ pSource pTarget L U η : ℝ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hL : 7 / 2 ≤ L - η) (hU : U + η ≤ 22 / 5)
    (hsLo : L - η ≤ pSource) (hsHi : pSource ≤ U + η)
    (htLo : L - η ≤ pTarget) (htHi : pTarget ≤ U + η) :
    |idealWireHighError ξ pSource pTarget| ≤
      (5 / 16) * (U - L + 2 * η) := by
  have hD : 0 ≤ U - L + 2 * η := by linarith
  exact idealWireHighError_abs_le_of_price_window
    ξ pSource pTarget (U - L + 2 * η) hξ0 hξ1
    (by linarith) (by linarith) hD
    (commonPriceWindow_abs_diff_le L U η pSource pTarget
      hsLo hsHi htLo htHi)

/-- The signed wire numerator remains controlled when the untruncated
encoded price lies slightly outside the unit interval. -/
theorem nearUnit_encodedNumerator_abs_le
    (ξ τ : ℝ) (hτ : 0 ≤ τ)
    (hlo : -τ ≤ ξ) (hhi : ξ ≤ 1 + τ) :
    |3 - 2 * ξ| ≤ 3 + 2 * τ := by
  apply abs_le.mpr
  constructor <;> linarith

/-- A numerator bound that does not assume the encoded value lies exactly
in the unit interval. This is the version applicable at the approximate
Claim 2 endpoints. -/
theorem idealWireHighError_abs_le_with_numerator
    (ξ pSource pTarget M D : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hmain : |3 - 2 * ξ| ≤ M)
    (hdiff : |pSource - pTarget| ≤ D)
    (hP : 7 / 2 ≤ pTarget) (hQ : pSource ≤ 22 / 5) :
    |idealWireHighError ξ pSource pTarget| ≤
      (5 / 48) * M * D := by
  have hden : (12 / 5 : ℝ) ≤ pTarget - pSource / 4 := by
    linarith
  have hdenPos : 0 < pTarget - pSource / 4 := by linarith
  have hden4 : 0 < 4 * (pTarget - pSource / 4) := by positivity
  have hnum : |3 - 2 * ξ| * |pSource - pTarget| ≤ M * D :=
    mul_le_mul hmain hdiff (abs_nonneg _) hM
  calc
    |idealWireHighError ξ pSource pTarget| =
        (|3 - 2 * ξ| * |pSource - pTarget|) /
          (4 * (pTarget - pSource / 4)) := by
            simp [idealWireHighError, abs_div, abs_mul,
              abs_of_pos hdenPos, abs_of_pos hden4]
    _ ≤ (M * D) / (4 * (pTarget - pSource / 4)) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden4)
    _ ≤ (M * D) / (4 * (12 / 5)) := by
      apply div_le_div_of_nonneg_left (mul_nonneg hM hD)
        (by norm_num : (0 : ℝ) < 4 * (12 / 5))
      nlinarith [hden]
    _ = (5 / 48) * M * D := by ring

/-- The actual untruncated encoding is only near the unit interval.
Keeping that tolerance in the numerator is essential for Claim 3. -/
theorem idealWireHighError_abs_le_of_encoded_window
    (pSource pTarget L U η : ℝ)
    (hgap : 0 < U - L) (hη : 0 ≤ η)
    (hL : 7 / 2 ≤ L - η) (hU : U + η ≤ 22 / 5)
    (hsLo : L - η ≤ pSource) (hsHi : pSource ≤ U + η)
    (htLo : L - η ≤ pTarget) (htHi : pTarget ≤ U + η) :
    |idealWireHighError ((pSource - L) / (U - L))
        pSource pTarget| ≤
      (5 / 48) * (3 + 2 * (η / (U - L))) *
        (U - L + 2 * η) := by
  have hτ : 0 ≤ η / (U - L) := div_nonneg hη (le_of_lt hgap)
  have hξlo : -(η / (U - L)) ≤ (pSource - L) / (U - L) := by
    rw [←neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hgap)
  have hξhiRaw : (pSource - L) / (U - L) ≤
      (U + η - L) / (U - L) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hgap)
  have hright : (U + η - L) / (U - L) =
      1 + η / (U - L) := by
    have hne : U - L ≠ 0 := ne_of_gt hgap
    field_simp [hne]
    ring
  have hξhi : (pSource - L) / (U - L) ≤
      1 + η / (U - L) := by rw [← hright]; exact hξhiRaw
  have hM : 0 ≤ 3 + 2 * (η / (U - L)) := by linarith
  have hD : 0 ≤ U - L + 2 * η := by linarith
  exact idealWireHighError_abs_le_with_numerator
    ((pSource - L) / (U - L)) pSource pTarget
    (3 + 2 * (η / (U - L))) (U - L + 2 * η)
    hM hD
    (nearUnit_encodedNumerator_abs_le
      ((pSource - L) / (U - L)) (η / (U - L)) hτ hξlo hξhi)
    (commonPriceWindow_abs_diff_le L U η pSource pTarget
      hsLo hsHi htLo htHi)
    (by linarith) (by linarith)

/-- Sum the incoming and outgoing signed ideal-wire errors at one root.
The two error functions differ because an incoming edge has the root as
target, whereas an outgoing edge has the root as source. A self-loop
contributes to each sum exactly as in the target account. -/
theorem idealIncidentSignedError_abs_le
    {α : Type*} [DecidableEq α]
    (incoming outgoing : Finset α)
    (incomingError outgoingError : α → ℝ) (C : ℝ)
    (hIn : ∀ u ∈ incoming, |incomingError u| ≤ C)
    (hOut : ∀ u ∈ outgoing, |outgoingError u| ≤ C) :
    |(∑ u ∈ incoming, incomingError u) -
      (∑ u ∈ outgoing, outgoingError u)| ≤
      ((incoming.card + outgoing.card : ℕ) : ℝ) * C := by
  classical
  have hIncoming : |∑ u ∈ incoming, incomingError u| ≤
      (incoming.card : ℝ) * C := by
    calc
      |∑ u ∈ incoming, incomingError u| ≤
          ∑ u ∈ incoming, |incomingError u| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ incoming, C := by
        apply Finset.sum_le_sum
        intro u hu
        exact hIn u hu
      _ = (incoming.card : ℝ) * C := by simp
  have hOutgoing : |∑ u ∈ outgoing, outgoingError u| ≤
      (outgoing.card : ℝ) * C := by
    calc
      |∑ u ∈ outgoing, outgoingError u| ≤
          ∑ u ∈ outgoing, |outgoingError u| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ outgoing, C := by
        apply Finset.sum_le_sum
        intro u hu
        exact hOut u hu
      _ = (outgoing.card : ℝ) * C := by simp
  calc
    |(∑ u ∈ incoming, incomingError u) -
      (∑ u ∈ outgoing, outgoingError u)| ≤
        |∑ u ∈ incoming, incomingError u| +
          |∑ u ∈ outgoing, outgoingError u| :=
            by simpa only [sub_zero,zero_sub,abs_neg] using
              abs_sub_le (∑u∈incoming,incomingError u) (0 : ℝ) (∑u∈outgoing,outgoingError u)
    _ ≤ ((incoming.card + outgoing.card : ℕ) : ℝ) * C := by
        push_cast
        nlinarith [hIncoming, hOutgoing]


/-- Apply the encoded-window estimate to the actual incoming and outgoing
price orientations at one vertex. The common price vector covers every
neighbor and the root, so the aggregate error remains uniform. -/
theorem idealIncidentSignedError_abs_le_of_window
    {α : Type*} [DecidableEq α]
    (incoming outgoing : Finset α) (p : α → ℝ) (root : α)
    (L U η : ℝ)
    (hgap : 0 < U - L) (hη : 0 ≤ η)
    (hL : 7 / 2 ≤ L - η) (hU : U + η ≤ 22 / 5)
    (hwindow : ∀ u ∈ insert root (incoming ∪ outgoing),
      L - η ≤ p u ∧ p u ≤ U + η) :
    |(∑ u ∈ incoming,
        idealWireHighError ((p u - L) / (U - L)) (p u) (p root)) -
      (∑ u ∈ outgoing,
        idealWireHighError ((p root - L) / (U - L)) (p root) (p u))| ≤
      ((incoming.card + outgoing.card : ℕ) : ℝ) *
        ((5 / 48) * (3 + 2 * (η / (U - L))) *
          (U - L + 2 * η)) := by
  classical
  have hroot := hwindow root (Finset.mem_insert_self _ _)
  have hin (u : α) (hu : u ∈ incoming) :=
    hwindow u (Finset.mem_insert_of_mem
      (Finset.mem_union_left outgoing hu))
  have hout (u : α) (hu : u ∈ outgoing) :=
    hwindow u (Finset.mem_insert_of_mem
      (Finset.mem_union_right incoming hu))
  apply idealIncidentSignedError_abs_le incoming outgoing
    (fun u => idealWireHighError ((p u - L) / (U - L)) (p u) (p root))
    (fun u => idealWireHighError ((p root - L) / (U - L)) (p root) (p u))
    ((5 / 48) * (3 + 2 * (η / (U - L))) * (U - L + 2 * η))
  · intro u hu
    exact idealWireHighError_abs_le_of_encoded_window
      (p u) (p root) L U η hgap hη hL hU
      (hin u hu).1 (hin u hu).2 hroot.1 hroot.2
  · intro u hu
    exact idealWireHighError_abs_le_of_encoded_window
      (p root) (p u) L U η hgap hη hL hU
      hroot.1 hroot.2 (hout u hu).1 (hout u hu).2

end ThresholdMarketScale
end FairDivision.FE.Hardness
