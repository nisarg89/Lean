import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchInstance
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Parameters
import Lax109476Proofs.RationalArithmeticBounds

/-! The mesh recovery LP has short literal coefficients on every branch. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace FairDivision.FE.MixedManna.DivisibleMembership.MeshProgramHeight

open BranchInstance SquareUpdateWords
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalArithmeticBounds

private abbrev HasHeight (q : ℚ) (e : ℕ) := Height q (2 ^ e)

private def AffineHeight {n : ℕ} (u : RationalAffine n) (e : ℕ) : Prop :=
  (∀ j, HasHeight (u.coefficient j) e) ∧ HasHeight u.constant e

private theorem widen {q : ℚ} {e f : ℕ} (h : HasHeight q e) (hle : e ≤ f) : HasHeight q f :=
  height_mono q h (Nat.pow_le_pow_right (by decide) hle)

private theorem affine_widen {n e f : ℕ} {u : RationalAffine n} (h : AffineHeight u e) (hle : e ≤ f) :
    AffineHeight u f := ⟨fun i => widen (h.1 i) hle, widen h.2 hle⟩

private theorem zero_height : HasHeight 0 0 := height_zero
private theorem one_height : HasHeight 1 1 := by unfold HasHeight Height; decide
private theorem two_height : HasHeight 2 1 := by unfold HasHeight Height; decide

private theorem add_height {q r : ℚ} {e f : ℕ} (hq : HasHeight q e) (hr : HasHeight r f) :
    HasHeight (q + r) (e + f + 1) := by
  unfold HasHeight
  rw [pow_succ, pow_add]
  simpa only [Nat.mul_left_comm, Nat.mul_comm (2 : ℕ), Nat.mul_assoc] using
    height_add q r (2 ^ e) (2 ^ f) hq hr

private theorem mul_height {q r : ℚ} {e f : ℕ} (hq : HasHeight q e) (hr : HasHeight r f) :
    HasHeight (q * r) (e + f) := by
  simpa only [HasHeight, pow_add] using height_mul q r (2 ^ e) (2 ^ f) hq hr

private theorem neg_height {q : ℚ} {e : ℕ} (h : HasHeight q e) : HasHeight (-q) e :=
  height_neg q _ h

private theorem affine_neg {n e : ℕ} {u : RationalAffine n} (h : AffineHeight u e) : AffineHeight u.neg e :=
  ⟨fun i => neg_height (h.1 i), neg_height h.2⟩

private theorem affine_plus {n e f : ℕ} {u v : RationalAffine n}
    (hu : AffineHeight u e) (hv : AffineHeight v f) : AffineHeight (plus u v) (e + f + 1) :=
  ⟨fun j => add_height (hu.1 j) (hv.1 j), add_height hu.2 hv.2⟩

private theorem affine_minus {n e f : ℕ} {u v : RationalAffine n}
    (hu : AffineHeight u e) (hv : AffineHeight v f) : AffineHeight (minus u v) (e + f + 1) :=
  affine_plus hu (affine_neg hv)

private theorem affine_scale {n e f : ℕ} {u : RationalAffine n} {q : ℚ}
    (hq : HasHeight q e) (hu : AffineHeight u f) : AffineHeight (scale q u) (e + f) :=
  ⟨fun j => mul_height hq (hu.1 j), mul_height hq hu.2⟩

private theorem affine_shift {n e f : ℕ} {u : RationalAffine n} {q : ℚ}
    (hu : AffineHeight u e) (hq : HasHeight q f) : AffineHeight (u.shift q) (e + f + 1) :=
  ⟨fun j => widen (hu.1 j) (by omega), add_height hu.2 hq⟩

private theorem affine_literal {n e : ℕ} {q : ℚ} (hq : HasHeight q e) :
    AffineHeight (RationalAffine.literal n q) e := ⟨fun _ => widen zero_height (Nat.zero_le _), hq⟩

private theorem affine_projection {n : ℕ} (j : Fin n) : AffineHeight (projection j) 1 := by
  refine ⟨fun i => ?_, widen zero_height (by decide)⟩
  change HasHeight (if i = j then 1 else 0) 1
  split_ifs
  · exact one_height
  · exact widen zero_height (by decide)

private theorem affine_sum {n k e : ℕ} {u : Fin k → RationalAffine n} (h : ∀ i, AffineHeight (u i) e) :
    AffineHeight (sumForms u) ((e + 1) * k) := by
  have bound (f : Fin k → ℚ) (hf : ∀ i, HasHeight (f i) e) : HasHeight (∑ i, f i) ((e + 1) * k) := by
    have := height_sum Finset.univ f (2 ^ e) (fun i _ => hf i)
    simpa only [HasHeight, Finset.card_univ, Fintype.card_fin, pow_succ', pow_mul] using this
  exact ⟨fun j => bound _ (fun i => (h i).1 j), bound _ (fun i => (h i).2)⟩

private theorem affine_raw {N e : ℕ} (v : Fin N → Fin N → ℚ) (P : ℚ)
    (hv : ∀ i g, HasHeight (v i g) e) (hP : HasHeight (2 * P) e) (k : StateCoordinate N) :
    AffineHeight (raw v P k) (2 * e + 4 * N + 10) := by
  rcases k with ⟨i, g⟩ | (i | (g | i))
  · exact affine_widen (affine_shift (affine_minus (affine_minus
      (affine_plus (affine_projection _) (affine_scale (hv i g) (affine_projection _)))
      (affine_projection _)) (affine_projection _)) hP) (by omega)
  · exact affine_widen (affine_shift (affine_plus (affine_projection _)
      (affine_sum (fun _ => affine_projection _))) (neg_height one_height)) (by omega)
  · exact affine_widen (affine_shift (affine_plus (affine_projection _)
      (affine_sum (fun _ => affine_projection _))) (neg_height one_height)) (by omega)
  · exact affine_widen (affine_minus (affine_plus (affine_projection _)
      (affine_sum (fun _ => affine_projection _))) (affine_sum (fun _ => affine_projection _))) (by omega)

private theorem affine_envyRaw {N e : ℕ} (v : Fin N → Fin N → ℚ)
    (hv : ∀ i g, HasHeight (v i g) e) (i j : Fin N) :
    AffineHeight (envyRaw v i j) ((e + 4) * N) := by
  exact affine_sum (fun g => affine_scale (hv i g) (affine_minus (affine_projection _) (affine_projection _)))

private theorem branch_heights {N e : ℕ} (a : PacketData N) (he : 1 ≤ e)
    (hv : ∀ i g, HasHeight (a.v i g) e) (hδ : HasHeight a.δ e) (hP : HasHeight (2 * a.P) e) :
    let t := 3 * e + 4 * N + 13 + (e + 4) * N
    (∀ r, AffineHeight (region a r) t) ∧ (∀ i, AffineHeight (residual a i) t) := by
  let t := 3 * e + 4 * N + 13 + (e + 4) * N
  let u := 2 * e + 4 * N + 10
  have hlo (i : StateCoordinate N) : HasHeight (low a.δ i) e := by
    rcases i with ⟨i, g⟩ | (i | (g | i)) <;> first | exact hδ | exact widen zero_height (Nat.zero_le _)
  have hhi (i : StateCoordinate N) : HasHeight (high a.P i) e := by
    rcases i with ⟨i, g⟩ | (i | (g | i)) <;>
      first | exact hP | exact widen two_height he | exact widen one_height he
  have hraw (i : StateCoordinate N) : AffineHeight (raw a.v a.P i) u := affine_raw _ _ hv hP i
  constructor
  · intro r
    rcases h : (regionCode N).symm r with ⟨s, k⟩ | ⟨edge, k⟩
    · rw [region, h]
      let j := (stateCode N).symm s
      have lo := hlo j
      have hi := hhi j
      have hr := hraw j
      change AffineHeight (branchRegion (chosen a j) (low a.δ j) (high a.P j) (raw a.v a.P j) k) t
      cases chosen a j <;> fin_cases k <;> simp only [branchRegion, Fin.cons_zero, Fin.cons_succ] <;>
        first
        | exact affine_widen (affine_shift hr (neg_height lo)) (by dsimp [t, u]; omega)
        | exact affine_widen (affine_shift hr (neg_height hi)) (by dsimp [t, u]; omega)
        | exact affine_widen (affine_shift (affine_neg hr) lo) (by dsimp [t, u]; omega)
        | exact affine_widen (affine_shift (affine_neg hr) hi) (by dsimp [t, u]; omega)
        | exact affine_literal (widen zero_height (Nat.zero_le _))
    · rw [region, h]
      let z := (e + 4) * N
      let E := envyRaw a.v edge.divNat edge.modNat
      let sign := if 0 ≤ E.eval (pack a) then E.neg else E
      let chosenForm := if 0 ≤ E.eval (pack a) then E else RationalAffine.literal (variableCount N) 0
      let equality := minus (arc edge.divNat edge.modNat) chosenForm
      have hEnv : AffineHeight E z := affine_envyRaw a.v hv edge.divNat edge.modNat
      have hSign : AffineHeight sign z := by
        dsimp only [sign]
        split_ifs
        · exact affine_neg hEnv
        · exact hEnv
      have hChoose : AffineHeight chosenForm z := by
        dsimp only [chosenForm]
        split_ifs
        · exact hEnv
        · exact affine_literal (widen zero_height (Nat.zero_le _))
      have hEq : AffineHeight equality (1 + z + 1) := affine_minus (affine_projection _) hChoose
      change AffineHeight (if k = 0 then sign else if k = 1 then equality else equality.neg) t
      split_ifs
      · exact affine_widen hSign (by dsimp [t, z]; omega)
      · exact affine_widen hEq (by dsimp [t, z]; omega)
      · exact affine_widen (affine_neg hEq) (by dsimp [t, z]; omega)
  · intro i
    let j := (stateCode N).symm i
    have h : AffineHeight (branchValue (chosen a j) (low a.δ j) (high a.P j) (raw a.v a.P j)) u := by
      cases chosen a j <;> simp only [branchValue]
      · exact affine_literal (widen (hlo j) (by dsimp [u]; omega))
      · exact hraw j
      · exact affine_literal (widen (hhi j) (by dsimp [u]; omega))
    exact affine_widen (affine_minus (affine_projection _) h) (by dsimp [t, u]; omega)
theorem input_bounds {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℚ) :
    let L := (rationalInstanceBits v).length
    n * m ≤ L ∧ 10 ≤ L ∧ ∀ i g, Height (v i g) (2 ^ L) := by
  let c (i : Fin n) (g : Fin m) := (rationalEntryBits (v i g)).length
  let T := ∑ i, ∑ g, c i g
  have hlen : (rationalInstanceBits v).length = (2 * n.size + 1) + (2 * m.size + 1) + T :=
    rationalInstanceBits_length v
  have entry_le (i : Fin n) (g : Fin m) : c i g ≤ T :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (c i j)) (Finset.mem_univ g)).trans
      (Finset.single_le_sum (fun j _ => Nat.zero_le (∑ k, c j k)) (Finset.mem_univ i))
  have entry_min (i : Fin n) (g : Fin m) : 4 ≤ c i g := by
    have h := rationalEntryArithmeticBits_le_symbolCost (v i g)
    have hd := Nat.size_pos.mpr (v i g).den_pos
    dsimp [c]
    rw [rationalEntryBits_length]
    omega
  have hnm : n * m ≤ T := by
    calc
      n * m = ∑ _i : Fin n, ∑ _g : Fin m, (1 : ℕ) := by simp
      _ ≤ T := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g _ => by have := entry_min i g; omega
  have hT : 4 ≤ T := (entry_min ⟨0, hn⟩ ⟨0, hm⟩).trans (entry_le _ _)
  have hs := Nat.size_pos.mpr hn
  have ht := Nat.size_pos.mpr hm
  refine ⟨by omega, by omega, fun i g => ?_⟩
  have h := (rationalEntryArithmeticBits_le_length (v i g)).trans (entry_le i g)
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem near_entry_heights {m n k t : ℕ} {region : Fin m → RationalAffine n}
    {residual : Fin k → RationalAffine n} (ht : 1 ≤ t)
    (hr : ∀ i, AffineHeight (region i) t) (hs : ∀ i, AffineHeight (residual i) t) :
    let P := nearProgram region residual
    (∀ i j, HasHeight (P.A i j) t) ∧ (∀ i, HasHeight (P.b i) t) ∧ (∀ j, HasHeight (P.c j) t) := by
  have hz := widen zero_height (Nat.zero_le t)
  have hn := widen (neg_height one_height) ht
  constructor
  · intro i j
    unfold nearProgram
    dsimp only
    split
    next r _ =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.lastCases_last] using hz
      · simpa only [Fin.lastCases_castSucc] using (hr r).1 j
    next r _ =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.lastCases_last] using hn
      · simpa only [Fin.lastCases_castSucc] using (hs r).1 j
    next r _ =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.lastCases_last] using hn
      · simpa only [Fin.lastCases_castSucc] using (affine_neg (hs r)).1 j
  constructor
  · intro i
    unfold nearProgram
    dsimp only
    split
    · exact neg_height (hr _).2
    · exact neg_height (hs _).2
    · exact neg_height (affine_neg (hs _)).2
  · intro j
    change HasHeight (residualObjective _ j) t
    unfold residualObjective
    split_ifs
    · exact hn
    · exact hz

private theorem sum_le_mul {n : ℕ} (f : Fin n → ℕ) (C : ℕ) (h : ∀ i, f i ≤ C) :
    (∑ i, f i) ≤ n * C := by
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => h i)

theorem program_bits {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ) (a : PacketData (n * m))
    (hv : a.v = cloneValues v)
    (hδ : a.δ = Parameters.floor (rationalInstanceBits v).length (n * m))
    (hP : a.P = Parameters.priceLimit (rationalInstanceBits v).length (n * m)) :
    bitSize (encodeProgram (BranchInstance.program a)) ≤
      7000 * ((rationalInstanceBits v).length + 1) ^ 7 := by
  let N := n * m
  let L := (rationalInstanceBits v).length
  let B := L + 1
  let e := 8 * B ^ 2
  obtain ⟨hN, hL, hV⟩ := input_bounds hn hm v
  change N ≤ L at hN
  change 10 ≤ L at hL
  have hB : 11 ≤ B := by omega
  have hNB : N ≤ B := by omega
  have hBB : 1 ≤ B := by omega
  have he : 1 ≤ e := by dsimp [e]; nlinarith
  have hlen : L ≤ e := by dsimp [e, B]; nlinarith
  have hV' (i g : Fin N) : HasHeight (a.v i g) e := by
    rw [hv]
    exact widen (hV ((cloneIndex n m).symm i).1 ((copyIndex n m).symm g).1) hlen
  have hδ' : HasHeight a.δ e := by
    rw [hδ, Parameters.floor]
    have hFour : HasHeight 4 2 := by unfold HasHeight Height; decide
    have hBase : HasHeight (1 / 4) 2 := by
      rw [one_div]
      exact height_inv 4 _ hFour
    have hp := height_pow (1 / 4) (2 ^ 2) ((2 * L + 1) * N + 1) hBase
    have hp' : HasHeight ((1 / 4) ^ ((2 * L + 1) * N + 1)) (2 * ((2 * L + 1) * N + 1)) := by
      simpa only [HasHeight, pow_mul] using hp
    apply widen hp'
    have hmul := Nat.mul_le_mul (show 2 * L + 1 ≤ 2 * B by omega) hNB
    dsimp only [e]
    nlinarith
  have hP' : HasHeight (2 * a.P) e := by
    have h8 : HasHeight 8 3 := by unfold HasHeight Height; decide
    have hN' : HasHeight ((N + 1 : ℕ) : ℚ) N := height_nat _ _
      (Nat.lt_two_pow_self (n := N)) (Nat.one_le_pow _ _ (by decide))
    have hV'' : HasHeight ((Parameters.valuationBound L : ℕ) : ℚ) L :=
      height_nat _ _ le_rfl (Nat.one_le_pow _ _ (by decide))
    have h := mul_height two_height (mul_height (mul_height h8 hN') hV'')
    rw [hP]
    change HasHeight (2 * (8 * ((N + 1 : ℕ) : ℚ) * (Parameters.valuationBound L : ℚ))) e
    exact widen h (by dsimp [e, B]; nlinarith)
  obtain ⟨hRegion, hResidual⟩ := branch_heights a he hV' hδ' hP'
  let t := 3 * e + 4 * N + 13 + (e + 4) * N
  have ht : t ≤ 20 * B ^ 3 := by
    have hmul := Nat.mul_le_mul_left (e + 4) hNB
    have hsq : 11 * B ^ 2 ≤ B ^ 3 := by
      nlinarith only [Nat.mul_le_mul_right (B ^ 2) hB]
    dsimp only [e] at *
    dsimp only [t, e]
    nlinarith only [hmul, hsq, hNB, hB, Nat.zero_le (B ^ 2)]
  let P := BranchInstance.program a
  let R := regionCount N + (stateDimension N + stateDimension N)
  let C := variableCount N + 1
  have hR : R ≤ 19 * B ^ 2 := by
    have hprod := Nat.mul_le_mul hNB hNB
    have hlin := Nat.mul_le_mul_left B hBB
    dsimp only [R, regionCount, stateDimension]
    nlinarith only [hprod, hlin, hNB]
  have hC : C ≤ 6 * B ^ 2 := by
    have hprod := Nat.mul_le_mul hNB hNB
    have hlin := Nat.mul_le_mul_left B hBB
    dsimp only [C, variableCount, stateDimension]
    nlinarith only [hprod, hlin, hNB, hBB]
  obtain ⟨hA, hb, hc⟩ := near_entry_heights (by dsimp [t]; omega : 1 ≤ t) hRegion hResidual
  have bits (q : ℚ) (hq : HasHeight q t) : bitSize (encodeRational q) ≤ 46 * B ^ 3 := by
    have h := height_encoding q _ hq
    rw [Nat.size_pow] at h
    nlinarith only [h, ht, Nat.one_le_pow 3 B hBB]
  have ha (i : Fin R) := sum_le_mul (fun j : Fin C => bitSize (encodeRational (P.A i j)))
    (46 * B ^ 3) (fun j => bits _ (hA i j))
  have ha' := sum_le_mul _ _ ha
  have hb' := sum_le_mul (fun i : Fin R => bitSize (encodeRational (P.b i))) _ (fun i => bits _ (hb i))
  have hc' := sum_le_mul (fun j : Fin C => bitSize (encodeRational (P.c j))) _ (fun j => bits _ (hc j))
  change bitSize (encodeProgram P) ≤ 7000 * B ^ 7
  rw [Lax109476Proofs.EncodingSize.program_size]
  change R.size + C.size + 2 + _ + _ + _ ≤ _
  have h1 := Nat.mul_le_mul hR (Nat.mul_le_mul_right (46 * B ^ 3) hC)
  have h2 := Nat.mul_le_mul_right (46 * B ^ 3) hR
  have h3 := Nat.mul_le_mul_right (46 * B ^ 3) hC
  have hsizeR : R.size ≤ R := Lax109476Proofs.RationalSizeBounds.size_le_self R
  have hsizeC : C.size ≤ C := Lax109476Proofs.RationalSizeBounds.size_le_self C
  have hp25 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right hBB (by decide)
  have hp57 : B ^ 5 ≤ B ^ 7 := Nat.pow_le_pow_right hBB (by decide)
  have hp : 1 ≤ B ^ 7 := Nat.one_le_pow _ _ hBB
  nlinarith only [ha', hb', hc', hR, hC, hsizeR, hsizeC, h1, h2, h3, hp25, hp57, hp]

end FairDivision.FE.MixedManna.DivisibleMembership.MeshProgramHeight
