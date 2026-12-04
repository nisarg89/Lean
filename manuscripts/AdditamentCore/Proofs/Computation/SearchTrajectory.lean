import AdditamentCore.Proofs.Computation.CoefficientBounds

/-! Propagation of rational sizes through the executed search moves of Appendix D. -/

namespace AdditamentPB

open EF1FPO.V5RamSize
open OAI.Optimization.LinearProgramming
open scoped BigOperators

variable {n m : ℕ}

/-- A bound on the common denominator multiplier and magnitude growth of a state move. -/
def RationalSearchState.growth (S T : RationalSearchState n m) (G H : ℕ) : Prop :=
  ∀ {D A : ℕ}, S.amountEnvelope D A →
    ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ G ∧ T.amountEnvelope (K * D) (A + H)

theorem RationalSearchState.growth_refl (S : RationalSearchState n m) (G H : ℕ) :
    S.growth S G H := by
  intro D A h
  refine ⟨1, by decide, Nat.one_le_pow _ _ (by decide), ?_⟩
  rw [one_mul]
  exact fun i c => (h i c).mono (dvd_refl _) (by omega)

theorem RationalSearchState.growth_trans {S T U : RationalSearchState n m} {G H G' H' : ℕ}
    (hST : S.growth T G H) (hTU : T.growth U G' H') :
    S.growth U (G + G') (H + H') := by
  intro D A h
  obtain ⟨K, hK, hKG, hT⟩ := hST h
  obtain ⟨L, hL, hLG, hU⟩ := hTU hT
  refine ⟨L * K, Nat.mul_pos hL hK, ?_, ?_⟩
  · calc
      L * K ≤ 2 ^ G' * 2 ^ G := Nat.mul_le_mul hLG hKG
      _ = 2 ^ (G + G') := by rw [← pow_add, Nat.add_comm G']
  · simpa only [Nat.mul_assoc, Nat.add_assoc] using hU

theorem RationalSearchState.growth_mono {S T : RationalSearchState n m} {G H G' H' : ℕ}
    (hST : S.growth T G H) (hG : G ≤ G') (hH : H ≤ H') :
    S.growth T G' H' := by
  intro D A h
  obtain ⟨K, hK, hKG, hT⟩ := hST h
  refine ⟨K, hK, hKG.trans (Nat.pow_le_pow_right (by decide) hG), ?_⟩
  exact fun i c => (hT i c).mono (dvd_refl _) (by omega)

theorem RationalSearchState.foldl_growth {ι : Type*}
    (xs : List ι) (f : RationalSearchState n m → ι → RationalSearchState n m)
    (P : ι → Prop) (hxs : ∀ x ∈ xs, P x) (G H : ℕ)
    (hf : ∀ (S : RationalSearchState n m) x, P x → S.growth (f S x) G H) (S : RationalSearchState n m) :
    S.growth (xs.foldl f S) (xs.length * G) (xs.length * H) := by
  induction xs generalizing S with
  | nil => exact S.growth_refl _ _
  | cons x xs ih =>
    have hx : S.growth (f S x) G H := hf S x (hxs x (List.mem_cons_self ..))
    have hh : (f S x).growth (xs.foldl f (f S x)) (xs.length * G) (xs.length * H) :=
      ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (f S x)
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul, Nat.succ_mul,
      Nat.add_comm (xs.length * G), Nat.add_comm (xs.length * H)]
    intro D A h
    exact RationalSearchState.growth_trans hx hh h

theorem RationalSearchState.replaceColumn_growth (S : RationalSearchState n m)
    (c : Fin m) (f : Fin n → ℚ) {D A G H : ℕ}
    (hS : S.amountEnvelope D A)
    (hf : ∀ i, ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ G ∧ RationalEnvelope (K * D) (A + H) (f i)) :
    ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ (n * G) ∧
      (⟨insert c S.selected, fun i d => if d = c then f i else S.amount i d⟩ :
        RationalSearchState n m).amountEnvelope (K * D) (A + H) := by
  classical
  choose K hK hBound hF using hf
  obtain ⟨R, hR, hRBound, hDvd⟩ :=
    common_factor_of_finite K (fun i => ⟨hK i, hBound i⟩)
  refine ⟨R, hR, by simpa only [Fintype.card_fin] using hRBound, ?_⟩
  intro i d
  change RationalEnvelope (R * D) (A + H) (if d = c then f i else S.amount i d)
  split
  · exact (hF i).mono (Nat.mul_dvd_mul (hDvd i) (dvd_refl D)) le_rfl
  · exact (hS i d).mono ⟨R, Nat.mul_comm _ _⟩ (by omega)

/-- One ordinary insertion, including final clipping. -/
theorem rationalAdd_growth (E : RationalElection n m) (S : RationalSearchState n m) (c : Fin m) :
    let L := E.inputBits + 1
    let C := clippingCoefficientHeight m L
    S.growth (rationalAdd E S c) (n * (2 * L + 1) + n * m * (C + L))
      (2 * L + m + 2 + (C + m + 1)) := by
  intro L C D A hS
  have hOffer (i : Fin n) : ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ (2 * L + 1) ∧
      RationalEnvelope (K * D) (A + (2 * L + m + 2)) (rationalOffer E S i c) := by
    obtain ⟨K, hK, hKBound, hR⟩ := rationalOrdinaryOffer_envelope E S i c hS
    refine ⟨K, hK, hKBound.trans (Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)), ?_⟩
    exact hR.mono (dvd_refl _) (by dsimp [L]; omega)
  obtain ⟨K, hK, hKB, hQ⟩ := RationalSearchState.replaceColumn_growth S c
    (fun i => rationalOffer E S i c) hS hOffer
  obtain ⟨R, hR, hRB, hT⟩ := rationalClip_amount_envelope E _ hQ
  refine ⟨R * K, Nat.mul_pos hR hK, ?_, ?_⟩
  · rw [Nat.add_comm (n * (2 * L + 1)), pow_add]
    exact Nat.mul_le_mul hRB hKB
  · change (rationalAdd E S c).amountEnvelope
      ((R * K) * D) (A + (2 * L + m + 2 + (C + m + 1)))
    simpa only [rationalAdd, Nat.mul_assoc, Nat.add_assoc, C, L] using hT

theorem rationalPreparationPass_growth (E : RationalElection n m) (q δ : ℚ)
    (d : Fin m) (S : RationalSearchState n m) {P : ℕ}
    (hPrice : ∀ c, Height P (q * E.cost c)) :
    let L := E.inputBits
    let C := clippingCoefficientHeight m L
    S.growth (rationalPreparationPass E q δ d S).1
      (n * C + n * (P + n * m * L))
      (C + m + 1 + n * (P + n + m + 4)) := by
  classical
  intro L C D A hS
  let target := rationalTargetRate E S d
  let AH := A + C + m + 1
  have hRates (i : Fin n) : ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ C ∧
      RationalEnvelope (K * D) AH (target i) := by
    unfold target rationalTargetRate
    split
    · exact rationalClipScanRate_envelope (S.selected.erase d) (E.utility i)
        (S.amount i) (E.utility i d) (E.utility_height i d)
        (fun c _ => ⟨E.utility_nonneg i c, E.utility_height i c⟩) (fun c _ => hS i c)
    · exact ⟨1, by decide, Nat.one_le_pow _ _ (by decide), RationalEnvelope.zero _ _⟩
  choose k hk0 hkB hkR using hRates
  obtain ⟨R, hR0, hRB, hDvd⟩ :=
    common_factor_of_finite k (fun i => ⟨hk0 i, hkB i⟩)
  have hRBound : R ≤ 2 ^ (n * C) := by simpa only [Fintype.card_fin] using hRB
  let ud := fun x : Fin n × Fin m => (E.utility x.1 x.2).den
  have hu (x : Fin n × Fin m) : 0 < ud x ∧ ud x ≤ 2 ^ L :=
    ⟨Rat.den_pos _, (E.utility_height x.1 x.2).2⟩
  obtain ⟨U, hU0, hUB, hUDvd⟩ := common_factor_of_finite ud hu
  have hUBound : U ≤ 2 ^ (n * m * L) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hUB
  let F := (q * E.cost d).den * U
  let G := P + n * m * L
  let H := P + n + m + 4
  have hF0 : 0 < F := Nat.mul_pos (Rat.den_pos _) hU0
  have hFBound : F ≤ 2 ^ G := by
    rw [show G = P + n * m * L by rfl, pow_add]
    exact Nat.mul_le_mul (hPrice d).2 hUBound
  have hFold (xs : List (Fin n)) (Q : RationalSearchState n m) (stage a : ℕ)
      (hQ : Q.amountEnvelope (F ^ stage * (R * D)) (AH + a)) :
      RationalSearchState.amountEnvelope
        (xs.foldl (fun current i => rationalVoterTransfer E q d (target i) current i) Q)
        (F ^ (stage + xs.length) * (R * D)) (AH + (a + xs.length * H)) := by
    induction xs generalizing Q stage a with
    | nil =>
      simpa only [List.foldl_nil, List.length_nil, Nat.add_zero, Nat.zero_mul] using hQ
    | cons i xs ih =>
      have hr : RationalEnvelope (F ^ stage * (R * D)) (AH + a) (target i) := by
        have hd := Nat.mul_dvd_mul (hDvd i) (dvd_refl D)
        exact (hkR i).mono (hd.trans ⟨F ^ stage, Nat.mul_comm _ _⟩) (by omega)
      let next := rationalVoterTransfer E q d (target i) Q i
      have hNext : next.amountEnvelope (F ^ (stage + 1) * (R * D)) (AH + (a + H)) := by
        have hh := rationalVoterTransfer_envelope E q d (target i) Q i hQ hr
          (fun j c => hUDvd (j, c)) (hPrice d)
        have hMul : F ^ (stage + 1) * (R * D) = F * (F ^ stage * (R * D)) := by
          rw [pow_succ]
          ac_rfl
        rw [hMul]
        simpa only [Nat.add_assoc, next, F, H] using hh
      have hh := ih next (stage + 1) (a + H) hNext
      rw [List.foldl_cons]
      have hstage : stage + (i :: xs).length = stage + 1 + xs.length := by simp; omega
      have hmag : a + (i :: xs).length * H = a + H + xs.length * H := by
        rw [List.length_cons, Nat.succ_mul]
        omega
      rw [hstage, hmag]
      exact hh
  have hStart : S.amountEnvelope (F ^ 0 * (R * D)) (AH + 0) := by
    intro i c
    rw [pow_zero, one_mul, Nat.add_zero]
    exact (hS i c).mono ⟨R, Nat.mul_comm _ _⟩ (by dsimp [AH]; omega)
  have hOut := hFold (List.finRange n) S 0 0 hStart
  refine ⟨F ^ n * R, Nat.mul_pos (pow_pos hF0 _) hR0, ?_, ?_⟩
  · calc
      F ^ n * R ≤ (2 ^ G) ^ n * 2 ^ (n * C) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hFBound _) hRBound
      _ = 2 ^ (n * C + n * G) := by rw [← pow_mul, ← pow_add, Nat.mul_comm G]; ac_rfl
  · change RationalSearchState.amountEnvelope
      ((List.finRange n).foldl (fun current i => rationalVoterTransfer E q d (target i) current i) S)
      ((F ^ n * R) * D) (A + (C + m + 1 + n * H))
    simpa only [List.length_finRange, Nat.zero_add, Nat.mul_assoc, Nat.add_assoc, AH]
      using hOut

theorem rationalPrepare_growth (E : RationalElection n m) (q δ : ℚ)
    (fuel : ℕ) (S T : RationalSearchState n m) (d : Fin m) {P : ℕ}
    (hPrice : ∀ c, Height P (q * E.cost c)) (h : rationalPrepare E q δ fuel S = some (d, T)) :
    let L := E.inputBits
    let C := clippingCoefficientHeight m L
    S.growth T (fuel * (n * C + n * (P + n * m * L)))
      (fuel * (C + m + 1 + n * (P + n + m + 4))) := by
  intro L C
  let G := n * C + n * (P + n * m * L)
  let H := C + m + 1 + n * (P + n + m + 4)
  change S.growth T (fuel * G) (fuel * H)
  induction fuel generalizing S with
  | zero => simp [rationalPrepare] at h
  | succ fuel ih =>
    cases hc : mostUnderfunded E q S with
    | none => simp [rationalPrepare, hc] at h
    | some c =>
      cases hp : rationalPreparationPass E q δ c S with
      | mk U finished =>
        have hStep : S.growth U G H := by
          have hs : S.growth (rationalPreparationPass E q δ c S).1 G H :=
            rationalPreparationPass_growth E q δ c S hPrice
          intro D A hS
          simpa only [hp] using hs hS
        cases finished with
        | true =>
          simp [rationalPrepare, hc, hp] at h
          obtain ⟨_, rfl⟩ := h
          intro D A hh
          exact RationalSearchState.growth_mono hStep
            (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) hh
        | false =>
          have hTail : rationalPrepare E q δ fuel U = some (d, T) := by
            simpa [rationalPrepare, hc, hp] using h
          have hh : U.growth T (fuel * G) (fuel * H) := ih U hTail
          rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm (fuel * G), Nat.add_comm (fuel * H)]
          intro D A hS
          exact RationalSearchState.growth_trans hStep hh hS

theorem rationalMovingAdds_growth (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (time nextTime : ℚ) (f : ℕ) (S : RationalSearchState n m) {T : ℕ}
    (hTime : Height T time) :
    let L := (E.inputBits + 1) + (T + E.inputBits) + 1 + E.inputBits + 1
    let C := clippingCoefficientHeight m L
    S.growth (rationalMovingAdds E q d time nextTime f S)
      (f * (n * (C + E.inputBits))) (f * (C + m + 1)) := by
  intro L C
  let G := n * (C + E.inputBits)
  let H := C + m + 1
  change S.growth (rationalMovingAdds E q d time nextTime f S) (f * G) (f * H)
  induction f generalizing S with
  | zero =>
    intro D A hS
    exact S.growth_refl _ _ hS
  | succ f ih =>
    rw [rationalMovingAdds]
    split
    · intro D A hS
      exact S.growth_refl _ _ hS
    · rename_i c hc
      let Q : RationalSearchState n m := ⟨insert c S.selected,
        fun i x => if x = c then rationalMovingOffer E d time S i c else S.amount i x⟩
      have hStep : S.growth Q G H := by
        intro D A hS
        have hOffer (i : Fin n) : ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ (C + E.inputBits) ∧
            RationalEnvelope (K * D) (A + H) (rationalMovingOffer E d time S i c) := by
          obtain ⟨K, hK, hKB, hv⟩ := rationalMovingOffer_envelope E S d c i hTime hS
          exact ⟨K, hK, hKB, hv.mono (dvd_refl _) (by dsimp [H, C, L]; omega)⟩
        exact RationalSearchState.replaceColumn_growth S c
          (fun i => rationalMovingOffer E d time S i c) hS hOffer
      have hTail : Q.growth (rationalMovingAdds E q d time nextTime f Q) (f * G) (f * H) :=
        ih Q
      change S.growth (rationalMovingAdds E q d time nextTime f Q)
        ((f + 1) * G) ((f + 1) * H)
      rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm (f * G), Nat.add_comm (f * H)]
      intro D A hS
      exact RationalSearchState.growth_trans hStep hTail hS

theorem rationalRemoveOnGrid_growth (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (J : ℕ) (S : RationalSearchState n m) :
    let T := 2 * (J + 1)
    let L := (E.inputBits + 1) + (T + E.inputBits) + 1 + E.inputBits + 1
    let C := clippingCoefficientHeight m L
    let L' := E.inputBits + 1
    let C' := clippingCoefficientHeight m L'
    S.growth (rationalRemoveOnGrid E q d J S)
      (J * (m * (n * (C + E.inputBits))) + n * m * (C' + L'))
      (J * (m * (C + m + 1)) + (C' + m + 1)) := by
  intro T L C L' C'
  let remaining : RationalSearchState n m :=
    ⟨S.selected.erase d, fun i c => if c = d then 0 else S.amount i c⟩
  let move := fun (Q : RationalSearchState n m) (j : ℕ) =>
    rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m Q
  let moved := (List.range J).foldl move remaining
  let G := m * (n * (C + E.inputBits))
  let H := m * (C + m + 1)
  have hMove (Q : RationalSearchState n m) (j : ℕ) (hj : j < J) :
      Q.growth (move Q j) G H := by
    have ht : Height T ((j : ℚ) / J) := gridTime_height hj.le
    intro D A hS
    exact rationalMovingAdds_growth E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m Q ht hS
  have hFold : remaining.growth moved (J * G) (J * H) := by
    have hf : remaining.growth moved ((List.range J).length * G) ((List.range J).length * H) :=
      RationalSearchState.foldl_growth (List.range J) move (fun j => j < J)
        (fun _ h => List.mem_range.mp h) G H hMove remaining
    intro D A h
    simpa only [List.length_range] using hf h
  intro D A hS
  have hRemaining : remaining.amountEnvelope D A := by
    intro i c
    change RationalEnvelope D A (if c = d then 0 else S.amount i c)
    split
    · exact RationalEnvelope.zero _ _
    · exact hS i c
  obtain ⟨K, hK, hKB, hMoved⟩ := hFold hRemaining
  obtain ⟨R, hR, hRB, hClip⟩ := rationalClip_amount_envelope E moved hMoved
  refine ⟨R * K, Nat.mul_pos hR hK, ?_, ?_⟩
  · change R * K ≤ 2 ^ (J * G + n * m * (C' + L'))
    rw [Nat.add_comm (J * G), pow_add]
    exact Nat.mul_le_mul hRB hKB
  · change (rationalClip E moved).amountEnvelope
      ((R * K) * D) (A + (J * H + (C' + m + 1)))
    simpa only [Nat.mul_assoc, Nat.add_assoc, C', L'] using hClip

/-- Compose the full executed search with upper bounds for either outer move. -/
theorem rationalSearchLoop_growth (E : RationalElection n m) (q δ : ℚ)
    (passFuel grid fuel : ℕ) (S T : RationalSearchState n m) {G H G' H' : ℕ}
    (hAdd : ∀ (S : RationalSearchState n m) c, S.growth (rationalAdd E S c) G H)
    (hPrep : ∀ S S' d, rationalPrepare E q δ passFuel S = some (d, S') → S.growth S' G H)
    (hRemove : ∀ (S : RationalSearchState n m) d, S.growth (rationalRemoveOnGrid E q d grid S) G' H')
    (h : rationalSearchLoop E q δ passFuel grid fuel S = some T) :
    S.growth T (fuel * (G + G')) (fuel * (H + H')) := by
  induction fuel generalizing S with
  | zero => simp [rationalSearchLoop] at h
  | succ fuel ih =>
    rw [rationalSearchLoop] at h
    split at h
    · rename_i c hc
      have hFirst : S.growth (rationalAdd E S c) G H := hAdd S c
      have hNext : (rationalAdd E S c).growth T (fuel * (G + G')) (fuel * (H + H')) :=
        ih (rationalAdd E S c) h
      intro D A hS
      apply RationalSearchState.growth_mono (RationalSearchState.growth_trans hFirst hNext)
        _ _ hS
      all_goals rw [Nat.succ_mul]; omega
    · split at h
      · have hEq : S = T := Option.some.inj h
        subst T
        intro D A hS
        exact S.growth_refl _ _ hS
      · cases hp : rationalPrepare E q δ passFuel S with
        | none => simp [hp] at h
        | some result =>
          obtain ⟨d, U⟩ := result
          have hFirst : S.growth U G H := hPrep S U d hp
          have hTail : rationalSearchLoop E q δ passFuel grid fuel
              (rationalRemoveOnGrid E q d grid U) = some T := by
            simpa [hp] using h
          have hMid : U.growth (rationalRemoveOnGrid E q d grid U) G' H' := hRemove U d
          have hNext : (rationalRemoveOnGrid E q d grid U).growth T
              (fuel * (G + G')) (fuel * (H + H')) :=
            ih (rationalRemoveOnGrid E q d grid U) hTail
          rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm (fuel * (G + G')),
            Nat.add_comm (fuel * (H + H'))]
          intro D A hS
          exact RationalSearchState.growth_trans
            (fun {D A} => RationalSearchState.growth_trans hFirst hMid (D := D) (A := A))
            hNext hS

theorem initialSearchState_amount_envelope (E : RationalElection n m) (q : ℚ) :
    (initialSearchState E q).amountEnvelope 1 0 := by
  exact fun _ _ => RationalEnvelope.zero _ _

theorem RationalSearchState.growth_ratBits {S T : RationalSearchState n m} {G H : ℕ}
    (hST : S.growth T G H) (hS : S.amountEnvelope 1 0) :
    ∀ i c, RAM.ratBits (T.amount i c) ≤ 3 + 2 * (H + G) := by
  obtain ⟨K, hK, hB, hT⟩ := hST hS
  intro i c
  have hAmount : RationalEnvelope K H (T.amount i c) := by
    simpa only [Nat.mul_one, Nat.zero_add] using hT i c
  exact ratBits_of_dvd_and_abs hK hAmount.1 hB hAmount.2

/-- A single bound applied to both growth exponents of an outer search move. -/
def rationalSearchMoveBound (n m L P passFuel grid : ℕ) : ℕ :=
  let C := clippingCoefficientHeight m L
  let C' := clippingCoefficientHeight m (L + 1)
  let G := clippingCoefficientHeight m ((L + 1) + (2 * (grid + 1) + L) + 1 + L + 1)
  (n * (2 * (L + 1) + 1) + n * m * (C' + (L + 1)) +
    (2 * (L + 1) + m + 2 + (C' + m + 1))) +
  passFuel * ((n * C + n * (P + n * m * L)) + (C + m + 1 + n * (P + n + m + 4))) +
  grid * (m * (n * (G + L)) + m * (G + m + 1)) +
  (n * m * (C' + (L + 1)) + (C' + m + 1))

theorem rationalSearchLoop_input_growth (E : RationalElection n m) (q δ : ℚ)
    (passFuel grid fuel : ℕ) (S T : RationalSearchState n m) {P : ℕ}
    (hPrice : ∀ c, Height P (q * E.cost c))
    (h : rationalSearchLoop E q δ passFuel grid fuel S = some T) :
    let B := rationalSearchMoveBound n m E.inputBits P passFuel grid
    S.growth T (fuel * (2 * B)) (fuel * (2 * B)) := by
  intro B
  let L := E.inputBits
  let C := clippingCoefficientHeight m L
  let C' := clippingCoefficientHeight m (L + 1)
  let R := clippingCoefficientHeight m ((L + 1) + (2 * (grid + 1) + L) + 1 + L + 1)
  let addG := n * (2 * (L + 1) + 1) + n * m * (C' + (L + 1))
  let addH := 2 * (L + 1) + m + 2 + (C' + m + 1)
  let prepG := n * C + n * (P + n * m * L)
  let prepH := C + m + 1 + n * (P + n + m + 4)
  let removeG := m * (n * (R + L))
  let removeH := m * (R + m + 1)
  let clipG := n * m * (C' + (L + 1))
  let clipH := C' + m + 1
  have hB : B = (addG + addH) + passFuel * (prepG + prepH) +
      grid * (removeG + removeH) + (clipG + clipH) := rfl
  have hAdd (Q : RationalSearchState n m) (c : Fin m) :
      Q.growth (rationalAdd E Q c) B B := by
    have hQ : Q.growth (rationalAdd E Q c) addG addH := rationalAdd_growth E Q c
    intro D A hS
    exact RationalSearchState.growth_mono hQ (by rw [hB]; omega) (by rw [hB]; omega) hS
  have hPrep (Q U : RationalSearchState n m) (d : Fin m)
      (hp : rationalPrepare E q δ passFuel Q = some (d, U)) : Q.growth U B B := by
    have hQ : Q.growth U (passFuel * prepG) (passFuel * prepH) :=
      rationalPrepare_growth E q δ passFuel Q U d hPrice hp
    have hG : passFuel * prepG ≤ passFuel * (prepG + prepH) :=
      Nat.mul_le_mul_left _ (by omega)
    have hH : passFuel * prepH ≤ passFuel * (prepG + prepH) :=
      Nat.mul_le_mul_left _ (by omega)
    intro D A hS
    exact RationalSearchState.growth_mono hQ (by rw [hB]; omega) (by rw [hB]; omega) hS
  have hRemove (Q : RationalSearchState n m) (d : Fin m) :
      Q.growth (rationalRemoveOnGrid E q d grid Q) B B := by
    have hQ : Q.growth (rationalRemoveOnGrid E q d grid Q)
        (grid * removeG + clipG) (grid * removeH + clipH) :=
      rationalRemoveOnGrid_growth E q d grid Q
    have hG : grid * removeG ≤ grid * (removeG + removeH) :=
      Nat.mul_le_mul_left _ (by omega)
    have hH : grid * removeH ≤ grid * (removeG + removeH) :=
      Nat.mul_le_mul_left _ (by omega)
    intro D A hS
    exact RationalSearchState.growth_mono hQ (by rw [hB]; omega) (by rw [hB]; omega) hS
  rw [two_mul]
  intro D A hS
  exact rationalSearchLoop_growth E q δ passFuel grid fuel S T hAdd hPrep hRemove h hS

theorem rationalSearchLoop_input_ratBits (E : RationalElection n m) (q δ : ℚ)
    (passFuel grid fuel : ℕ) (T : RationalSearchState n m) {P : ℕ}
    (hPrice : ∀ c, Height P (q * E.cost c))
    (h : rationalSearchLoop E q δ passFuel grid fuel (initialSearchState E q) = some T) :
    let B := rationalSearchMoveBound n m E.inputBits P passFuel grid
    ∀ i c, RAM.ratBits (T.amount i c) ≤ 3 + 8 * (fuel * B) := by
  intro B i c
  have hGrowth : (initialSearchState E q).growth T (fuel * (2 * B)) (fuel * (2 * B)) :=
    rationalSearchLoop_input_growth E q δ passFuel grid fuel _ T hPrice h
  calc
    _ ≤ 3 + 2 * (fuel * (2 * B) + fuel * (2 * B)) :=
      RationalSearchState.growth_ratBits hGrowth (initialSearchState_amount_envelope E q) i c
    _ = _ := by ring

theorem rationalSearchMoveBound_mono {n m L P passes grid n' m' L' P' passes' grid' : ℕ}
    (hn : n ≤ n') (hm : m ≤ m') (hL : L ≤ L') (hP : P ≤ P')
    (hp : passes ≤ passes') (hg : grid ≤ grid') :
    rationalSearchMoveBound n m L P passes grid ≤ rationalSearchMoveBound n' m' L' P' passes' grid' := by
  simp only [rationalSearchMoveBound, clippingCoefficientHeight]
  gcongr

/-- The nontrivial unit-cost branch has budget strictly below the number of candidates. -/
theorem RationalElection.unitCosts_budget_le_inputBits (E : RationalElection n m)
    (hUnit : E.unitCosts) (h : E.budget < E.costList.sum) : E.budget ≤ E.inputBits := by
  rw [E.unitCosts_costList_sum hUnit] at h
  have hCount := E.counts_le_inputBits
  omega

private theorem searchWorstWidth_poly (X : ℕ) :
    let Z := X + 1
    let M := 4 * Z * Z * Z
    let J := 8 * Z * Z * Z * Z
    let passes := 1 + 4 * Z * Z * M * Z * Z
    let steps := 1 + 8 * Z * (2 * Z + 1) * Z * Z + Z
    3 + 8 * (steps * rationalSearchMoveBound Z Z Z (8 * Z) passes J) ≤
      RAM.polyBound 10000000 15 X := by
  intro Z M J passes steps
  have hZ : 1 ≤ Z := by dsimp [Z]; omega
  have hp (d : ℕ) (hd : d ≤ 15) : Z ^ d ≤ Z ^ 15 :=
    Nat.pow_le_pow_right hZ hd
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have h4 := hp 4 (by decide)
  have h5 := hp 5 (by decide)
  have h6 := hp 6 (by decide)
  have h7 := hp 7 (by decide)
  have h8 := hp 8 (by decide)
  have h9 := hp 9 (by decide)
  have h10 := hp 10 (by decide)
  have h11 := hp 11 (by decide)
  have h12 := hp 12 (by decide)
  have h13 := hp 13 (by decide)
  have h14 := hp 14 (by decide)
  simp only [pow_zero] at h0
  simp only [pow_one] at h1
  change 3 + 8 * (steps * rationalSearchMoveBound Z Z Z (8 * Z) passes J) ≤ 10000000 * Z ^ 15
  calc
    _ = 115 + 312 * Z + 472 * Z ^ 2 + 1256 * Z ^ 3 + 3504 * Z ^ 4 + 6168 * Z ^ 5 + 7360 * Z ^ 6 + 4416 * Z ^ 7 + 9152 * Z ^ 8 + 30784 * Z ^ 9 + 42880 * Z ^ 10 + 35584 * Z ^ 11 + 61568 * Z ^ 12 + 103424 * Z ^ 13 + 60416 * Z ^ 14 + 18432 * Z ^ 15 := by
      simp only [rationalSearchMoveBound, clippingCoefficientHeight, steps, passes, J, M]
      ring
    _ ≤ _ := by omega

theorem searchInputWidth_poly (E : RationalElection n m) {X : ℕ}
    (hL : E.inputBits ≤ X) (hb : E.budget ≤ X) :
    let P := 5 * E.inputBits + 2 * m + 1
    let M := 4 * n * E.budget * m
    let J := 8 * n * m * E.budget * m
    let passes := 1 + 4 * n * m * M * E.budget * m
    let steps := 1 + 8 * n * (2 * m + 1) * E.budget * m + m
    3 + 8 * (steps * rationalSearchMoveBound n m E.inputBits P passes J) ≤
      RAM.polyBound 10000000 15 X := by
  intro P M J passes steps
  let Z := X + 1
  let M' := 4 * Z * Z * Z
  let J' := 8 * Z * Z * Z * Z
  let passes' := 1 + 4 * Z * Z * M' * Z * Z
  let steps' := 1 + 8 * Z * (2 * Z + 1) * Z * Z + Z
  have hNM := E.counts_le_inputBits
  have hn : n ≤ Z := by dsimp [Z]; omega
  have hm : m ≤ Z := by dsimp [Z]; omega
  have hL' : E.inputBits ≤ Z := by dsimp [Z]; omega
  have hb' : E.budget ≤ Z := by dsimp [Z]; omega
  have hP : P ≤ 8 * Z := by dsimp [P, Z]; omega
  have hM : M ≤ M' := by dsimp [M, M']; gcongr
  have hJ : J ≤ J' := by dsimp [J, J']; gcongr
  have hp : passes ≤ passes' := by dsimp only [passes, passes']; gcongr
  have hs : steps ≤ steps' := by dsimp [steps, steps']; gcongr
  have hg : rationalSearchMoveBound n m E.inputBits P passes J ≤
      rationalSearchMoveBound Z Z Z (8 * Z) passes' J' := by
    simp only [rationalSearchMoveBound, clippingCoefficientHeight]
    gcongr
  calc
    _ ≤ 3 + 8 * (steps' * rationalSearchMoveBound Z Z Z (8 * Z) passes' J') := by
      gcongr
    _ ≤ _ := searchWorstWidth_poly X

/-- The input-size bound for the matrix after the shifted-quota search. -/
theorem rationalSearch_shifted_amount_ratBits (E : RationalElection n m)
    {b' : ℕ} (hb' : b' ≤ E.costList.sum) (T : RationalSearchState n m)
    (h :
      let q : ℚ := (n : ℚ) / b' + 1 / ((E.budget : ℚ) * b')
      let δ : ℚ := 1 / ((E.budget : ℚ) * m)
      let M := 4 * n * E.budget * m
      let J := 8 * n * m * E.budget * m
      let passFuel := 1 + 4 * n * m * M * E.budget * m
      let stepFuel := 1 + 8 * n * (2 * m + 1) * E.budget * m + m
      rationalSearchLoop E q δ passFuel J stepFuel (initialSearchState E q) = some T) :
    ∀ i c, RAM.ratBits (T.amount i c) ≤ RAM.polyBound 10000000 15 (E.inputBits + E.budget) ∧
      (E.unitCosts → E.budget < E.costList.sum →
        RAM.ratBits (T.amount i c) ≤ RAM.polyBound 10000000 15 E.inputBits) := by
  let q : ℚ := (n : ℚ) / b' + 1 / ((E.budget : ℚ) * b')
  let δ : ℚ := 1 / ((E.budget : ℚ) * m)
  let P := 5 * E.inputBits + 2 * m + 1
  let M := 4 * n * E.budget * m
  let J := 8 * n * m * E.budget * m
  let passes := 1 + 4 * n * m * M * E.budget * m
  let steps := 1 + 8 * n * (2 * m + 1) * E.budget * m + m
  have hPrice (c : Fin m) : Height P (q * E.cost c) :=
    ((E.shiftedRate_height hb').mul (E.cost_height c)).mono (by dsimp [P]; omega)
  intro i c
  have hContent := rationalSearchLoop_input_ratBits E q δ passes J steps T hPrice h i c
  refine ⟨hContent.trans (searchInputWidth_poly E (by omega) (by omega)), ?_⟩
  intro hUnit hBranch
  exact hContent.trans (searchInputWidth_poly E le_rfl
    (E.unitCosts_budget_le_inputBits hUnit hBranch))

end AdditamentPB

