import FairDivision.Topology.Volovikov.ModTwoJoinObstruction

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeFavoritePairedObstruction

open scoped BigOperators
open FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.Volovikov
open FairDivision.Topology.Volovikov.ModTwoRealFourier

/-- A pair of centered regular-representation vectors has a joint zero on the
universal join with `2 * 2^r - 1` colors. Each nontrivial sign character occurs
once for each vector. -/
theorem exists_joint_zero_modTwo {r : ℕ} (hr : 0 < r)
    (f : C(simplicialRealization (universalJoinComplex (2 * 2^r - 1)
      (Fin r → ZMod 2)), Fin 2 → (Fin r → ZMod 2) → ℝ))
    (hCenter : ∀ x b, ∑ g, f x b g = 0)
    (hEquiv : ∀ a x b g, f (translateJoinRealization a x) b g = f x b (g - a)) :
    ∃ x, f x = 0 := by
  classical
  by_contra! hNonzero
  let G := Fin r → ZMod 2
  let N := 2 * 2^r - 1
  let I := {ψ : AddChar G ℂ // ψ ≠ 0}
  let D := 2 * (2^r - 1) - 1
  let K := D + 1
  have hTwo := elementaryAbelian_exponentTwo r
  have hCardG : Fintype.card G = 2^r := by simp [G]
  have hAtLeastTwo : 2 ≤ 2^r := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ r by omega)
  have hCardI : Fintype.card I = 2^r - 1 := by simp [I, AddChar.card_eq, hCardG]
  have hK : K = 2 * (2^r - 1) := by dsimp [K, D]; omega
  have hCard : Fintype.card (Fin 2 × I) = K := by simp [hCardI, hK]
  let e : Fin K ≃ Fin 2 × I := (Fintype.equivFinOfCardEq hCard).symm
  let δ : G → Fin K → ZMod 2 := fun a i => characterBit hTwo (e i).2.1 a
  let ε : Fin K → Fin r → ZMod 2 := fun i q => δ (Pi.single q 1) i
  have hε : ∀ i, ε i ≠ 0 := by
    intro i
    exact generator_values_ne_zero (characterBit hTwo (e i).2.1)
      (characterBit_ne_zero hTwo (e i).2.1 (e i).2.2)
  let v : simplicialRealization (universalJoinComplex N G) → Fin K → ℝ :=
    fun x i => coefficient (e i).2.1 (f x (e i).1)
  have hvCont : Continuous v := by
    apply continuous_pi
    intro i
    exact (continuous_coefficient (e i).2.1).comp
      ((continuous_apply (e i).1).comp f.continuous)
  have hvNonzero : ∀ x, v x ≠ 0 := by
    intro x hx
    apply hNonzero x
    funext b
    change f x b = 0
    by_contra hb
    obtain ⟨ψ, hψ⟩ := exists_nonzero_coefficient hTwo (f x b) (hCenter x b) hb
    obtain ⟨i, hi⟩ := e.surjective (b, ψ)
    apply hψ
    simpa only [v, hi, Pi.zero_apply] using congrFun hx i
  have hvEquiv : ∀ a x, v (translateJoinRealization a x) =
      SignedCoordinateJoin.flipCoordinates (δ a) (v x) := by
    intro a x
    funext i
    have hSource : f (translateJoinRealization a x) (e i).1 =
        (fun g => f x (e i).1 (g - a)) := funext (hEquiv a x (e i).1)
    change coefficient (e i).2.1 (f (translateJoinRealization a x) (e i).1) =
      SignedCoordinateJoin.sign (Multiplicative.ofAdd (δ a i)) * coefficient (e i).2.1 (f x (e i).1)
    rw [hSource, coefficient_translate hTwo, SignedCoordinateJoin.sign_ofAdd,
      ← realCharacter_eq_bit_sign hTwo]
  let Φ : C(simplicialRealization (universalJoinComplex N G), Fin K → Dvoretzky.ElemAb.L2 → ℝ) :=
    ⟨fun x => SignedCoordinateJoin.coordinates (v x),
      SignedCoordinateJoin.continuous_coordinates_comp v hvCont hvNonzero⟩
  have hΦEquiv : ∀ a x, Φ (translateJoinRealization a x) =
      Dvoretzky.ElemAb.tflip (δ a) (Φ x) := by
    intro a x
    change SignedCoordinateJoin.coordinates (v (translateJoinRealization a x)) =
      Dvoretzky.ElemAb.tflip (δ a) (SignedCoordinateJoin.coordinates (v x))
    rw [hvEquiv, SignedCoordinateJoin.coordinates_flip]
  have hDim : K < N := by rw [hK]; dsimp [N]; omega
  let ambient := universalJoinDKGMAmbientMap 0 Φ
  apply Dvoretzky.ElemAb.elemAb_join (N := N) (D := D) hDim ε hε ambient
  · exact universalJoinDKGMAmbientMap_continuousOn 0 Φ
  · intro x hx
    have hOn := universalJoinDKGMAmbientMap_on_source 0 Φ
      (⟨x, hx⟩ : DKGMJoinSpace N G)
    rw [show ambient x = Φ ((universalJoinDKGMHomeomorph N G).symm ⟨x, hx⟩) from hOn]
    exact SignedCoordinateJoin.coordinates_mem _ (hvNonzero _)
  · intro q x hx
    have h := universalJoinDKGMAmbientMap_equivariant 0
      (fun a y => Dvoretzky.ElemAb.tflip (δ a) y) Φ hΦEquiv (Pi.single q 1) hx
    have hNeg : -(Pi.single q (1 : ZMod 2) : G) = Pi.single q 1 := by
      apply neg_eq_iff_add_eq_zero.mpr
      exact hTwo _
    simpa only [ambient, Dvoretzky.ElemAb.egen, hNeg, δ, ε] using h


end FairDivision.BF.Addendum.CakeFavoritePairedObstruction
