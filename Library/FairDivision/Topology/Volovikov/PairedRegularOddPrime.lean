import FairDivision.Topology.Volovikov.OddPrimeElementaryCharacterJoin
import FairDivision.Topology.Volovikov.CyclicRegularCharacterCoordinates
import FairDivision.Topology.Volovikov.ElementaryAbelianCharacterCount
import FairDivision.Topology.Volovikov.UniversalJoinDKGMRealization

set_option autoImplicit false

namespace FairDivision.Topology.Volovikov.PairedRegularOddPrime

open scoped BigOperators
open FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.Volovikov
local notation "coefficient" =>
  _root_.FairDivision.Topology.Volovikov.CyclicRegularCharacterCoordinates.coefficient

private abbrev Characters (p r : ℕ) [NeZero p] :=
  {ψ : AddChar (Fin r → ZMod p) ℂ // ψ ≠ 0}

private def opposite {p r : ℕ} [NeZero p] (ψ : Characters p r) : Characters p r :=
  ⟨-ψ.1, neg_ne_zero.mpr ψ.2⟩

private theorem opposite_opposite {p r : ℕ} [NeZero p] (ψ : Characters p r) :
    opposite (opposite ψ) = ψ := Subtype.ext (neg_neg _)

private theorem opposite_ne {p r : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (ψ : Characters p r) : opposite ψ ≠ ψ := by
  have hTwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hDiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hDiv with hOne | hEq
    · exact (Fact.out : p.Prime).ne_one hOne
    · exact hp hEq
  intro h
  let e := elementaryAbelianCharacterEquiv p r
  have hNeg : -(e.symm ψ.1) = e.symm ψ.1 := by
    rw [← map_neg]
    exact congrArg (fun χ : AddChar (Fin r → ZMod p) ℂ => e.symm χ) (congrArg Subtype.val h)
  apply ψ.2
  apply e.symm.injective
  rw [map_zero]
  funext k
  have hk := congrFun hNeg k
  change -(e.symm ψ.1 k) = e.symm ψ.1 k at hk
  apply (mul_eq_zero.mp ?_).resolve_left hTwo
  calc
    2 * e.symm ψ.1 k = -(e.symm ψ.1 k) + e.symm ψ.1 k := by rw [hk, two_mul]
    _ = 0 := neg_add_cancel _

section Reindex

variable {I : Type*} [Fintype I] {opp : I → I}
  (hInv : Function.Involutive opp) (hFree : ∀ i, opp i ≠ i)
  (order : I ≃ Fin (Fintype.card I))

private abbrev Reps := {i : I // order i < order (opp i)}

include hInv hFree in
private theorem representative_or_opposite (i : I) :
    order i < order (opp i) ∨ order (opp i) < order (opp (opp i)) := by
  rw [hInv i]
  exact lt_or_gt_of_ne (fun h => hFree i (order.injective h).symm)

private noncomputable def pairReindex : (Reps (opp := opp) order ⊕ Reps (opp := opp) order) ≃ I := by
  let f : Reps (opp := opp) order ⊕ Reps (opp := opp) order → I :=
    Sum.elim Subtype.val (fun i => opp i.1)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (first | first) (second | second) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change first.1 = opp second.1 at h
      have hOpp := congrArg opp h
      rw [hInv second.1] at hOpp
      exact (lt_asymm first.2 (by rw [hOpp, h]; exact second.2)).elim
    · change opp first.1 = second.1 at h
      have hOpp := congrArg opp h
      rw [hInv first.1] at hOpp
      exact (lt_asymm second.2 (by rw [← hOpp, ← h]; exact first.2)).elim
    · exact congrArg Sum.inr (Subtype.ext (hInv.injective h))
  · intro i
    rcases representative_or_opposite hInv hFree order i with hi | hi
    · exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
    · exact ⟨Sum.inr ⟨opp i, hi⟩, hInv i⟩

end Reindex

private theorem coefficient_neg_real (G : Type*) [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (ψ : AddChar G ℂ) :
    coefficient G (fun g => (f g : ℂ)) (-ψ) =
      star (coefficient G (fun g => (f g : ℂ)) ψ) := by
  classical
  let b := AddChar.complexBasis G
  let z : G → ℂ := fun g => f g
  have hExpand : (∑ χ : AddChar G ℂ, star (coefficient G z (-χ)) • b χ) = z := by
    funext g
    have hChar (χ : AddChar G ℂ) : star (χ g) = (-χ) g := by
      rw [AddChar.neg_apply']
      exact (AddChar.inv_apply_eq_conj χ g).symm
    calc
      _ = ∑ χ : AddChar G ℂ, star (coefficient G z (-χ)) * χ g := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, AddChar.complexBasis_apply]
      _ = ∑ χ : AddChar G ℂ, star (coefficient G z χ * χ g) := by
        apply Fintype.sum_equiv (Equiv.neg _)
        intro χ
        change star (coefficient G z (-χ)) * χ g = star (coefficient G z (-χ) * (-χ) g)
        rw [star_mul, hChar, neg_neg, mul_comm]
      _ = star (z g) := by
        change (∑ χ : AddChar G ℂ, (starRingEnd ℂ) (coefficient G z χ * χ g)) = _
        rw [← map_sum]
        apply congrArg (starRingEnd ℂ)
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
          AddChar.complexBasis_apply,
          _root_.FairDivision.Topology.Volovikov.CyclicRegularCharacterCoordinates.coefficient] using congrFun (b.sum_equivFun z) g
      _ = z g := by simp [z]
  have h := congrArg (fun w => b.equivFun w (-ψ)) hExpand
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, b.equivFun_self, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    neg_neg, _root_.FairDivision.Topology.Volovikov.CyclicRegularCharacterCoordinates.coefficient, b] using h.symm

/-- Two centered real regular-representation vectors have a joint zero on
the universal join with `2 * p^r - 1` colors. For each vector, one complex
Fourier coordinate suffices for each pair of opposite characters. -/
theorem exists_joint_zero_oddPrime {p r : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hr : 0 < r)
    (f : C(simplicialRealization (universalJoinComplex (2 * p^r - 1)
      (Fin r → ZMod p)), Fin 2 → (Fin r → ZMod p) → ℝ))
    (hCenter : ∀ x b, ∑ g, f x b g = 0)
    (hEquiv : ∀ a x b g, f (translateJoinRealization a x) b g = f x b (g - a)) :
    ∃ x, f x = 0 := by
  classical
  by_contra! hNonzero
  let G := Fin r → ZMod p
  let N := 2 * p^r - 1
  let q := p^r - 1
  let order := Fintype.equivFin (Characters p r)
  let R := Reps (opp := opposite) order
  let pairs : R ⊕ R ≃ Characters p r :=
    pairReindex opposite_opposite (opposite_ne hp) order
  have hCount : Fintype.card R + Fintype.card R = p^r - 1 := by
    simpa only [Fintype.card_sum, nontrivialElementaryAbelianCharacter_card] using
      Fintype.card_congr pairs
  have hCard : Fintype.card (Fin 2 × R) = q := by
    rw [Fintype.card_prod, Fintype.card_fin, two_mul]
    exact hCount
  let e : Fin q ≃ Fin 2 × R := (Fintype.equivFinOfCardEq hCard).symm
  let ψ : Fin q → Characters p r := fun i => (e i).2.1
  let charIndex := elementaryAbelianCharacterEquiv p r
  let a : Fin q → Fin r → ZMod p := fun i => charIndex.symm (ψ i).1
  have ha : ∀ i, a i ≠ 0 := by
    intro i hi
    apply (ψ i).2
    calc
      (ψ i).1 = charIndex (a i) := (charIndex.apply_symm_apply _).symm
      _ = 0 := by rw [hi, map_zero]
  let v : C(simplicialRealization (universalJoinComplex N G), Fin q → ℂ) :=
    ⟨fun x i => coefficient G (fun g => (f x (e i).1 g : ℂ)) (ψ i).1,
      continuous_pi fun i =>
        (CyclicRegularCharacterCoordinates.coefficient_continuous G (ψ i).1).comp
          (continuous_pi fun g => Complex.continuous_ofReal.comp
            ((continuous_apply_apply (e i).1 g).comp f.continuous))⟩
  have hvNonzero : ∀ x, v x ≠ 0 := by
    intro x hx
    apply hNonzero x
    funext b g
    change f x b g = 0
    let z : G → ℂ := fun h => f x b h
    have hzCenter : ∑ h, z h = 0 := by
      change (∑ h : G, (f x b h : ℂ)) = 0
      exact_mod_cast hCenter x b
    have hz : z = 0 := by
      by_contra hzNonzero
      apply CyclicRegularCharacterCoordinates.nontrivial_coordinates_nonzero G hzCenter hzNonzero
      have hRep (j : R) : coefficient G z j.1.1 = 0 := by
        have h := congrFun hx (e.symm (b, j))
        simpa only [v, ψ, z, ContinuousMap.coe_mk, Equiv.apply_symm_apply, Pi.zero_apply] using h
      funext χ
      obtain ⟨j, rfl⟩ := pairs.surjective χ
      cases j with
      | inl j => exact hRep j
      | inr j =>
        change coefficient G z (-j.1.1) = 0
        rw [coefficient_neg_real G (f x b), hRep j, star_zero]
    have hg := congrFun hz g
    change (f x b g : ℂ) = 0 at hg
    exact_mod_cast hg
  have hvEquiv : ∀ t x, v (translateJoinRealization t x) =
      fun i => (ψ i).1 (-t) * v x i := by
    intro t x
    funext i
    have hSource : (fun g => (f (translateJoinRealization t x) (e i).1 g : ℂ)) =
        complexRegularTranslate t (fun g => (f x (e i).1 g : ℂ)) := by
      funext g
      change (f (translateJoinRealization t x) (e i).1 g : ℂ) = (f x (e i).1 (g - t) : ℂ)
      rw [hEquiv]
    change coefficient G (fun g => (f (translateJoinRealization t x) (e i).1 g : ℂ)) (ψ i).1 = _
    rw [hSource, CyclicRegularCharacterCoordinates.coefficient_translate]
    rfl
  have hq : 0 < q := by
    have hpTwo := (Fact.out : p.Prime).two_le
    have hPow := Nat.pow_le_pow_right (by omega : 1 ≤ p) (show 1 ≤ r by omega)
    rw [pow_one] at hPow
    dsimp [q]
    omega
  have hDim : q + q < N := by dsimp [q, N]; omega
  let ambient := universalJoinDKGMAmbientMap 0 v
  apply OddPrimeElementaryCharacterJoin.no_equivariant_map p r q N hp hq hDim a ha ambient
  · exact universalJoinDKGMAmbientMap_continuousOn 0 v
  · intro x hx
    rw [show ambient x = v ((universalJoinDKGMHomeomorph N G).symm ⟨x, hx⟩) from
      universalJoinDKGMAmbientMap_on_source 0 v ⟨x, hx⟩]
    exact hvNonzero _
  · intro k x hx
    have h := universalJoinDKGMAmbientMap_equivariant 0
      (fun t w i => (ψ i).1 (-t) * w i) v hvEquiv (Pi.single k 1) hx
    change ambient (Dvoretzky.joinAct (Multiplicative.ofAdd (Pi.single k 1)) x) = _
    rw [show ambient (Dvoretzky.joinAct (Multiplicative.ofAdd (Pi.single k 1)) x) = _ from h]
    funext i
    have hGen : (ψ i).1 (Pi.single k 1) = OddPrimeElementaryCharacterJoin.baseCharacter p (a i k) := by
      calc
        _ = charIndex (a i) (Pi.single k 1) :=
          congrArg (fun χ : AddChar G ℂ => χ (Pi.single k 1)) (charIndex.apply_symm_apply _).symm
        _ = _ := by
          rw [show charIndex (a i) = elementaryAbelianCharacter p r (a i) from rfl,
            elementaryAbelianCharacter_apply_single, OddPrimeElementaryCharacterJoin.canonical_character_at_one]
    exact congrArg (· * ambient x i) ((congrArg (ψ i).1 (neg_neg _)).trans hGen)


end FairDivision.Topology.Volovikov.PairedRegularOddPrime
