import FairDivision.Topology.AAK.CyclicPrismSelection
import FairDivision.Topology.FiniteEquivariantExtension
import FairDivision.Topology.AAK.ThreeBlockObstruction

/-! # Pathwise separation with two auxiliary equalities -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Topology.AAK.CyclicPathZero

open FairDivision.Topology.AAK.CyclicPrismSelection (Source sourceAct)
open FairDivision.Topology.AAK.ThreeBlockClassifier (Ambient)
open FairDivision.Topology.AAK.ThreeBlockObstruction (ambientAct)
open FairDivision.Topology.AAK.ZeroFreeBipyramid (total cyclicPerm permuteVector)
open scoped BigOperators

abbrev Rows (p k : ℕ) := Fin k → ZMod p → ℝ

section Pullback

variable {p k : ℕ} {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

def zeroDomain (E : C(B × X, Rows p k)) : Set (B × X) := {z | E z = 0}

theorem isClosed_zeroDomain (E : C(B × X, Rows p k)) : IsClosed (zeroDomain E) :=
  isClosed_eq E.continuous continuous_const

theorem zeroDomain_invariant (E : C(B × X, Rows p k))
    (act : ZMod p → X → X)
    (heq : ∀ a b x i g, E (b, act a x) i g = E (b, x) i (-a + g))
    (a : ZMod p) (z : B × X) (hz : z ∈ zeroDomain E) :
    (z.1, act a z.2) ∈ zeroDomain E := by
  change E z = 0 at hz
  change E (z.1, act a z.2) = 0
  funext i g
  rw [heq, hz]
  rfl

def pathEvaluation (path : C(unitInterval, B)) : C(unitInterval × X, B × X) where
  toFun z := (path z.1, z.2)
  continuous_toFun := (path.continuous.comp continuous_fst).prodMk continuous_snd

def pathZeroMap (E : C(B × X, Rows p k)) (path : C(unitInterval, B)) :
    C(zeroDomain (E.comp (pathEvaluation path)), zeroDomain E) where
  toFun z := ⟨pathEvaluation path z, z.property⟩
  continuous_toFun := ((pathEvaluation path).continuous.comp continuous_subtype_val).subtype_mk _

end Pullback

section Scores

variable {p N : ℕ} [Fact p.Prime]

def rotate (a : ZMod p) (x : Source p N) : Source p N :=
  sourceAct p N (Multiplicative.ofAdd (-a)) x

private theorem rotate_add (a b : ZMod p) (x : Source p N) :
    rotate (a + b) x = rotate a (rotate b x) := by
  apply Subtype.ext
  change Dvoretzky.joinAct (Multiplicative.ofAdd (-(a + b))) x.1 =
    Dvoretzky.joinAct (Multiplicative.ofAdd (-a))
      (Dvoretzky.joinAct (Multiplicative.ofAdd (-b)) x.1)
  rw [Dvoretzky.Dold.joinAct_mul']
  exact congrArg (fun c : ZMod p => Dvoretzky.joinAct (Multiplicative.ofAdd c) x.1)
    (by abel : -(a + b) = -a + -b)

private theorem continuous_rotate (a : ZMod p) : Continuous (rotate (N := N) a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_pi fun g =>
    (continuous_apply (g * Multiplicative.ofAdd (-a))).comp
      ((continuous_apply i).comp continuous_subtype_val)

private theorem exists_score_extension {k : ℕ} (E : C(unitInterval × Source p N, Rows p k))
    (heq : ∀ a t x i g, E (t, rotate a x) i g = E (t, x) i (-a + g))
    (T : C(zeroDomain E, ZMod p → ℝ))
    (hT : ∀ a (z : zeroDomain E) g,
      T ⟨(z.1.1, rotate a z.1.2), zeroDomain_invariant E rotate heq a z.1 z.2⟩ g =
        T z (-a + g)) :
    ∃ U : C(unitInterval × Source p N, ZMod p → ℝ),
      U.restrict (zeroDomain E) = T ∧
      ∀ a t x g, U (t, rotate a x) g = U (t, x) (-a + g) := by
  let act (a : ZMod p) (z : unitInterval × Source p N) := (z.1, rotate a z.2)
  obtain ⟨U, hU, hEq⟩ := FairDivision.Topology.FiniteEquivariantExtension.exists_cyclic_extension act
    (fun a b z => Prod.ext rfl (rotate_add a b z.2))
    (fun a => continuous_fst.prodMk ((continuous_rotate a).comp continuous_snd))
    (isClosed_zeroDomain E) (zeroDomain_invariant E rotate heq) T (by
      intro a z g
      simpa [act, ← add_assoc] using hT a z (a + g))
  refine ⟨U, hU, ?_⟩
  intro a t x g
  simpa [act, ← add_assoc] using hEq a (t, x) (-a + g)

private def mean (v : ZMod p → ℝ) : ℝ := (∑ g, v g) / (p : ℝ)

private theorem continuous_mean : Continuous (mean (p := p)) :=
  (continuous_finsetSum _ fun g _ => continuous_apply g).div_const _

private theorem mean_shift (a : ZMod p) (v : ZMod p → ℝ) :
    mean (fun g => v (-a + g)) = mean v := by
  unfold mean
  exact congrArg (fun s : ℝ => s / (p : ℝ))
    (Fintype.sum_equiv (Equiv.addLeft (-a)) (fun g => v (-a + g)) v (fun _ => rfl))

private theorem sum_centered (v : ZMod p → ℝ) : ∑ g, (v g - mean v) = 0 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mean,
    mul_div_cancel₀ _ hp, sub_self]

private def testMap (E : C(unitInterval × Source p N, Rows p 2))
    (U : C(unitInterval × Source p N, ZMod p → ℝ)) :
    C(unitInterval × Source p N, Ambient p) where
  toFun z := (mean (U z), ![E z 0, E z 1, fun g => U z g - mean (U z)])
  continuous_toFun := by
    have hm := continuous_mean.comp U.continuous
    apply hm.prodMk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : unitInterval × Source p N => E z 0)
      exact (continuous_apply (0 : Fin 2)).comp E.continuous
    · change Continuous (fun z : unitInterval × Source p N => E z 1)
      exact (continuous_apply (1 : Fin 2)).comp E.continuous
    · exact continuous_pi fun g => ((continuous_apply g).comp U.continuous).sub hm

private theorem aux_zero_of_test_rows_zero (E : C(unitInterval × Source p N, Rows p 2))
    (U : C(unitInterval × Source p N, ZMod p → ℝ)) (z : unitInterval × Source p N)
    (hz : (testMap E U z).2 = 0) : E z = 0 := by
  funext i g
  fin_cases i
  · exact congrFun (congrFun hz 0) g
  · exact congrFun (congrFun hz 1) g

private theorem exists_cylinder_zero (hN : 3 * (p - 1) < N)
    (E : C(unitInterval × Source p N, Rows p 2))
    (hred : ∀ z i, total (E z i) = 0)
    (heq : ∀ a t x i g, E (t, rotate a x) i g = E (t, x) i (-a + g))
    (T : C(zeroDomain E, ZMod p → ℝ))
    (hT : ∀ a (z : zeroDomain E) g,
      T ⟨(z.1.1, rotate a z.1.2), zeroDomain_invariant E rotate heq a z.1 z.2⟩ g =
        T z (-a + g))
    (hSouth : ∀ z : zeroDomain E, z.1.1 = 0 → ∀ g, T z g ≤ 0)
    (hNorth : ∀ z : zeroDomain E, z.1.1 = 1 → ∀ g, 0 ≤ T z g) :
    ∃ z : zeroDomain E, T z = 0 := by
  obtain ⟨U, hU, hUeq⟩ := exists_score_extension E heq T hT
  have hAgree (z : zeroDomain E) : U z = T z :=
    congrArg (fun f : C(zeroDomain E, ZMod p → ℝ) => f z) hU
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hTestEq (a : ZMod p) (t : unitInterval) (x : Source p N) :
      testMap E U (t, rotate a x) = ambientAct p a (testMap E U (t, x)) := by
    have hmean : mean (U (t, rotate a x)) = mean (U (t, x)) :=
      (congrArg mean (funext (hUeq a t x))).trans (mean_shift a (U (t, x)))
    apply Prod.ext hmean
    funext i g
    change (testMap E U (t, rotate a x)).2 i g = (testMap E U (t, x)).2 i (-a + g)
    fin_cases i
    · exact heq a t x 0 g
    · exact heq a t x 1 g
    · change U (t, rotate a x) g - mean (U (t, rotate a x)) =
        U (t, x) (-a + g) - mean (U (t, x))
      rw [hUeq, hmean]
  obtain ⟨t, x, hz⟩ := FairDivision.Topology.AAK.ThreeBlockObstruction.exists_zero hN (testMap E U)
    (by
      intro z i
      fin_cases i
      · exact hred z 0
      · exact hred z 1
      · exact sum_centered (U z))
    (by
      intro g t x
      simpa [rotate] using hTestEq (-g.toAdd) t x)
    (by
      intro x hrows
      let z : zeroDomain E := ⟨(0, x), aux_zero_of_test_rows_zero E U (0, x) hrows⟩
      change mean (U z) ≤ 0
      rw [hAgree]
      exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun g _ => hSouth z rfl g) hp)
    (by
      intro x hrows
      let z : zeroDomain E := ⟨(1, x), aux_zero_of_test_rows_zero E U (1, x) hrows⟩
      change 0 ≤ mean (U z)
      rw [hAgree]
      exact div_nonneg (Finset.sum_nonneg fun g _ => hNorth z rfl g) hp)
  have hrows : (testMap E U (t, x)).2 = 0 := congrArg Prod.snd hz
  let z : zeroDomain E := ⟨(t, x), aux_zero_of_test_rows_zero E U (t, x) hrows⟩
  refine ⟨z, ?_⟩
  rw [← hAgree]
  funext g
  have hc := congrFun (congrFun hrows 2) g
  have hm : mean (U z) = 0 := congrArg Prod.fst hz
  change U z g - mean (U z) = 0 at hc
  rwa [hm, sub_zero] at hc

def thresholdAux {J : Type*} [TopologicalSpace J] {L H : ℝ}
    (E : C(J × Source p N, Rows p 2)) : C((J × Set.Icc L H) × Source p N, Rows p 2) :=
  E.comp ⟨fun z => (z.1.1, z.2), (continuous_fst.comp continuous_fst).prodMk continuous_snd⟩

/-- Every continuous lower-to-upper threshold path meets a joint zero of the
two reduced auxiliary rows and the score vector, which is defined only where
the auxiliary rows vanish. Taking `N = 3 * (p - 1) + 1` gives the manuscript join. -/
theorem exists_joint_zero_along_path {J : Type*} [TopologicalSpace J] {L H : ℝ}
    (hN : 3 * (p - 1) < N)
    (E : C(J × Source p N, Rows p 2))
    (hred : ∀ z i, total (E z i) = 0)
    (heq : ∀ a b x i g, E (b, rotate a x) i g = E (b, x) i (-a + g))
    (T : C(zeroDomain (thresholdAux (L := L) (H := H) E), ZMod p → ℝ))
    (hT : ∀ a (z : zeroDomain (thresholdAux (L := L) (H := H) E)) g,
      T ⟨(z.1.1, rotate a z.1.2),
        zeroDomain_invariant _ rotate (fun a b => heq a b.1) a z.1 z.2⟩ g = T z (-a + g))
    (hLower : ∀ (z : zeroDomain (thresholdAux (L := L) (H := H) E)),
      (z.1.1.2 : ℝ) = L → ∀ g, T z g ≤ 0)
    (hUpper : ∀ (z : zeroDomain (thresholdAux (L := L) (H := H) E)),
      (z.1.1.2 : ℝ) = H → ∀ g, 0 ≤ T z g)
    (path : C(unitInterval, J × Set.Icc L H))
    (hStart : ((path 0).2 : ℝ) = L) (hEnd : ((path 1).2 : ℝ) = H) :
    ∃ t x, ∃ hz : E ((path t).1, x) = 0, T ⟨(path t, x), hz⟩ = 0 := by
  let A := thresholdAux (L := L) (H := H) E
  let Ep := A.comp (pathEvaluation path)
  let lift := pathZeroMap A path
  obtain ⟨z, hz⟩ := exists_cylinder_zero hN Ep (fun z => hred ((path z.1).1, z.2))
    (fun a t => heq a (path t).1) (T.comp lift)
    (fun a z g => hT a (lift z) g)
    (by
      intro z hh
      apply hLower (lift z)
      change ((path z.1.1).2 : ℝ) = L
      simpa only [hh] using hStart)
    (by
      intro z hh
      apply hUpper (lift z)
      change ((path z.1.1).2 : ℝ) = H
      simpa only [hh] using hEnd)
  exact ⟨z.1.1, z.1.2, z.property, hz⟩

end Scores


end FairDivision.Topology.AAK.CyclicPathZero
