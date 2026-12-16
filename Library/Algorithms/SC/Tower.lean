import Algorithms.SC.Codes
import PaperLib.FieldTheory.FunctionField.GarciaStichtenothPlaces
import Papers.arxiv_1807_01166.GarciaStichtenothGenus
import PaperLib.FieldTheory.FunctionField.GoppaCode

/-! The common evaluation set and the two one-point codes over the field of 16384 elements. -/
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth Papers.arxiv_1807_01166
open TauCeti TauCeti.Divisor TauCeti.AlgebraicGeometry

local instance : Fintype CodeField := Fintype.ofFinite _

theorem cardField : Fintype.card CodeField = 128 ^ 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 14 (by decide)

abbrev Tuples (n : ℕ) := ↥(splittingTupleSet CodeField cardField n)
abbrev Ordering (n : ℕ) := Fin (towerLength n) ≃ Tuples n
abbrev Level (n : ℕ) := fullField CodeField 128 n

theorem orderingExists (n : ℕ) : Nonempty (Ordering n) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin, Fintype.card_coe, card_splittingTupleSet, towerLength, pow_succ]
  ring

variable {n : ℕ} (e : Ordering n)

def place (i : Fin (towerLength n)) : Place CodeField (Level n) :=
  fullFieldEvalPlace CodeField cardField (e i).1
    (isTowerEvalTuple_of_mem_splittingTupleSet cardField (e i).2)

theorem placeDegree (i : Fin (towerLength n)) : (place e i).degree = 1 := by
  exact degree_fullFieldEvalPlace CodeField cardField _ _

theorem placeInjective : Function.Injective (place e) := by
  intro i j hij
  exact e.injective (Subtype.ext ((fullFieldEvalPlace_eq_iff CodeField cardField
    (isTowerEvalTuple_of_mem_splittingTupleSet cardField (e i).2)
    (isTowerEvalTuple_of_mem_splittingTupleSet cardField (e j).2)).mp hij))

def pole (n d : ℕ) : Divisor CodeField (Level n) :=
  (d : ℤ) • WeilDivisor.ofPoint (fullFieldInftyPlace CodeField cardField n)

theorem poleDegree (n d : ℕ) : Divisor.degree (pole n d) = d := by
  rw [pole, Divisor.degree_zsmul, Divisor.degree_ofPoint, degree_fullFieldInftyPlace, Nat.cast_one, mul_one]

theorem regular (d : ℕ) (i : Fin (towerLength n)) :
    (pole n d).coeff (place e i) = 0 := by
  unfold pole place
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne
    (fullFieldEvalPlace_ne_infty CodeField cardField _ _), mul_zero]

def code (d : ℕ) : Submodule CodeField (Symbols (towerLength n)) :=
  goppaEvalCode (placeDegree e) (regular e d)

theorem product {a b d : ℕ} (h : a + b ≤ d) :
    code e a * code e b ≤ code e d := by
  have hdiv : pole n a + pole n b ≤ pole n d := by
    intro q
    change (pole n a + pole n b).coeff q ≤ (pole n d).coeff q
    simp only [pole, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg _) q)
  apply Submodule.mul_le.mpr
  intro x hx y hy
  unfold code at hx hy ⊢
  obtain ⟨f,rfl⟩ := mem_goppaEvalCode_iff.mp hx
  obtain ⟨g,rfl⟩ := mem_goppaEvalCode_iff.mp hy
  refine mem_goppaEvalCode_iff.mpr ⟨⟨f.val * g.val,riemannRochSpace_mono hdiv
    (mul_mem_riemannRochSpace_add f.property g.property)⟩, ?_⟩
  funext i
  exact map_mul ((place e i).evalAtRational (placeDegree e i))
    (⟨f.val,mem_integers_of_mem_riemannRochSpace (regular e a i) f.property⟩ : (place e i).integers)
    (⟨g.val,mem_integers_of_mem_riemannRochSpace (regular e b i) g.property⟩ : (place e i).integers)

theorem cube : code e (towerLength n / 12) ^ 3 ≤ code e (towerLength n / 4) := by
  rw [pow_succ, pow_two]
  have h₁ := product e (a := towerLength n / 12) (b := towerLength n / 12)
    (d := towerLength n / 6) (by omega)
  have h₂ := product e (a := towerLength n / 6) (b := towerLength n / 12)
    (d := towerLength n / 4) (by omega)
  exact Submodule.mul_le.mpr fun x hx y hy => h₂ (Submodule.mul_mem_mul (h₁ hx) hy)

theorem rate :
    towerLength n ≤ 16 * Module.finrank CodeField (code e (towerLength n / 12)) := by
  have hF := fullField_isFunctionField CodeField cardField n
  have hdeg : Divisor.degree (pole n (towerLength n / 12)) <
      (Fintype.card (Fin (towerLength n)) : ℤ) := by
    rw [poleDegree, Fintype.card_fin]
    have hn : 0 < towerLength n := by unfold towerLength; positivity
    omega
  unfold code
  rw [finrank_goppaEvalCode_of_degree_lt hF (placeInjective e) (placeDegree e) _ hdeg]
  have hdim := degree_add_one_sub_genus_le_dim hF (pole n (towerLength n / 12))
  rw [poleDegree, genus_fullField_eq CodeField cardField] at hdim
  have hg : gsGenus 128 n * 127 ≤ towerLength n := by
    have h := gsGenus_le 128 n
    rw [pow_succ] at h
    unfold towerLength
    omega
  omega

theorem distance (w : Symbols (towerLength n)) (hw : w ∈ code e (towerLength n / 4))
    (hne : w ≠ 0) : 3 * towerLength n ≤ 4 * (Function.support w).ncard := by
  classical
  have h := sub_degree_le_hammingNorm_of_mem_goppaEvalCode
    (fullField_isFunctionField CodeField cardField n) (placeInjective e)
    (placeDegree e) (regular e (towerLength n / 4)) hw hne
  rw [Fintype.card_fin, poleDegree, hammingNorm_eq_ncard_support] at h
  omega

/-- Any two ordered bases of the specified evaluation spaces suffice. The ordering
of the splitting tuples must be common to both spaces. -/
theorem good {k l : ℕ} (u : Fin k → Symbols (towerLength n))
    (v : Fin l → Symbols (towerLength n))
    (hu : LinearIndependent CodeField u) (hv : LinearIndependent CodeField v)
    (hU : Submodule.span CodeField (Set.range u) = code e (towerLength n / 12))
    (hV : Submodule.span CodeField (Set.range v) = code e (towerLength n / 4)) :
    CodePair.Good ⟨towerLength n, k, l, u, v⟩ := by
  refine ⟨hu,hv,?_,?_,?_⟩
  · have hr := rate e
    rwa [← hU, finrank_span_eq_card hu, Fintype.card_fin] at hr
  · change Submodule.span CodeField (Set.range u) ^ 3 ≤ Submodule.span CodeField (Set.range v)
    rw [hU,hV]
    exact cube e
  · intro w hw hne
    change w ∈ Submodule.span CodeField (Set.range v) at hw
    rw [hV] at hw
    exact distance e w hw hne

private theorem rows {r : ℕ} (C : Submodule CodeField (Symbols r)) :
    ∃ (k : ℕ) (u : Fin k → Symbols r), LinearIndependent CodeField u ∧
      Submodule.span CodeField (Set.range u) = C := by
  let b := Module.finBasis CodeField C
  refine ⟨_, C.subtype ∘ b, b.linearIndependent.map' C.subtype (Submodule.ker_subtype _), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Existence alone. This result asserts no time bound for computing the ordered bases. -/
theorem existsGood (j : ℕ) : ∃ p : CodePair, p.r = towerLength j ∧ p.Good := by
  obtain ⟨e⟩ := orderingExists j
  obtain ⟨k,u,hu,hU⟩ := rows (code e (towerLength j / 12))
  obtain ⟨l,v,hv,hV⟩ := rows (code e (towerLength j / 4))
  exact ⟨⟨towerLength j, k, l, u, v⟩, rfl, good e u v hu hv hU hV⟩

end SantaClaus.Tower
