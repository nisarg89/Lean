import FairDivision.Topology.AAK.SuspendedJoinPrismSelection

set_option autoImplicit false

noncomputable section

namespace FairDivision.Topology.AAK.CyclicPrismSelection

open Dvoretzky Dvoretzky.Dold
open FairDivision.Topology FairDivision.Topology.NerveConnectivity FairDivision.Topology.AAK
open ZeroFreeBipyramid
open scoped Classical

variable (p N D : ℕ) [Fact p.Prime]

abbrev SourceSpace := Fin N → Multiplicative (ZMod p) → ℝ
abbrev Source := GroupJoin (Multiplicative (ZMod p)) N
abbrev TargetVertex := SuspensionVertex D (ZMod p)
abbrev Target := SuspensionRealization D (ZMod p)

def sourceAct (g : Multiplicative (ZMod p)) (x : Source p N) : Source p N :=
  ⟨joinAct g x.1, joinAct_mem g x.2⟩

def suspensionPermutation (a : ZMod p) : Equiv.Perm (TargetVertex p D) :=
  Equiv.sumCongr (Equiv.refl Bool)
    (Equiv.prodCongr (Equiv.refl (Fin D)) (Equiv.addLeft a))

@[simp] private theorem permutation_apply (a : ZMod p) (v : TargetVertex p D) :
    suspensionPermutation p D a v = suspensionTranslate a v := by
  cases v with
  | inl b => rfl
  | inr v => rcases v with ⟨i, g⟩; rfl

@[simp] private theorem color_permutation (a : ZMod p) (v : TargetVertex p D) :
    suspensionColor (suspensionPermutation p D a v) = suspensionColor v := by
  cases v <;> rfl

private theorem permute_face (a : ZMod p) {S : Finset (TargetVertex p D)}
    (hS : S ∈ suspensionJoinComplex D (ZMod p)) :
    S.image (suspensionPermutation p D a) ∈ suspensionJoinComplex D (ZMod p) := by
  refine ⟨hS.1.image _, ?_, ?_⟩
  · rintro ⟨hn, hs⟩
    have preimage_pole (b : Bool) (hb : pole b ∈ S.image (suspensionPermutation p D a)) :
        pole b ∈ S := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hb
      have hv' : v = pole b := (suspensionPermutation p D a).injective heq
      exact hv' ▸ hv
    exact hS.2.1 ⟨preimage_pole true hn, preimage_pole false hs⟩
  · intro i g h hg hh
    have preimage_base (label : ZMod p)
        (hm : base (i, label) ∈ S.image (suspensionPermutation p D a)) :
        base (i, label - a) ∈ S := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hm
      have hv' : v = base (i, label - a) := (suspensionPermutation p D a).injective
        (by simpa [suspensionPermutation, add_comm] using heq)
      exact hv' ▸ hv
    simpa only [sub_add_cancel] using congrArg (fun z : ZMod p => z + a)
      (hS.2.2 i (g - a) (h - a) (preimage_base g hg) (preimage_base h hh))

def suspensionRelabel (a : ZMod p) : C(Target p D, Target p D) where
  toFun x := ⟨stdSimplex.map (suspensionPermutation p D a) x.1,
    ((suspensionJoinComplex D (ZMod p)).isRelLowerSet_faces (permute_face p D a x.2)).2
      (finiteSimplexSupport_map_subset _ _) (finiteSimplexSupport_nonempty _)⟩
  continuous_toFun := ((stdSimplex.continuous_map _).comp continuous_subtype_val).subtype_mk _

private theorem large_colors_relabel (a : ZMod p) (x : Target p D) :
    largeSuspensionColors (suspensionRelabel p D a x) = largeSuspensionColors x := by
  let perm := suspensionPermutation p D a
  ext color
  simp only [largeSuspensionColors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, hw⟩
    refine ⟨perm.symm v, ?_, ?_⟩
    · have hc := color_permutation p D a (perm.symm v)
      change suspensionColor (perm (perm.symm v)) = _ at hc
      rw [Equiv.apply_symm_apply] at hc
      exact hc.symm.trans hv
    · change _ ≤ (stdSimplex.map perm x.1).1 v at hw
      have he := simplex_map_equiv_apply perm x.1 (perm.symm v)
      rw [Equiv.apply_symm_apply] at he
      exact he ▸ hw
  · rintro ⟨v, hv, hw⟩
    refine ⟨perm v, (color_permutation p D a v).trans hv, ?_⟩
    change _ ≤ (stdSimplex.map perm x.1).1 (perm v)
    rwa [simplex_map_equiv_apply]

theorem vertexSelection_relabel (a : ZMod p) (x : Target p D) :
    suspensionVertexSelection (suspensionRelabel p D a x) =
      suspensionTranslate a (suspensionVertexSelection x) := by
  rw [← permutation_apply p D a (suspensionVertexSelection x)]
  let y := suspensionRelabel p D a x
  have hcolor : selectedSuspensionColor y = selectedSuspensionColor x := by
    simp only [y, selectedSuspensionColor, large_colors_relabel]
  apply suspensionColor_injOn y.2
  · exact (mem_finiteSimplexSupport_iff _ _).2 (suspensionVertexSelection_positive y)
  · apply (mem_finiteSimplexSupport_iff _ _).2
    change 0 < (stdSimplex.map (suspensionPermutation p D a) x.1).1
      (suspensionPermutation p D a (suspensionVertexSelection x))
    rw [simplex_map_equiv_apply]
    exact suspensionVertexSelection_positive x
  · rw [color_permutation, suspensionVertexSelection_color, suspensionVertexSelection_color]
    exact hcolor

def selector (H : C(unitInterval × Source p N, Target p D)) (t : unitInterval)
    (x : SourceSpace p N) : TargetVertex p D :=
  if hx : x ∈ GroupJoin (Multiplicative (ZMod p)) N then
    suspensionVertexSelection (H (t, ⟨x, hx⟩)) else pole false

def PrismFace (f g : SourceSpace p N → TargetVertex p D) (l : List (SourceSpace p N)) : Prop :=
  (l.map f ++ l.map g).toFinset ∈ suspensionJoinComplex D (ZMod p)

def fineChain (r k : ℕ) : Chain (ZMod p) (SourceSpace p N) :=
  (sd ^ r) (cseq (N := N) p k)

private theorem vertex_mem_of_close (x y : Target p D)
    (hclose : ∀ v, |x.1.1 v - y.1.1 v| < 1 / (2 * ((D : ℝ) + 1))) :
    suspensionVertexSelection y ∈ finiteSimplexSupport x.1 := by
  have hlarge := suspensionVertexSelection_spec y
  have h := (abs_lt.mp (hclose (suspensionVertexSelection y))).1
  have hpos : (0 : ℝ) < 1 / (2 * ((D : ℝ) + 1)) := by positivity
  have hsplit : (1 : ℝ) / (D + 1) = 2 * (1 / (2 * ((D : ℝ) + 1))) := by field_simp
  rw [hsplit] at hlarge
  apply (mem_finiteSimplexSupport_iff _ _).2
  linarith

private theorem homotopy_uniform_mesh (H : C(unitInterval × Source p N, Target p D)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s (x y : Source p N),
      dist t s < δ → dist x.1 y.1 < δ →
      ∀ v, |(H (t, x)).1.1 v - (H (s, y)).1.1 v| < 1 / (2 * ((D : ℝ) + 1)) := by
  letI : CompactSpace (Source p N) :=
    isCompact_iff_compactSpace.mp (isCompact_groupJoin (G := Multiplicative (ZMod p)) N)
  have hu : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 hu _ (by positivity :
    (0 : ℝ) < 1 / (2 * ((D : ℝ) + 1)))
  refine ⟨δ, hδ, ?_⟩
  intro t s x y ht hx v
  have hd : dist (t, x) (s, y) < δ := by
    rw [Prod.dist_eq]
    exact max_lt ht hx
  exact lt_of_le_of_lt (dist_le_pi_dist (H (t, x)).1.1 (H (s, y)).1.1 v) (hclose hd)

private theorem prismFace_of_small
    (H : C(unitInterval × Source p N, Target p D)) {δ : ℝ}
    (hclose : ∀ t s (x y : Source p N), dist t s < δ → dist x.1 y.1 < δ →
      ∀ v, |(H (t, x)).1.1 v - (H (s, y)).1.1 v| < 1 / (2 * ((D : ℝ) + 1)))
    (hδ : 0 < δ) (t s : unitInterval) (ht : dist t s < δ)
    (l : List (SourceSpace p N)) (hl : l ≠ [])
    (hJ : ∀ x ∈ l, x ∈ GroupJoin (Multiplicative (ZMod p)) N)
    (hd : ∀ x ∈ l, ∀ y ∈ l, dist x y < δ) :
    PrismFace p N D (selector p N D H t) (selector p N D H s) l := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
  let anchor : Source p N := ⟨x, hJ x hx⟩
  let S := finiteSimplexSupport (H (t, anchor)).1
  have hmem (u : unitInterval) (hu : dist t u < δ) (y : SourceSpace p N) (hy : y ∈ l) :
      selector p N D H u y ∈ S := by
    have hyJ := hJ y hy
    rw [show selector p N D H u y = suspensionVertexSelection (H (u, ⟨y, hyJ⟩)) by
      simp [selector, hyJ]]
    exact vertex_mem_of_close p D (H (t, anchor)) (H (u, ⟨y, hyJ⟩))
      (hclose t u anchor ⟨y, hyJ⟩ hu (hd x hx y hy))
  have hsub : (l.map (selector p N D H t) ++ l.map (selector p N D H s)).toFinset ⊆ S := by
    intro v hv
    simp only [List.mem_toFinset, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact hmem t (by simpa using hδ) y hy
    · exact hmem s ht y hy
  apply ((suspensionJoinComplex D (ZMod p)).isRelLowerSet_faces (H (t, anchor)).2).2 hsub
  refine ⟨selector p N D H t x, ?_⟩
  simp only [List.mem_toFinset, List.mem_append, List.mem_map]
  exact Or.inl ⟨x, hx, rfl⟩

/-- One time grid and one source subdivision work for all chain degrees through `D`.
The source mesh depends on `N`, while the target coordinate bound depends on `D + 1`. -/
theorem exists_fine_prism_selection (hDN : D < N)
    (H : C(unitInterval × Source p N, Target p D))
    (hSouth : ∀ x, H (0, x) = suspensionPole D (ZMod p) false)
    (hNorth : ∀ x, H (1, x) = suspensionPole D (ZMod p) true)
    (heq : ∀ g t x, H (t, sourceAct p N g x) =
      suspensionRelabel p D (-g.toAdd) (H (t, x))) :
    ∃ (K : ℕ) (hK : 0 < K) (r : ℕ)
      (sel : Fin (K + 1) → SourceSpace p N → TargetVertex p D),
      (∀ x ∈ GroupJoin (Multiplicative (ZMod p)) N, sel 0 x = pole false) ∧
      (∀ x ∈ GroupJoin (Multiplicative (ZMod p)) N, sel (Fin.last K) x = pole true) ∧
      (∀ j g x, x ∈ GroupJoin (Multiplicative (ZMod p)) N →
        sel j (joinAct g x) = suspensionTranslate (-g.toAdd) (sel j x)) ∧
      (∀ k ≤ D, ∀ l ∈ (fineChain p N r k).support,
        l.length = k + 1 ∧ (∀ x ∈ l, x ∈ GroupJoin (Multiplicative (ZMod p)) N) ∧
        ∀ j : Fin K, PrismFace p N D (sel j.castSucc) (sel j.succ) l) := by
  obtain ⟨δ, hδpos, hδ⟩ := homotopy_uniform_mesh p N D H
  obtain ⟨K₀, hKδ⟩ := exists_nat_one_div_lt hδpos
  let K := K₀ + 1
  have hK : 0 < K := by omega
  let q : ℝ := (N : ℝ) / (N + 1)
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδpos hq1
  let sel : Fin (K + 1) → SourceSpace p N → TargetVertex p D :=
    fun j => selector p N D H (SuspendedJoinPrismSelection.gridTime K hK j)
  refine ⟨K, hK, r, sel, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [sel, selector, hx, hSouth]
  · intro x hx
    simp [sel, selector, hx, hNorth]
  · intro j g x hx
    have hgx := joinAct_mem g hx
    simp only [sel, selector, dif_pos hx, dif_pos hgx]
    rw [show H (SuspendedJoinPrismSelection.gridTime K hK j, ⟨joinAct g x, hgx⟩) =
      suspensionRelabel p D (-g.toAdd) (H (SuspendedJoinPrismSelection.gridTime K hK j, ⟨x, hx⟩)) from
      heq g (SuspendedJoinPrismSelection.gridTime K hK j) ⟨x, hx⟩]
    exact vertexSelection_relabel p D (-g.toAdd) _
  · intro k hk l hl
    obtain ⟨l₀, hl₀, hl'⟩ := mem_support_map hl
    have hV : VList N k l₀ := cseq_supported p k hl₀
    obtain ⟨hlen, hhull, hdist⟩ := sdIter_support r l₀ 1 hV.dist_le l hl'
    have hlen' := hV.length_eq
    have hk' : k < N := lt_of_le_of_lt hk hDN
    have hJ : ∀ x ∈ l, x ∈ GroupJoin (Multiplicative (ZMod p)) N :=
      fun x hx => hV.hull_subset hk' (hhull x hx)
    have hd : ∀ x ∈ l, ∀ y ∈ l, dist x y < δ := by
      intro x hx y hy
      refine lt_of_le_of_lt (hdist x hx y hy) (lt_of_le_of_lt ?_ hr)
      rw [mul_one, hlen']
      refine pow_le_pow_left₀ (ratio_nonneg (k + 1)) ?_ r
      dsimp [q]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkn : (k : ℝ) + 1 ≤ N := by
        exact_mod_cast (Nat.succ_le_of_lt hk')
      push_cast
      nlinarith
    refine ⟨hlen.trans hlen', hJ, ?_⟩
    intro j
    apply prismFace_of_small p N D H hδ hδpos (SuspendedJoinPrismSelection.gridTime K hK j.castSucc)
      (SuspendedJoinPrismSelection.gridTime K hK j.succ) ?_ l (by have := hlen.trans hlen'; intro hz; simp [hz] at this) hJ hd
    rw [SuspendedJoinPrismSelection.gridTime_step_dist]
    simpa [K, Nat.cast_add, Nat.cast_one] using hKδ

end FairDivision.Topology.AAK.CyclicPrismSelection
