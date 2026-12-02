import FairDivision.Topology.ConstrainedNecklace.Configuration
import FairDivision.Topology.ConstrainedNecklace.Connectivity
import FairDivision.Topology.PreferenceMatching
import FairDivision.Topology.Volovikov.PairedRegularModTwo
import FairDivision.Topology.Volovikov.PairedRegularOddPrime
import FairDivision.Topology.Volovikov.UniversalJoinEquivariantTransfer
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.TietzeExtension

set_option autoImplicit false

/-! Closed-cover matching on the constrained necklace space with normalized length.
This specialization corresponds to the one-measure case of [Jojić, Panina, and Živaljević, *Splitting necklaces, with constraints*](https://arxiv.org/abs/1907.09740),
Theorem 6.14. Closed preference covers match at equal length for prime-power label counts. A continuous
equivariant score version follows by equivariant extension. -/

namespace FairDivision.Topology.ConstrainedNecklace.FavoriteMatching

open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology.NerveConnectivity FairDivision.Topology.Volovikov
open scoped BigOperators

variable {n : ℕ}

private def onSource (perm : Equiv.Perm (Fin n)) (point : source n) : source n :=
  ⟨relabel perm point.val, relabel_mem_source perm point.property⟩

private theorem onSource_trans (first second : Equiv.Perm (Fin n)) (point : source n) :
    onSource second (onSource first point) = onSource (first.trans second) point :=
  Subtype.ext (relabel_trans first second point.val)

private def sourceHomeo (perm : Equiv.Perm (Fin n)) : source n ≃ₜ source n where
  toFun := onSource perm
  invFun := onSource perm.symm
  left_inv point := by rw [onSource_trans, Equiv.self_trans_symm]; exact Subtype.ext (relabel_refl _)
  right_inv point := by rw [onSource_trans, Equiv.symm_trans_self]; exact Subtype.ext (relabel_refl _)
  continuous_toFun := ((continuous_relabel perm).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_relabel perm.symm).comp continuous_subtype_val).subtype_mk _

private theorem isometry_onSource (perm : Equiv.Perm (Fin n)) : Isometry (onSource perm) := by
  apply Isometry.of_dist_eq
  intro left right
  change dist (fun vertex => left.val.val ((vertexPerm perm).symm vertex))
    (fun vertex => right.val.val ((vertexPerm perm).symm vertex)) =
    dist left.val.val right.val.val
  apply le_antisymm
  · rw [dist_pi_le_iff (dist_nonneg)]
    intro vertex
    exact dist_le_pi_dist _ _ _
  · rw [dist_pi_le_iff (dist_nonneg)]
    intro vertex
    simpa only [Equiv.symm_apply_apply] using
      (dist_le_pi_dist (fun index => left.val.val ((vertexPerm perm).symm index))
        (fun index => right.val.val ((vertexPerm perm).symm index)) (vertexPerm perm vertex))

private noncomputable def lengthDefect (point : source n) (label : Fin n) : ℝ :=
  labelMass point.val label - (n : ℝ)⁻¹

private theorem continuous_lengthDefect : Continuous (lengthDefect (n := n)) :=
  continuous_pi fun label =>
    ((continuous_labelMass label).comp continuous_subtype_val).sub continuous_const

private theorem compactWeights (n : ℕ) : CompactSpace (Weights n) := by
  apply isCompact_iff_compactSpace.mp
  let simplex : Set (Vertex n → ℝ) := {weight | (∀ vertex, 0 ≤ weight vertex) ∧ ∑ vertex, weight vertex = 1}
  change IsCompact simplex
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : Vertex n → ℝ) 1) isCompact_Icc
  · rw [show simplex = (⋂ vertex, {weight : Vertex n → ℝ | 0 ≤ weight vertex}) ∩
        {weight | ∑ vertex, weight vertex = 1} by ext; simp [simplex]]
    exact (isClosed_iInter fun vertex => isClosed_le continuous_const (continuous_apply vertex)).inter
      (isClosed_eq (continuous_finsetSum _ fun vertex _ => continuous_apply vertex) continuous_const)
  · intro weight hWeight
    change (∀ vertex, 0 ≤ weight vertex) ∧ ∑ vertex, weight vertex = 1 at hWeight
    refine ⟨hWeight.1, fun vertex => ?_⟩
    exact (Finset.single_le_sum (fun other _ => hWeight.1 other)
      (Finset.mem_univ vertex)).trans_eq hWeight.2

private theorem closedCoverMatching_of_pairedZero
    (hPair : FairDivision.Topology.PreferenceMatching.PairedZero Set.univ (lengthDefect (n := n)) onSource) :
    ClosedCoverMatching n := by
  intro cover hClosed hCover hEquiv
  let _ : CompactSpace (Weights n) := compactWeights n
  let _ : CompactSpace (source n) :=
    isCompact_iff_compactSpace.mp (isClosed_source n).isCompact
  have hImage (perm : Equiv.Perm (Fin n)) (agent label : Fin n) :
      onSource perm '' cover agent label = cover agent (perm label) := by
    ext point
    constructor
    · rintro ⟨old, hOld, rfl⟩
      exact (hEquiv perm agent label old).mpr hOld
    · intro hPoint
      obtain ⟨old, rfl⟩ := (sourceHomeo perm).surjective point
      exact ⟨old, (hEquiv perm agent label old).mp hPoint, rfl⟩
  obtain ⟨point, _, hLength, perm, hMatch⟩ :=
    FairDivision.Topology.PreferenceMatching.exists_favorite_matching_of_pairedZero isCompact_univ
      continuous_lengthDefect isometry_onSource hPair cover hClosed
      (fun point _ agent => hCover agent point) hImage
  exact ⟨point, perm, fun label => sub_eq_zero.mp (congrFun hLength label), hMatch⟩

private theorem sum_lengthDefect (hn : 0 < n) (point : source n) :
    ∑ label, lengthDefect point label = 0 := by
  have hTotal : ∑ label, labelMass point.val label = 1 := by
    simpa only [labelMass, Fintype.sum_prod_type] using point.val.property.2
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [lengthDefect, Finset.sum_sub_distrib, hTotal, hnReal]

private theorem sum_columnDefect (weight : Matrix (Fin n) (Fin n) ℝ)
    (hRow : ∀ agent, ∑ label, weight agent label = 1) :
    ∑ label, ((∑ agent, weight agent label) - 1) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp [hRow]

private theorem pairedZero_primePower {p r : ℕ} [Fact p.Prime] (hr : 0 < r)
    (hConn : NullConnectedSpace (2 * p ^ r - 3) (source (p ^ r))) :
    FairDivision.Topology.PreferenceMatching.PairedZero Set.univ (lengthDefect (n := p ^ r)) onSource := by
  classical
  let G := Fin r → ZMod p
  let N := p ^ r
  have hn : 2 ≤ N := by
    calc
      2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hr
  let labels : G ≃ Fin N := Fintype.equivFinOfCardEq (by simp [G, N])
  let perm (shift : G) : Equiv.Perm (Fin N) :=
    labels.symm.trans ((Equiv.addLeft shift).trans labels)
  have hPerm (shift label : G) : perm shift (labels label) = labels (shift + label) := by
    change labels (shift + labels.symm (labels label)) = labels (shift + label)
    rw [Equiv.symm_apply_apply]
  let action (shift : G) : source N ≃ₜ source N := sourceHomeo (perm shift)
  have hAction : IsContinuousAddAction action := by
    constructor
    · intro point
      have hZero : perm 0 = Equiv.refl (Fin N) := by
        ext label
        obtain ⟨old, rfl⟩ := labels.surjective label
        rw [hPerm, zero_add, Equiv.refl_apply]
      change onSource (perm 0) point = point
      rw [hZero]
      exact Subtype.ext (relabel_refl _)
    · intro first second point
      change onSource (perm (first + second)) point =
        onSource (perm first) (onSource (perm second) point)
      rw [onSource_trans]
      congr 1
      ext label
      obtain ⟨old, rfl⟩ := labels.surjective label
      simp only [Equiv.trans_apply, hPerm, add_assoc]
  obtain ⟨transfer, hTransfer⟩ := exists_equivariant_universalJoinMap
    (m := 2 * N - 1) (k := 2 * N - 3) (by omega) hConn action hAction
  intro weight hContinuous _ hRow hWeight
  let test (point : source N) (block : Fin 2) (label : Fin N) : ℝ :=
    if block = 0 then lengthDefect point label else (∑ agent, weight point agent label) - 1
  have hTestContinuous (block : Fin 2) (label : Fin N) :
      Continuous (fun point => test point block label) := by
    by_cases hBlock : block = 0
    · simp only [test, ite_eq_left hBlock]
      exact (continuous_apply label).comp continuous_lengthDefect
    · simp only [test, ite_eq_right hBlock]
      exact (continuous_finsetSum _ fun agent _ =>
        continuousOn_univ.mp (hContinuous agent label)).sub continuous_const
  have hTestSum (point : source N) (block : Fin 2) : ∑ label, test point block label = 0 := by
    by_cases hBlock : block = 0
    · simpa only [test, ite_eq_left hBlock] using sum_lengthDefect (by omega) point
    · simpa only [test, ite_eq_right hBlock] using
        sum_columnDefect (weight point) (hRow point (Set.mem_univ point))
  have hTestAction (shift : G) (point : source N) (block : Fin 2) (label : Fin N) :
      test (action shift point) block (perm shift label) = test point block label := by
    by_cases hBlock : block = 0
    · simp only [test, ite_eq_left hBlock, lengthDefect]
      change labelMass (relabel (perm shift) point.val) (perm shift label) - (N : ℝ)⁻¹ = _
      rw [labelMass_relabel]
    · simp only [test, ite_eq_right hBlock]
      change (∑ agent, weight (onSource (perm shift) point) agent (perm shift label)) - 1 = _
      simp only [hWeight]
  let map : C(simplicialRealization (universalJoinComplex (2 * N - 1) G), Fin 2 → G → ℝ) :=
    ⟨fun point block label => test (transfer point) block (labels label),
      continuous_pi fun block => continuous_pi fun label =>
        (hTestContinuous block (labels label)).comp transfer.continuous⟩
  have hCenter (point : simplicialRealization (universalJoinComplex (2 * N - 1) G))
      (block : Fin 2) : ∑ label, map point block label = 0 :=
    (labels.sum_comp (test (transfer point) block)).trans (hTestSum _ _)
  have hEquiv (shift : G) (point : simplicialRealization (universalJoinComplex (2 * N - 1) G))
      (block : Fin 2) (label : G) :
      map (translateJoinRealization shift point) block label = map point block (label - shift) := by
    have hTransport : transfer (translateJoinRealization shift point) = action shift (transfer point) :=
      hTransfer shift point
    have hLabel : perm shift (labels (label - shift)) = labels label := by
      rw [hPerm, add_comm shift, sub_add_cancel]
    change test (transfer (translateJoinRealization shift point)) block (labels label) = _
    rw [hTransport, ← hLabel]
    exact hTestAction shift (transfer point) block (labels (label - shift))
  have hZero : ∃ point, map point = 0 := by
    by_cases hp : p = 2
    · subst p
      exact FairDivision.Topology.Volovikov.PairedRegularModTwo.exists_joint_zero_modTwo
        hr map hCenter hEquiv
    · exact FairDivision.Topology.Volovikov.PairedRegularOddPrime.exists_joint_zero_oddPrime
        hp hr map hCenter hEquiv
  obtain ⟨point, hPoint⟩ := hZero
  have hAt (block : Fin 2) (label : Fin N) : test (transfer point) block label = 0 := by
    obtain ⟨old, rfl⟩ := labels.surjective label
    exact congrFun (congrFun hPoint block) old
  refine ⟨transfer point, Set.mem_univ _, funext fun label => ?_, fun label => ?_⟩
  · change lengthDefect (transfer point) label = 0
    simpa only [test, ite_eq_left rfl] using hAt 0 label
  · simpa only [test, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using hAt 1 label

/-- Equivariant closed favorite covers on the constrained source admit a balanced matching. -/
theorem closedCoverMatching_primePower {p r : ℕ} [Fact p.Prime] (hr : 0 < r) :
    ClosedCoverMatching (p ^ r) := by
  have hn : 2 ≤ p ^ r := calc
    2 ≤ p := (Fact.out : p.Prime).two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ r := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hr
  exact closedCoverMatching_of_pairedZero (pairedZero_primePower hr
    (FairDivision.Topology.ConstrainedNecklace.Connectivity.source_nullConnected hn))

private def onSlice (perm : Equiv.Perm (Fin n)) (point : slice n) : slice n :=
  ⟨relabel perm point.val, relabel_mem_slice perm point.property⟩

private theorem exists_equivariant_score_extension
    (score : C(slice n, Fin n → ℝ))
    (hScore : ∀ perm point label, score (onSlice perm point) (perm label) = score point label) :
    ∃ extScore : C(Weights n, Fin n → ℝ),
      (∀ point : slice n, extScore point.val = score point) ∧
      ∀ perm point label, extScore (relabel perm point) (perm label) = extScore point label := by
  classical
  obtain ⟨extension, hExtension⟩ := score.exists_restrict_eq (isClosed_slice n)
  have hRestrict (point : slice n) : extension point.val = score point :=
    DFunLike.congr_fun hExtension point
  let factor : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hFactor : factor ≠ 0 := by
    change (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
  let avg (point : Weights n) (label : Fin n) : ℝ :=
    (∑ perm : Equiv.Perm (Fin n), extension (relabel perm point) (perm label)) / factor
  refine ⟨⟨avg, continuous_pi fun label => ?_⟩, ?_, ?_⟩
  · exact (continuous_finsetSum _ fun perm _ =>
      ((continuous_apply (perm label)).comp extension.continuous).comp
        (continuous_relabel perm)).div_const factor
  · intro point
    funext label
    change avg point.val label = score point label
    have hTerm (perm : Equiv.Perm (Fin n)) :
        extension (relabel perm point.val) (perm label) = score point label :=
      (congrFun (hRestrict (onSlice perm point)) (perm label)).trans (hScore perm point label)
    simp only [avg, hTerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hFactor
  · intro perm point label
    change avg (relabel perm point) (perm label) = avg point label
    unfold avg
    congr 1
    let term (move : Equiv.Perm (Fin n)) := extension (relabel move point) (move label)
    calc
      _ = ∑ move, term ((Equiv.mulRight perm) move) := by
        apply Finset.sum_congr rfl
        intro move _
        rw [relabel_trans]
        rfl
      _ = _ := Equiv.sum_comp (Equiv.mulRight perm) term

private theorem exists_favorite_of_closedCoverMatching (hn : 0 < n)
    (hMatch : ClosedCoverMatching n) (score : Fin n → C(slice n, Fin n → ℝ))
    (hScore : ∀ agent perm point label,
      score agent (onSlice perm point) (perm label) = score agent point label) :
    ∃ (point : slice n) (assignment : Equiv.Perm (Fin n)),
      ∀ agent label, score agent point label ≤ score agent point (assignment agent) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose extension hRestrict hAction using
    fun agent => exists_equivariant_score_extension (score agent) (hScore agent)
  let cover (agent label : Fin n) : Set (source n) :=
    {point | ∀ other, extension agent point.val other ≤ extension agent point.val label}
  have hClosed (agent label : Fin n) : IsClosed (cover agent label) := by
    rw [show cover agent label = ⋂ other : Fin n,
      {point : source n | extension agent point.val other ≤ extension agent point.val label} by
        ext point
        simp [cover]]
    exact isClosed_iInter fun other => isClosed_le
      (((continuous_apply other).comp (extension agent).continuous).comp continuous_subtype_val)
      (((continuous_apply label).comp (extension agent).continuous).comp continuous_subtype_val)
  have hCover (agent : Fin n) (point : source n) : ∃ label, point ∈ cover agent label := by
    obtain ⟨label, _, hMax⟩ := Finset.exists_max_image Finset.univ
      (extension agent point.val) Finset.univ_nonempty
    exact ⟨label, fun other => hMax other (Finset.mem_univ other)⟩
  have hEquiv (perm : Equiv.Perm (Fin n)) (agent label : Fin n) (point : source n) :
      onSource perm point ∈ cover agent (perm label) ↔ point ∈ cover agent label := by
    change (∀ other, extension agent (relabel perm point.val) other ≤
      extension agent (relabel perm point.val) (perm label)) ↔ _
    rw [hAction]
    constructor
    · intro h other
      simpa only [hAction] using h (perm other)
    · intro h other
      obtain ⟨old, rfl⟩ := perm.surjective other
      simpa only [hAction] using h old
  obtain ⟨point, assignment, hLength, hFavorite⟩ := hMatch cover hClosed hCover hEquiv
  let balanced : slice n := ⟨point.val, point.property, hLength⟩
  refine ⟨balanced, assignment, fun agent label => ?_⟩
  have hAt : extension agent point.val label ≤ extension agent point.val (assignment agent) :=
    hFavorite agent label
  change extension agent balanced.val label ≤ extension agent balanced.val (assignment agent) at hAt
  simpa only [hRestrict] using hAt

/-- Continuous equivariant scores on the balanced slice admit a bijection of favorites. -/
theorem exists_favorite_matching_primePower {p r : ℕ} [Fact p.Prime] (hr : 0 < r)
    (score : Fin (p ^ r) → C(slice (p ^ r), Fin (p ^ r) → ℝ))
    (hScore : ∀ agent (perm : Equiv.Perm (Fin (p ^ r))) (point : slice (p ^ r)) label,
      score agent ⟨relabel perm point.val, relabel_mem_slice perm point.property⟩ (perm label) =
        score agent point label) :
    ∃ (point : slice (p ^ r)) (assignment : Equiv.Perm (Fin (p ^ r))),
      ∀ agent label, score agent point label ≤ score agent point (assignment agent) :=
  exists_favorite_of_closedCoverMatching (pow_pos (Fact.out : p.Prime).pos _)
    (closedCoverMatching_primePower hr) score hScore


end FairDivision.Topology.ConstrainedNecklace.FavoriteMatching
