import SantaClaus.Algorithm.Submodular.Forest
import SantaClaus.Algorithm.Submodular.Relaxation

/-! Unit witness flows satisfy all cuts simultaneously with supporting budgets. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def witnessBudget {s : SMExchangeInput} (F : ViableForest s) (u : History s) (g : Good s) : ℚ :=
  match u.head? with
  | none => 0
  | some i => (s.valuation i).supportWeights (trailFirstGoods (F.paths u) i).toList g

private def witnessFlow {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (F : ViableForest s) : SMFlow s where
  flow u :=
    let q := ExchangeTree.plan w S u
    ⟨q.mass, q.first, q.more, q.empty, q.stop⟩
  budget := witnessBudget F

private theorem witnessFlow_structure {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) (F : ViableForest s) {u : FlowHistory s}
    (hu : u.length ≤ s.projection.h) : localStructure u ((witnessFlow w S F).flow u) := by
  have h := (ExchangeTree.plan_valid w S hr).localFlow u hu
  refine ⟨h.mass, ?_, ?_, h.empty,h.endAt,h.balance,h.source,h.bottom⟩
  · intro i g
    exact ⟨(h.initial i g).1, fun hi =>
      (h.initial i g).2 (fun ha => hi (witnessProjection_legal s a u i g ha))⟩
  · intro i g
    exact ⟨(h.big i g).1, fun hb =>
      (h.big i g).2 ((witnessProjection_le s a i g).trans_lt hb)⟩

private theorem witnessStartsAt {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    {u : History s} (hu : u ≠ []) (i : Agent s) (g : Good s) :
    ExchangeTree.startsAt w S u i g ↔
      u.head? = some i ∧ g ∈ ExchangeTree.keep w (s.projection.h-u.length) i := by
  unfold ExchangeTree.startsAt
  split
  · contradiction
  · rfl

private theorem witnessFlow_first {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (F : ViableForest s) {u : History s} {i : Agent s} (hi : u.head? = some i) (g : Good s) :
    firstFlow (witnessFlow w S F) u g =
      ExchangeTree.mark (ExchangeTree.live w S u ∧ g ∈ ExchangeTree.keep w (s.projection.h-u.length) i) := by
  have hu : u ≠ [] := by rintro rfl; simp at hi
  change (∑ j : Agent s, ExchangeTree.mark (ExchangeTree.live w S u ∧ ExchangeTree.startsAt w S u j g)) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [witnessStartsAt w S hu, hi]
  · intro j _ hj
    simp [witnessStartsAt w S hu, hi, hj.symm, ExchangeTree.mark]

private theorem witnessKeep_small {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) {u : History s} {i : Agent s} (hi : u.head? = some i)
    {g : Good s} (hg : g ∈ ExchangeTree.keep w (s.projection.h-u.length) i) : g ∈ s.small i := by
  have hu : u ≠ [] := by rintro rfl; simp at hi
  have hstart := (witnessStartsAt w S hu i g).mpr ⟨hi,hg⟩
  have hl := witnessProjection_legal s a u i g (ExchangeTree.starts_valid w S hr hstart).1
  rw [ExchangeTree.legal, ite_eq_right hu] at hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl.2⟩

private theorem witnessBudget_nonneg {s : SMExchangeInput} (F : ViableForest s)
    (u : History s) (g : Good s) : 0 ≤ witnessBudget F u g := by
  cases u with
  | nil => exact le_rfl
  | cons i u => exact SMValuation.supportWeights_nonneg _ _ _

private theorem witnessBudget_offNodes {s : SMExchangeInput} (F : ViableForest s)
    {u : History s} (hu : u ∉ F.nodes) (g : Good s) : witnessBudget F u g = 0 := by
  cases u with
  | nil => rfl
  | cons i u =>
    simp [witnessBudget, F.empty_outside _ hu, trailFirstGoods, SMValuation.supportWeights]

private theorem witnessBudget_onNode {s : SMExchangeInput} (F : ViableForest s)
    {u : History s} {i : Agent s} (hi : u.head? = some i) {K : Finset (Good s)}
    (hK : trailFirstGoods (F.paths u) i = K) (g : Good s) :
    witnessBudget F u g = (s.valuation i).supportWeights K.toList g := by
  simp only [witnessBudget, hi, hK]

private theorem support_sum_univ {m : ℕ} (f : SMValuation m) (K : Finset (Fin m)) :
    (∑ g, f.supportWeights K.toList g) = f K := by
  have he := f.sum_supportWeights_eq K.toList K.nodup_toList
  rw [Finset.toList_toFinset] at he
  refine (Finset.sum_subset (Finset.subset_univ K) (fun g _ hg => ?_)).symm.trans he
  simp [SMValuation.supportWeights, Finset.mem_toList, hg]

private theorem witnessFlow_explicit {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) (F : ViableForest s)
    (hNodes : ∀ u, u ∈ F.nodes ↔
      u.length ≤ s.projection.h ∧ u ≠ [] ∧ ExchangeTree.live w S u)
    (hGoods : ∀ u ∈ F.nodes, ∀ i, u.head? = some i →
      trailFirstGoods (F.paths u) i = ExchangeTree.keep w (s.projection.h-u.length) i) :
    Explicit (witnessFlow w S F) := by
  have h := ExchangeTree.plan_valid w S hr
  refine ⟨h.root, fun u hu => witnessFlow_structure w S hr F hu, h.child, h.goods, h.total, ?_, ?_, ?_⟩
  · intro u hu g
    refine ⟨witnessBudget_nonneg F u g,?_⟩
    have hy : 0 ≤ firstFlow (witnessFlow w S F) u g :=
      Finset.sum_nonneg (fun j _ => ((witnessFlow_structure w S hr F hu).2.1 j g).1)
    have hd : 0 ≤ s.delta := by unfold SMExchangeInput.delta; positivity
    change witnessBudget F u g ≤ _
    by_cases hmem : u ∈ F.nodes
    · obtain ⟨_,hn,hl⟩ := (hNodes u).mp hmem
      cases u with
      | nil => exact (hn rfl).elim
      | cons i u =>
        have hi : (i :: u).head? = some i := rfl
        let K := ExchangeTree.keep w (s.projection.h-(i :: u).length) i
        rw [witnessBudget_onNode F hi (hGoods _ hmem i hi)]
        by_cases hg : g ∈ K
        · have hfirst : firstFlow (witnessFlow w S F) (i :: u) g = 1 := by
            rw [witnessFlow_first w S F hi, ExchangeTree.mark, ite_eq_left ⟨hl,hg⟩]
          rw [hfirst,mul_one]
          have hsmall := (Finset.mem_filter.mp (witnessKeep_small w S hr hi hg)).2.2
          exact (SMValuation.supportWeights_le_singleton _ _ g).trans
            ((s.singleton i g).symm.le.trans hsmall.le)
        · have hzero : (s.valuation i).supportWeights K.toList g = 0 := by
            simp [SMValuation.supportWeights, Finset.mem_toList, hg]
          change (s.valuation i).supportWeights K.toList g ≤ _
          rw [hzero]
          exact mul_nonneg hd hy
    · rw [witnessBudget_offNodes F hmem]
      exact mul_nonneg hd hy
  · intro u hu
    by_cases hmem : u ∈ F.nodes
    · obtain ⟨_,hn,hl⟩ := (hNodes u).mp hmem
      cases u with
      | nil => exact (hn rfl).elim
      | cons i u =>
        have hi : (i :: u).head? = some i := rfl
        let K := ExchangeTree.keep w (s.projection.h-(i :: u).length) i
        change (∑ g, witnessBudget F (i :: u) g) ≤ ExchangeTree.mark (ExchangeTree.live w S (i :: u))
        simp_rw [witnessBudget_onNode F hi (hGoods _ hmem i hi)]
        rw [support_sum_univ, ExchangeTree.mark, ite_eq_left hl]
        change min 1 _ ≤ 1
        exact min_le_left _ _
    · change (∑ g, witnessBudget F u g) ≤ _
      simp_rw [witnessBudget_offNodes F hmem, Finset.sum_const_zero]
      exact (h.localFlow u hu).mass
  · intro g
    rfl

private theorem witnessFlow_cut {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) (F : ViableForest s)
    (hNodes : ∀ u, u ∈ F.nodes ↔
      u.length ≤ s.projection.h ∧ u ≠ [] ∧ ExchangeTree.live w S u)
    (hGoods : ∀ u ∈ F.nodes, ∀ i, u.head? = some i →
      trailFirstGoods (F.paths u) i = ExchangeTree.keep w (s.projection.h-u.length) i)
    (he : Explicit (witnessFlow w S F)) (hm : 0 < s.projection.I.m) (k : CutId s) :
    Cut (witnessFlow w S F) k := by
  let u := k.node.val
  let i := k.agent
  let J := k.marginalGoods
  let B := k.setOfGoods
  let f := s.valuation i
  let m := s.projection.I.m
  let t := witnessFlow w S F
  let K := ExchangeTree.keep w (s.projection.h-u.length) i
  have hu : u.length ≤ s.projection.h := k.node.property
  have hi : u.head? = some i := k.label
  have hn : u ≠ [] := by
    intro hnil
    rw [hnil] at hi
    simp at hi
  have hy (g : Good s) : 0 ≤ firstFlow t u g :=
    Finset.sum_nonneg (fun j _ => ((he.localFlow u hu).2.1 j g).1)
  have hmarg (g : Good s) : 0 ≤ up m (f.marginal B g) :=
    (f.marginal_nonneg B g).trans (up_bounds hm _).1
  change (t.flow u).mass / 2 ≤
    (t.flow u).mass * up m (f B) + (∑ g ∈ J, firstFlow t u g * up m (f.marginal B g)) +
      ∑ g ∈ s.small i \ J, t.budget u g
  by_cases hmem : u ∈ F.nodes
  · have hl := ((hNodes u).mp hmem).2.2
    have hx : (t.flow u).mass = 1 := by
      change ExchangeTree.mark (ExchangeTree.live w S u) = 1
      rw [ExchangeTree.mark, ite_eq_left hl]
    have hbudget (g : Good s) : t.budget u g = f.supportWeights K.toList g :=
      witnessBudget_onNode F hi (hGoods _ hmem i hi) g
    have hvalue : (1 / 2 : ℚ) ≤ f K := by
      have hv := F.valuable u hmem i hi
      change (1 / 2 : ℚ) ≤ f (trailFirstGoods (F.paths u) i) at hv
      rw [hGoods _ hmem i hi] at hv
      exact hv
    have hsum := f.sum_supportWeights_eq K.toList K.nodup_toList
    rw [Finset.toList_toFinset] at hsum
    have hsplit : (∑ g ∈ K ∩ J, f.supportWeights K.toList g) +
        (∑ g ∈ K \ J, f.supportWeights K.toList g) = f K := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter K J),
        Finset.sdiff_union_inter]
      exact hsum
    have hJ : (∑ g ∈ K ∩ J, f.supportWeights K.toList g) ≤
        up m (f B) + ∑ g ∈ J, firstFlow t u g * up m (f.marginal B g) := by
      refine (f.sum_supportWeights_le K.toList K.nodup_toList (K ∩ J)).trans ?_
      refine (f.le_marginal_extension B (K ∩ J)).trans ?_
      apply add_le_add (up_bounds hm _).1
      refine (Finset.sum_le_sum (fun g hg => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun g _ _ => mul_nonneg (hy g) (hmarg g)))
      have hfirst : firstFlow t u g = 1 := by
        rw [witnessFlow_first w S F hi, ExchangeTree.mark,
          ite_eq_left ⟨hl, (Finset.mem_inter.mp hg).1⟩]
      rw [hfirst,one_mul]
      exact (up_bounds hm _).1
    have hrest : (∑ g ∈ K \ J, f.supportWeights K.toList g) ≤
        ∑ g ∈ s.small i \ J, t.budget u g := by
      simp_rw [← hbudget]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun g _ _ => witnessBudget_nonneg F u g)
      intro g hg
      obtain ⟨hg,hj⟩ := Finset.mem_sdiff.mp hg
      exact Finset.mem_sdiff.mpr ⟨witnessKeep_small w S hr hi hg,hj⟩
    rw [hx,one_mul]
    exact (hvalue.trans_eq hsplit.symm).trans (add_le_add hJ hrest)
  · have hx : (t.flow u).mass = 0 := by
      change ExchangeTree.mark (ExchangeTree.live w S u) = 0
      rw [ExchangeTree.mark, ite_eq_right]
      intro h
      exact hmem ((hNodes u).mpr ⟨hu,hn,h⟩)
    rw [hx,zero_div,zero_mul,zero_add]
    exact add_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg (hy g) (hmarg g))
      (Finset.sum_nonneg fun g _ => witnessBudget_nonneg F u g)

-- uses: supportedForest ExchangeTree.plan_valid witnessProjection_legal
theorem treeFeasible (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (hscore : s.target ≤ smScore s.rawInstance a) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots (supportedWitness s a hscore) S) (hm : 0 < s.projection.I.m) :
    ∃ (F : ViableForest s) (t : SMFlow s),
      (∀ u g, t.budget u g = witnessBudget F u g) ∧ Feasible t := by
  obtain ⟨F,hNodes,hGoods⟩ := supportedForest s a hscore S hr
  let w := supportedWitness s a hscore
  have he := witnessFlow_explicit w S hr F hNodes hGoods
  exact ⟨F,witnessFlow w S F,fun _ _ => rfl,he,
    fun k => witnessFlow_cut w S hr F hNodes hGoods he hm k⟩

-- uses: smOpt_attained ExchangeTree.roots witnessProjection_fails treeFeasible
theorem feasible (s : SMExchangeInput) (ht : s.target ≤ smOpt s.rawInstance)
    (hm : 0 < s.projection.I.m) (hfail : s.augmentationFails) :
    ∃ t : SMFlow s, Feasible t := by
  obtain ⟨a,ha⟩ := smOpt_attained s.rawInstance
  have hscore : s.target ≤ smScore s.rawInstance a := by rwa [ha]
  let w := supportedWitness s a hscore
  obtain ⟨S,hsubset,hsize,hexits⟩ :=
    ExchangeTree.roots w (witnessProjection_fails s a hfail)
  obtain ⟨_,t,_,he⟩ := treeFeasible s a hscore S ⟨hsubset,hsize,hexits⟩ hm
  exact ⟨t,he⟩

end SantaClaus.Submodular
