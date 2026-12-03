import CutEvalTradeoff.Upper.CopiesReplay
import FairDivision.Cake.Algorithms.MeasurableCopies
import FairDivision.Cake.Geometry.FiniteSorting

/-! Fixed-tape controller transport through the repeated-copies geometry. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper.MeasurableCopies

open FairDivision.Cake MeasureTheory Set
open FairDivision.Cake.MeasurableCopies

/-- Compare one fixed tape on a hungry virtual profile with the physical
oracle, preserving every count independently of that tape. -/
theorem burntTree_spec {n : ℕ} (hn : 2 ≤ n) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (tree : IntervalProgram n (Division n))
    (ht : PrefixTrace (CopiesReplay.virtualProfile hn profile) []
      (tree.run (CopiesReplay.virtualOracle hn profile oracle) []).2)
    (hc : (tree.run (CopiesReplay.virtualOracle hn profile oracle) []).1.Complete)
    (hp : ApproxProportional 0 (tree.run (CopiesReplay.virtualOracle hn profile oracle) []).1
      .cake (CopiesReplay.virtualProfile hn profile))
    (hd : (tree.run (CopiesReplay.virtualOracle hn profile oracle) []).1.Connected)
    (hend : EndpointsFromCuts (fun x => BoundaryKnown
      (tree.run (CopiesReplay.virtualOracle hn profile oracle) []).2 x)
      (tree.run (CopiesReplay.virtualOracle hn profile oracle) []).1) :
    let virtual := tree.run (CopiesReplay.virtualOracle hn profile oracle) []
    let r := (burntTree tree).run oracle []
    PrefixTrace profile [] r.2 ∧ r.1.Complete ∧ ApproxProportional 0 r.1 .burntCake profile ∧
      r.1.Connected ∧ EndpointsFromCuts (fun x => BoundaryKnown r.2 x) r.1 ∧
      AddedCuts [] r.2 = AddedCuts [] virtual.2 ∧ AddedEvals [] r.2 = AddedEvals [] virtual.2 := by
  let virtual := CopiesReplay.virtualProfile hn profile
  let vOracle := CopiesReplay.virtualOracle hn profile oracle
  let vResult := tree.run vOracle []
  let pResult := (CopiesReplay.transferTree (n-1) tree).run oracle []
  obtain ⟨hEq, _, htrace, hknown, hC, hE⟩ :=
    CopiesReplay.transferTree_spec hn profile oracle ho tree [] (by
      intro x hx
      rcases hx with rfl | rfl | ⟨e,he,_⟩
      · exact Or.inl (Subtype.ext (by simp [Copies.projectPoint]))
      · exact Or.inl (Subtype.ext (by simp [Copies.projectPoint]))
      · cases he) ht
  change pResult.1 = vResult.1 at hEq
  have hp' : ∀ i : Agent n,
      1/(n : ℝ) ≤ ((Copies.repeatedValuation (profile i) (n-1) (by omega)).toCakeMeasure).measure.real
        (vResult.1.piece i) := by
    simpa [ApproxProportional,virtual,CopiesReplay.virtualProfile,cakeProfile] using hp
  have hpositive : ConnectedGeometry.positiveCount vResult.1 = n := by
    have hall (i : Agent n) :
        ConnectedGeometry.hullLeft vResult.1 i < ConnectedGeometry.hullRight vResult.1 i := by
      by_contra! hi
      have hv := hp' i
      rw [Measure.real, ConnectedGeometry.null_of_not_positive vResult.1 _ (not_lt.mpr hi),
        ENNReal.toReal_zero] at hv
      have hpos : 0 < 1/(n : ℝ) := by positivity
      exact hpos.not_ge hv
    let e : ConnectedGeometry.PositiveAgent vResult.1 ≃ Agent n :=
      ⟨Subtype.val, fun i => ⟨i,hall i⟩, fun _ => rfl, fun _ => rfl⟩
    simpa [ConnectedGeometry.positiveCount] using Fintype.card_congr e
  obtain ⟨hc', hd', hp', hpEnd⟩ := Copies.transferDivision_spec hn profile vResult.1 hc hd hp'
  have known (x : Point) (hx : x = 0 ∨ x = 1 ∨
      ∃ t ∈ DivisionGeometry.endpoints vResult.1, x = Copies.projectPoint (n-1) t) :
      BoundaryKnown pResult.2 x := by
    rcases hx with h | h | ⟨t,ht,hx⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    have ht' : BoundaryKnown vResult.2 t := by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
      rcases Finset.mem_insert.mp hj with hj | hj
      · rw [hj]
        rcases (hend j).1 with he | he | he
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
        · exact he
      · rw [Finset.mem_singleton.mp hj]
        rcases (hend j).2 with he | he | he
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
        · exact he
    exact hx.symm ▸ hknown t ht'
  have hrun : (burntTree tree).run oracle [] = (Copies.transferDivision vResult.1,pResult.2) := by
    simp only [burntTree, IntervalProgram.run_bind, IntervalProgram.run]
    change (output pResult.1,pResult.2) = _
    rw [hEq,output_eq vResult.1 hc hd hpositive]
  dsimp only
  rw [hrun]
  refine ⟨htrace,hc',by simpa [ApproxProportional, cakeProfile] using hp',hd',?_,hC,hE⟩
  intro j
  exact ⟨Or.inr (Or.inr (known _ (hpEnd j).1)), Or.inr (Or.inr (known _ (hpEnd j).2))⟩

end CutEvalTradeoff.Upper.MeasurableCopies
