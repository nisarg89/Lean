import CutEvalTradeoff.Upper.IntervalProgramReplay
import FairDivision.Cake.Algorithms.CopiesReplay

/-! Coupled raw replay for the deterministic repeated-copies reduction. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper.CopiesReplay

open FairDivision.Cake
open FairDivision.Cake.CopiesReplay
open Set MeasureTheory

def RawCakeCorrect {n : ℕ} (tree : IntervalProgram n (Division n)) (C E : ℝ) : Prop :=
  ∀ (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n)),
    oracle.Valid profile →
    let out := tree.run oracle []
    PrefixTrace profile [] out.2 ∧
      out.1.Complete ∧ ApproxProportional 0 out.1 .cake profile ∧ out.1.Connected ∧
      (∀ j : Fin out.1.1, BoundaryKnown out.2 (out.1.2 j).2.1 ∧
        BoundaryKnown out.2 (out.1.2 j).2.2.1) ∧
      (AddedCuts [] out.2 : ℝ) ≤ C ∧ (AddedEvals [] out.2 : ℝ) ≤ E

theorem cakeUpper {n : ℕ} {tree : IntervalProgram n (Division n)} {C E : ℝ}
    (hcorrect : RawCakeCorrect tree C E) :
    DetUpper (n := n) (fun _ => True) .cake 0 true C E := by
  apply IntervalProgram.detUpper_of_spec tree
  intro profile _ policy legal
  obtain ⟨ht, hc, hp, hd, hend, hcut, heval⟩ := hcorrect profile (detOracle profile policy)
    (detOracle_valid profile policy legal)
  exact ⟨ht, hc, hp, fun _ => hd, hend, hcut, heval⟩

theorem burntUpper {n : ℕ} (hn : 2 ≤ n) {tree : IntervalProgram n (Division n)} {C E : ℝ}
    (hcorrect : RawCakeCorrect tree C E) :
    DetUpper (n := n) (fun _ => True) .burntCake 0 true C E := by
  let transferred := (transferTree (n-1) tree).bind fun D => .done (Copies.transferDivision D)
  apply IntervalProgram.detUpper_of_spec transferred
  intro profile _ policy legal
  let oracle := detOracle profile policy
  let virtual := virtualProfile hn profile
  let vOracle := virtualOracle hn profile oracle
  have hv := virtualOracle_valid hn profile oracle
  obtain ⟨ht, hc, hp, hd, hend, hcut, heval⟩ := hcorrect virtual vOracle hv
  let vResult := tree.run vOracle []
  let pResult := (transferTree (n-1) tree).run oracle []
  obtain ⟨hEq, _, htrace, hknown, hC, hE⟩ := transferTree_spec hn profile oracle
    (detOracle_valid profile policy legal) tree [] (KnownProjection.nil _) ht
  change pResult.1 = vResult.1 at hEq
  have hp' : ∀ i : Agent n,
      1/(n : ℝ) ≤ ((Copies.repeatedValuation (profile i) (n-1) (by omega)).toCakeMeasure).measure.real
        (vResult.1.piece i) := by
    simpa [ApproxProportional,virtual,virtualProfile,cakeProfile] using hp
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
      · exact hj.symm ▸ (hend j).1
      · exact (Finset.mem_singleton.mp hj).symm ▸ (hend j).2
    exact hx.symm ▸ hknown t ht'
  have hrun : transferred.run oracle [] = (Copies.transferDivision vResult.1,pResult.2) := by
    simp only [transferred, IntervalProgram.run_bind, IntervalProgram.run]
    change (Copies.transferDivision pResult.1,pResult.2) = _
    rw [hEq]
  dsimp only
  rw [hrun]
  refine ⟨htrace, hc', ?_, fun _ => hd', ?_, ?_, ?_⟩
  · simpa [ApproxProportional, cakeProfile] using hp'
  · intro j
    exact ⟨known _ (hpEnd j).1, known _ (hpEnd j).2⟩
  · change AddedCuts [] pResult.2 = AddedCuts [] vResult.2 at hC
    change (AddedCuts [] pResult.2 : ℝ) ≤ C
    rw [hC]
    exact hcut
  · change AddedEvals [] pResult.2 = AddedEvals [] vResult.2 at hE
    change (AddedEvals [] pResult.2 : ℝ) ≤ E
    rw [hE]
    exact heval

end CutEvalTradeoff.Upper.CopiesReplay
