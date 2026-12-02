import FairDivision.Finite.ProjectionRanking.ContinuousWeights
import FairDivision.Finite.ProjectionRanking.IntervalPartition
import FairDivision.Finite.ProjectionRanking.Optima
import FairDivision.Topology.CompactScoreMargin

/-! Compact rank margins give continuous binary loops and dummy homotopies. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.Finite.ProjectionRanking.EquivariantLoops

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.WeightModel FairDivision.Finite.ProjectionRanking.ContinuousWeights
open FairDivision.Finite.ProjectionRanking.ProjectionOrder FairDivision.Finite.ProjectionRanking.IntervalPartition FairDivision.Finite.ProjectionRanking.Optima
open FairDivision.Topology.CompactScoreMargin FairDivision.Finite.ProjectionRanking.TopHalves FairDivision.Topology.SimplexLayerProducts FairDivision.Finite.CyclicStockTransport

abbrev StockCircle := FairDivision.Finite.ProjectionRanking.Model.Circle

@[simp] theorem dummyMotion_start (left right : Plane) : dummyMotion left right startTime = left := by
  simp [dummyMotion, startTime]

@[simp] theorem dummyMotion_end (left right : Plane) : dummyMotion left right endTime = right := by
  simp [dummyMotion, endTime]

@[simp] theorem dummyMotion_constant (p : Plane) (t : unitInterval) : dummyMotion p p t = p := by
  unfold dummyMotion
  apply Prod.ext <;> dsimp <;> ring

set_option maxHeartbeats 1800000 in
theorem rank_dummy_homotopy {m : ℕ} (stock : Finset (Fin m)) (left right : Plane)
    (hstock : BandIntervals stock) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ H : C(StockCircle × unitInterval, StockPoint stock),
        (∀ u t P, (H (u,t)).val.val P =
          rankWeight ε (stock, dummyMotion left right t) (direction u) P) ∧
        (∀ u t, (H (halfTurn u,t)).val = relabelWeights (binaryPerm m) (H (u,t)).val) := by
  let X := StockCircle × unitInterval
  let move (x : X) := dummyMotion left right x.2
  let vec (x : X) := direction x.1
  have continuous_vec : Continuous vec := continuous_direction.comp continuous_fst
  have continuous_move : Continuous move := by
    change Continuous (fun (x : StockCircle × unitInterval) =>
      ((1 - x.2.val) * left.1 + x.2.val * right.1, (1 - x.2.val) * left.2 + x.2.val * right.2))
    have time : Continuous (fun (x : StockCircle × unitInterval) => x.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have affine (a b : ℝ) : Continuous (fun (x : StockCircle × unitInterval) =>
        (1 - x.2.val) * a + x.2.val * b) :=
      ((continuous_const.sub time).mul continuous_const).add (time.mul continuous_const)
    exact (affine left.1 right.1).prodMk (affine left.2 right.2)
  let defect (A : Half stock) : C(X, ℝ) :=
    ⟨fun x => rankDefect (scoreKey (stock,move x) (vec x)) A,
      continuous_defect continuous_vec continuous_move A⟩
  let legal (A B : Half stock) :=
    StockPartition stock (projectedHalf A) ∧ StockPartition stock (projectedHalf B) ∧
      OneClose (projectedHalf A) (projectedHalf B)
  have zero_legal (A B : Half stock) (x : X) (hA : defect A x = 0) (hB : defect B x = 0) :
      legal A B := by
    have goodA := (rankDefect_eq_zero_iff _ _).mp hA
    have goodB := (rankDefect_eq_zero_iff _ _).mp hB
    have dirValid := direction_nonzero x.1
    exact ⟨rank_partition (stock,move x) (vec x) hstock dirValid A goodA,
      rank_partition (stock,move x) (vec x) hstock dirValid B goodB,
      rank_optima_oneClose (stock, move x) (vec x) dirValid A B goodA goodB⟩
  obtain ⟨δ, hδ, margin⟩ := exists_rank_margin defect defect legal
    (fun A B x => ⟨rankDefect_nonneg _ _, rankDefect_nonneg _ _⟩) zero_legal
  refine ⟨δ, hδ, fun ε positive within => ?_⟩
  let distribution (x : X) := rankDistribution (stock, move x) (vec x) ε positive
  have applies (x : X) (P Q : Binary m) (hP : 0 < (distribution x).val P)
      (hQ : 0 < (distribution x).val Q) :
      StockPartition stock P ∧ StockPartition stock Q ∧ OneClose P Q := by
    obtain ⟨A, rfl, hA⟩ := rankWeight_pos_support (stock,move x) (vec x) positive hP
    obtain ⟨B, rfl, hB⟩ := rankWeight_pos_support (stock,move x) (vec x) positive hQ
    exact margin A B x (hA.trans_le within) (hB.trans_le within)
  let H : X → StockPoint stock := fun x => ⟨distribution x,
    fun P hP => (applies x P P hP hP).1, fun P Q hP hQ => (applies x P Q hP hQ).2.2⟩
  have cont : Continuous H :=
    ((continuous_pi fun P =>
      continuous_rank_weight stock continuous_vec continuous_move positive P).subtype_mk _).subtype_mk _
  refine ⟨⟨H,cont⟩, fun _ _ _ => rfl, ?_⟩
  intro u t
  apply Subtype.ext
  funext P
  change rankWeight ε (stock,dummyMotion left right t) (direction (halfTurn u)) P =
    rankWeight ε (stock,dummyMotion left right t) (direction u) ((binaryPerm m).symm P)
  rw [direction_halfTurn]
  exact rankWeight_reverse _ _ _ _

theorem rank_loop {m : ℕ} (S : RankProfile m) (hstock : BandIntervals S.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ L : StockLoop S.1, ∀ u P, (L.map u).val.val P = rankWeight ε S (direction u) P := by
  obtain ⟨δ, positive, family⟩ := rank_dummy_homotopy S.1 S.2 S.2 hstock
  refine ⟨δ, positive, fun ε ep close => ?_⟩
  obtain ⟨F, hF, swap⟩ := family ε ep close
  let lift : C(StockCircle, StockCircle × unitInterval) :=
    ⟨fun u => (u,startTime), continuous_id.prodMk continuous_const⟩
  refine ⟨⟨F.comp lift, fun u => swap u startTime⟩, fun u P => ?_⟩
  change (F (u,startTime)).val.val P = rankWeight ε S (direction u) P
  rw [hF, dummyMotion_start]
  rfl

theorem transfer_margin {m : ℕ} (S T : RankProfile m)
    (hclose : ∀ dir : Plane, dir ≠ (0, 0) → CloseFrames S T dir) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ u P Q, 0 < rankWeight ε S (direction u) P → 0 < rankWeight ε T (direction u) Q →
        OneClose P Q := by
  let ds (A : Half S.1) : C(StockCircle, ℝ) :=
    ⟨fun u => rankDefect (scoreKey S (direction u)) A,
      continuous_defect continuous_direction continuous_const A⟩
  let dt (B : Half T.1) : C(StockCircle, ℝ) :=
    ⟨fun u => rankDefect (scoreKey T (direction u)) B,
      continuous_defect continuous_direction continuous_const B⟩
  obtain ⟨δ, hδ, margin⟩ := exists_rank_margin ds dt
    (fun A B => OneClose (projectedHalf A) (projectedHalf B))
    (fun A B _ => ⟨rankDefect_nonneg _ _,rankDefect_nonneg _ _⟩)
    (fun A B u hA hB => hclose (direction u) (direction_nonzero u) A B
      ((rankDefect_eq_zero_iff _ _).mp hA) ((rankDefect_eq_zero_iff _ _).mp hB))
  refine ⟨δ,hδ,fun ε positive bound u P Q hP hQ => ?_⟩
  obtain ⟨A,rfl,hA⟩ := rankWeight_pos_support S (direction u) positive hP
  obtain ⟨B,rfl,hB⟩ := rankWeight_pos_support T (direction u) positive hQ
  exact margin A B u (hA.trans_le bound) (hB.trans_le bound)


end FairDivision.Finite.ProjectionRanking.EquivariantLoops
