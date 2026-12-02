import BalancedFairDivision.Addendum.FourAgentRankCylinder
import BalancedFairDivision.Addendum.FourAgentStockProduct
import FairDivision.Finite.ProjectionRanking.EquivariantLoops
import FairDivision.Finite.ProjectionRanking.EndpointRanking

/-! The ranked window schedule gives the full parent exchange cylinder. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.BF.Addendum.FourAgentRankedParent

open FairDivision FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.WeightModel FairDivision.Finite.ProjectionRanking.EquivariantLoops
open FourAgentTorusAssembly FourAgentObstructionModel FourAgentTorusFamilyModel
open FourAgentRankCylinder FairDivision.Finite.ProjectionRanking.StockSchedule FairDivision.Finite.ProjectionRanking.StockRanking FairDivision.Finite.ProjectionRanking.EndpointRanking
open FairDivision.Finite.CyclicStockTransport

private def HasLoop {m : ℕ} (S : RankProfile m) (ε : ℝ) : Prop :=
  ∃ L : StockLoop S.1, ∀ u P, (L.map u).val.val P = rankWeight ε S (direction u) P

private def HasTransfer {m : ℕ} (S T : RankProfile m) (ε : ℝ) : Prop :=
  ∀ u P Q, 0 < rankWeight ε S (direction u) P → 0 < rankWeight ε T (direction u) Q →
    OneClose P Q

private theorem step_profiles {m : ℕ} {P Q : FramePair m}
    (parentP : BalancedParents P.1.1 P.2.1) (parentQ : BalancedParents Q.1.1 Q.2.1)
    (bandsP : BandIntervals P.1.1 ∧ BandIntervals P.2.1)
    (bandsQ : BandIntervals Q.1.1 ∧ BandIntervals Q.2.1)
    (close₀ : ∀ dir, dir ≠ (0,0) → CloseFrames P.1 Q.1 dir)
    (close₁ : ∀ dir, dir ≠ (0,0) → CloseFrames P.2 Q.2 dir) :
    ForSmallPositive (fun ε => RankCylinder ε P Q) := by
  have ls : ForSmallPositive (HasLoop P.1) := rank_loop P.1 bandsP.1
  have rs : ForSmallPositive (HasLoop P.2) := rank_loop P.2 bandsP.2
  have lt : ForSmallPositive (HasLoop Q.1) := rank_loop Q.1 bandsQ.1
  have rt : ForSmallPositive (HasLoop Q.2) := rank_loop Q.2 bandsQ.2
  have t₀ : ForSmallPositive (HasTransfer P.1 Q.1) := transfer_margin P.1 Q.1 close₀
  have t₁ : ForSmallPositive (HasTransfer P.2 Q.2) := transfer_margin P.2 Q.2 close₁
  refine (ls.and (rs.and (lt.and (rt.and (t₀.and t₁))))).imp (fun ε _ data => ?_)
  obtain ⟨⟨L,l⟩,⟨R,r⟩,⟨L',l'⟩,⟨R',r'⟩,pair₀,pair₁⟩ := data
  have closeLeft u B C (b : 0 < (L.map u).val.val B) (c : 0 < (L'.map u).val.val C) :
      OneClose B C := pair₀ u B C (l u B ▸ b) (l' u C ▸ c)
  have closeRight u B C (b : 0 < (R.map u).val.val B) (c : 0 < (R'.map u).val.val C) :
      OneClose B C := pair₁ u B C (r u B ▸ b) (r' u C ▸ c)
  obtain ⟨H,child,begins,ends⟩ :=
    synchronize_rank_loops parentP parentQ L R L' R' closeLeft closeRight
  refine ⟨H,child,fun u v A => ?_,fun u v A => ?_⟩
  · exact (begins u v A).trans
      (profileWeight_from_distributions ε P u v _ _ (l u) (r v) A)
  · exact (ends u v A).trans
      (profileWeight_from_distributions ε Q u v _ _ (l' u) (r' v) A)

private def HasDummyMove {m : ℕ} (S : Finset (Fin m)) (d e : Plane) (ε : ℝ) : Prop :=
  ∃ H : C(FairDivision.Finite.ProjectionRanking.Model.Circle × unitInterval, StockPoint S),
    (∀ u t P, (H (u,t)).val.val P = rankWeight ε (S,dummyMotion d e t) (direction u) P) ∧
    (∀ u t, (H (halfTurn u,t)).val = relabelWeights (binaryPerm m) (H (u,t)).val)

private theorem move_dummies {m : ℕ} {P Q : FramePair m}
    (parent : BalancedParents P.1.1 P.2.1)
    (bands : BandIntervals P.1.1 ∧ BandIntervals P.2.1)
    (same₀ : P.1.1 = Q.1.1) (same₁ : P.2.1 = Q.2.1) :
    ForSmallPositive (fun ε => RankCylinder ε P Q) := by
  rcases P with ⟨⟨S,d⟩,⟨T,e⟩⟩
  rcases Q with ⟨⟨S',d'⟩,⟨T',e'⟩⟩
  change S = S' at same₀
  change T = T' at same₁
  subst S'
  subst T'
  have left : ForSmallPositive (HasDummyMove S d d') := rank_dummy_homotopy S d d' bands.1
  have right : ForSmallPositive (HasDummyMove T e e') := rank_dummy_homotopy T e e' bands.2
  refine (left.and right).imp (fun ε _ data => ?_)
  obtain ⟨⟨L,l,swapL⟩,⟨R,r,swapR⟩⟩ := data
  obtain ⟨H,child,values⟩ := fixed_stock_product parent L R swapL swapR
  refine ⟨H,child,fun u v A => ?_,fun u v A => ?_⟩
  · exact (values u v startTime A).trans (profileWeight_from_distributions ε
      ((S,d),(T,e)) u v _ _ (fun B => by simpa only [dummyMotion_start] using l u startTime B)
      (fun B => by simpa only [dummyMotion_start] using r v startTime B) A)
  · exact (values u v endTime A).trans (profileWeight_from_distributions ε
      ((S,d'),(T,e')) u v _ _ (fun B => by simpa only [dummyMotion_end] using l u endTime B)
      (fun B => by simpa only [dummyMotion_end] using r v endTime B) A)

private theorem along_window (m i : ℕ) (bound : i ≤ m / 2) :
    ForSmallPositive (fun ε => RankCylinder ε (windowFrames m 0) (windowFrames m i)) := by
  have initial := window_balancedParents (m := m) (i := 0) (Nat.zero_le _)
  have base := move_dummies (P := windowFrames m 0) (Q := windowFrames m 0) initial
    (stock_schedule (m := m) (i := 0) (Nat.zero_le _)).2.2 rfl rfl
  apply walk_window base ?_ i bound
  intro j hj
  have close := fun dir valid => translation_rank_cliques (m := m) hj dir valid
  exact step_profiles (P := windowFrames m j) (Q := windowFrames m (j+1))
    (window_balancedParents hj.le) (window_balancedParents (Nat.succ_le_of_lt hj))
    (stock_schedule hj.le).2.2 (stock_schedule (Nat.succ_le_of_lt hj)).2.2
    (fun dir valid => (close dir valid).1) (fun dir valid => (close dir valid).2)

private theorem terminal_stage (m : ℕ) :
    ForSmallPositive (fun ε => RankCylinder ε (windowFrames m (m/2))
      (windowFrames m 0).swap) := by
  let h := m / 2
  let initial := windowFrames m 0
  let final := initial.swap
  let last := windowFrames m h
  have parentInitial : BalancedParents initial.1.1 initial.2.1 := window_balancedParents (Nat.zero_le _)
  have parentFinal : BalancedParents final.1.1 final.2.1 := balancedParents_swap parentInitial
  have parentLast : BalancedParents last.1.1 last.2.1 := window_balancedParents (le_refl _)
  have bandsInit : BandIntervals initial.1.1 ∧ BandIntervals initial.2.1 :=
    (stock_schedule (m := m) (i := 0) (Nat.zero_le _)).2.2
  have bandsFinal : BandIntervals final.1.1 ∧ BandIntervals final.2.1 := bandsInit.symm
  have bandsLast : BandIntervals last.1.1 ∧ BandIntervals last.2.1 :=
    (stock_schedule (m := m) (i := h) (le_refl _)).2.2
  by_cases even : m % 2 = 0
  · obtain ⟨same₀,same₁⟩ := even_stocks_exchange even
    exact move_dummies (P := last) (Q := final) parentLast bandsLast same₀ same₁
  · have odd : m % 2 = 1 := by omega
    obtain ⟨d,e,_,_,_,_,close⟩ := rank_end_exchange odd
    let before : FramePair m := ((last.1.1,d),(last.2.1,d))
    let after : FramePair m := ((final.1.1,e),(final.2.1,e))
    have begin := move_dummies (P := last) (Q := before) parentLast bandsLast rfl rfl
    have step := step_profiles (P := before) (Q := after) parentLast parentFinal bandsLast bandsFinal
      (fun dir valid => (close dir valid).1) (fun dir valid => (close dir valid).2)
    have finish := move_dummies (P := after) (Q := final) parentFinal bandsFinal rfl rfl
    exact (begin.and (step.and finish)).imp (fun _ _ data => (data.1.trans data.2.1).trans data.2.2)

theorem exists_parent_cylinder (m : ℕ) :
    ∃ H : C(ParentCylinder, AllocationFlagRealization m), ChildEquivariant H ∧
      ∀ u v, (H (v,u,endTime)).val =
        relabelWeights (relabelAllocation parentPermutation) (H (u,v,startTime)).val := by
  let P := windowFrames m 0
  have whole : ForSmallPositive (fun ε => RankCylinder ε P P.swap) :=
    ((along_window m (m/2) (le_refl _)).and (terminal_stage m)).imp
      (fun _ _ data => data.1.trans data.2)
  have bands : BandIntervals P.1.1 ∧ BandIntervals P.2.1 :=
    (stock_schedule (m := m) (i := 0) (Nat.zero_le _)).2.2
  have L : ForSmallPositive (HasLoop P.1) := rank_loop P.1 bands.1
  have R : ForSmallPositive (HasLoop P.2) := rank_loop P.2 bands.2
  obtain ⟨ε,pos,small⟩ := whole.and (L.and R)
  obtain ⟨⟨H,child,startH,endH⟩,⟨left,l⟩,⟨right,r⟩⟩ := small ε pos le_rfl
  refine ⟨H,child,fun u v => ?_⟩
  apply Subtype.ext
  funext A
  change (H (v,u,endTime)).val.val A =
    (H (u,v,startTime)).val.val ((relabelAllocation parentPermutation).symm A)
  rw [endH, startH]
  have parent : BalancedParents P.1.1 P.2.1 := window_balancedParents (Nat.zero_le _)
  have swap := combinedWeight_exchanged parent (left.map u) (right.map v) A
  rw [profileWeight_from_distributions ε P.swap v u _ _ (r v) (l u) A,
    profileWeight_from_distributions ε P u v _ _ (l u) (r v) _] at swap
  exact swap


end FairDivision.BF.Addendum.FourAgentRankedParent
