import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexNetwork
import FairDivision.Finite.ProjectedAllocation

/-! Exact projection of the arbitrary-quota integral flow to one agent and one rank per item. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.VertexAssignment
open FairDivision.Optimization VertexNetwork
variable {n m H : ℕ}
abbrev Chosen (n m H : ℕ) := Fin m → Choice n H
def owner (W : Chosen n m H) : Allocation n m := fun g => (W g).1
def marked (y : Arc n m H → ℚ) (W : Chosen n m H) : Prop :=
  ∀ g s,y (.inl (g,s))=if W g=s then 1 else 0
def number (p : Fin m → ℚ) (W : Chosen n m H) (j : VertexNetwork.Slot n H) : ℕ :=
  (Finset.univ.filter (fun g => slot p g (W g)=j)).card
def embed (p : Fin m → ℚ) (L : ℕ) (W : Chosen n m H) : Arc n m H → ℚ
  | .inl (g,s) => if W g=s then 1 else 0
  | .inr (.inl j) => number p W j
  | .inr (.inr i) => ((bundle (owner W) i).card:ℚ)-L
private theorem number_sum (p : Fin m → ℚ) (W : Chosen n m H) (j : VertexNetwork.Slot n H) :
    (number p W j:ℚ)=∑ g, if slot p g (W g)=j then 1 else 0 := by
  simp [number,←Finset.sum_filter]

private theorem number_le_one (p : Fin m → ℚ) (W : Chosen n m H) :
    (∀ j, number p W j ≤ 1) ↔ Function.Injective (fun g => slot p g (W g)) := by
  constructor
  · intro h g g' eq
    apply Finset.card_le_one.mp (h (slot p g' (W g'))) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  · intro h j
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

private theorem number_agent (p : Fin m → ℚ) (W : Chosen n m H) (i : Fin n) :
    (∑ s : Fin 2 × Fin H,(number p W (i,s):ℚ)) = (bundle (owner W) i).card := by
  simp_rw [number_sum]
  rw [Finset.sum_comm]
  have term (g : Fin m) : (∑ s : Fin 2 × Fin H, if slot p g (W g)=(i,s) then (1:ℚ) else 0)=
      if owner W g=i then 1 else 0 := by
    by_cases h : owner W g=i
    · change (W g).1=i at h
      simp [slot,owner,h]
    · change (W g).1≠i at h
      simp [slot,owner,h]
  simp_rw [term]
  simp [bundle,←Finset.sum_filter]

private theorem mass_marked (p : Fin m → ℚ) (W : Chosen n m H) (y : Arc n m H → ℚ)
    (h : marked y W) (j : VertexNetwork.Slot n H) : csum p y j = number p W j := by
  unfold csum
  rw [Fintype.sum_prod_type,number_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (W g)]
  · rw [h g (W g)]; simp
  · intro a _ ha
    rw [h g a]; simp [Ne.symm ha]
  · simp

private theorem exists_marks (p : Fin m → ℚ) (L : ℕ) (y : Arc n m H → ℚ)
    (hf : BoundedRationalFlowFeasible tail (head p) (supply L) (cap L) y)
    (hi : BoundedFlowUniqueOptimum.IntegralFlow y) : ∃ W : Chosen n m H, marked y W := by
  classical
  have hr := ((VertexNetwork.feasible p L y).mp hf).2
  have per (g : Fin m) : ∃ s : Choice n H, ∀ j, y (.inl (g,j))=if s=j then 1 else 0 := by
    choose u hu using fun j : Choice n H => hi (.inl (g,j))
    have nn (j : Choice n H) : 0≤u j := by
      have v:=(hf.1 (.inl (g,j))).1
      rw [hu j] at v
      exact_mod_cast v
    let z (j : Choice n H) := (u j).toNat
    have rep (j : Choice n H) : (z j:ℚ)=y (.inl (g,j)) := by
      rw [hu j]
      dsimp only [z]
      exact_mod_cast Int.toNat_of_nonneg (nn j)
    have hsum : ∑ j,z j=1 := by
      have hs : ∑ j,y (.inl (g,j))=1 := by simpa [row,supply] using hr (.inl g)
      simp_rw [←rep] at hs
      exact_mod_cast hs
    let d : Choice n H →₀ ℕ := Finsupp.equivFunOnFinite.symm z
    have hd : d.sum (fun _ k => k)=1 := by
      simpa only [d,Finsupp.equivFunOnFinite_symm_sum] using hsum
    obtain ⟨s,e⟩ := (Finsupp.sum_eq_one_iff d).mp hd
    refine ⟨s,fun j => ?_⟩
    have eq : z j=if s=j then 1 else 0 := by
      simpa [d,Finsupp.single_apply] using congrArg (fun x : Choice n H →₀ ℕ => x j) e
    rw [←rep,eq]; split_ifs <;> norm_num
  choose W hW using per
  exact ⟨W,hW⟩

theorem insert (p : Fin m → ℚ) (L : ℕ) (W : Chosen n m H) (hinj : Function.Injective (fun g => slot p g (W g)))
    (hq : IntegralFeasible L H (owner W)) :
    BoundedRationalFlowFeasible tail (head p) (supply L) (cap L) (embed p L W) := by
  have hm : marked (embed p L W) W := fun _ _ => rfl
  have total (i : Fin n) : ssum (embed p L W) i = (bundle (owner W) i).card := number_agent p W i
  have quota (i : Fin n) : (L:ℚ)≤(bundle (owner W) i).card ∧ ((bundle (owner W) i).card:ℚ)≤H := by
    exact ⟨by exact_mod_cast (hq i).1,by exact_mod_cast (hq i).2⟩
  apply (VertexNetwork.feasible p L _).mpr
  constructor
  · rintro (⟨g,j⟩|s|i)
    · simp [embed,cap]; split_ifs <;> norm_num
    · change 0≤(number p W s:ℚ) ∧ (number p W s:ℚ)≤((1:ℕ):ℚ)
      exact ⟨Nat.cast_nonneg _,by exact_mod_cast (number_le_one p W).mpr hinj s⟩
    · have h:=quota i
      have hLH : L≤H := by exact_mod_cast h.1.trans h.2
      change 0≤((bundle (owner W) i).card:ℚ)-L ∧ ((bundle (owner W) i).card:ℚ)-L≤((H-L:ℕ):ℚ)
      rw [Nat.cast_sub hLH]
      constructor <;> linarith
  · rintro (g|s|i|j)
    · simp [row,supply,embed]
    · simp only [row,mass_marked p W _ hm,supply,embed,sub_self,Int.cast_zero]
    · rw [row,total]
      simp [embed,supply]
    · have all : (∑ i, ((bundle (owner W) i).card:ℚ))=m := by exact_mod_cast sum_bundle_card (owner W)
      simp [row,embed,supply,Finset.sum_sub_distrib,all]
theorem extract (p : Fin m → ℚ) (L : ℕ) (hLH : L≤H) (y : Arc n m H → ℚ)
    (hf : BoundedRationalFlowFeasible tail (head p) (supply L) (cap L) y)
    (hi : BoundedFlowUniqueOptimum.IntegralFlow y) :
    ∃ W : Chosen n m H, marked y W ∧ Function.Injective (fun g => slot p g (W g)) ∧
      IntegralFeasible L H (owner W) := by
  obtain ⟨W,mark⟩ := exists_marks p L y hf hi
  have rows := ((VertexNetwork.feasible p L y).mp hf).2
  have sj (s : VertexNetwork.Slot n H) : y (.inr (.inl s))=number p W s := by
    have h:=rows (.inr (.inl s))
    simpa only [row,mass_marked p W y mark,supply,Int.cast_zero,sub_eq_zero] using h
  have inj : Function.Injective (fun g => slot p g (W g)) := by
    apply (number_le_one p W).mp
    intro s
    have lim := (hf.1 (.inr (.inl s))).2
    rw [sj] at lim
    change (number p W s:ℚ)≤((1:ℕ):ℚ) at lim
    exact_mod_cast lim
  refine ⟨W,mark,inj,?_⟩
  intro i
  have total : ssum y i=(bundle (owner W) i).card := by
    unfold ssum
    simp_rw [sj]
    exact number_agent p W i
  have mass := rows (.inr (.inr (.inl i)))
  simp only [row,total,supply,Int.cast_neg,Int.cast_natCast] at mass
  have lim := hf.1 (.inr (.inr i))
  change 0≤y (.inr (.inr i)) ∧ y (.inr (.inr i))≤((H-L:ℕ):ℚ) at lim
  rw [Nat.cast_sub hLH] at lim
  have q1 : (L:ℚ)≤(bundle (owner W) i).card := by linarith [lim.1]
  have q2 : ((bundle (owner W) i).card:ℚ)≤H := by linarith [lim.2]
  exact ⟨by exact_mod_cast q1,by exact_mod_cast q2⟩
end FairDivision.FE.MixedManna.Interval.VertexAssignment
