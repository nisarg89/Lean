import FairDivision.Cake.Geometry.DivisionGeometry
import FairDivision.Cake.Geometry.MeasureIntervals
import FairDivision.Cake.Protocol.Replay
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Concatenating observed divisions with labelled interval ownership -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Concatenation

open MeasureTheory Set
open scoped BigOperators Function
open DivisionGeometry (endpoints)

def covered {n : ℕ} (D : Division n) : Set Point := ⋃ j, (D.2 j).2.points

def Owns {n : ℕ} (D : Division n) (S : Set Point) : Prop :=
  covered D = S ∧ ∀ x ∈ S, ∃! j : Fin D.1, x ∈ (D.2 j).2.points

def DisjointSlots {n : ℕ} (D : Division n) : Prop :=
  ∀ j, (D.2 j).2.1 < (D.2 j).2.2.1 ∧
    ∀ k, j < k → (D.2 j).2.2.1 ≤ (D.2 k).2.1 ∧
      Disjoint (D.2 j).2.points (D.2 k).2.points

def Refines {m n : ℕ} (A : Division m) (D : Division n) : Prop :=
  covered A = covered D ∧ ∀ j : Fin A.1, ∃ k : Fin D.1,
    (A.2 j).2.points ⊆ (D.2 k).2.points

abbrev CellDivisions (n : ℕ) := Σ b : ℕ, Fin b → Division n

def append {n : ℕ} (L R : Division n) : Division n := ⟨L.1 + R.1, Fin.append L.2 R.2⟩

private theorem measurable_sigmaMk {ι : Type*} {X : ι → Type*}
    [m : ∀ j, MeasurableSpace (X j)] (j : ι) : Measurable (@Sigma.mk ι X j) :=
  Measurable.of_le_map (iInf_le (fun k => (m k).map (Sigma.mk k)) j)

theorem measurable_append {n : ℕ} :
    Measurable (fun z : Division n × Division n => append z.1 z.2) := by
  apply Replay.measurable_prod_sigma
  intro m
  let Q := Agent n × Interval
  have h : Measurable (fun z : (Fin m → Q) × Division n => append z.2 ⟨m,z.1⟩) := by
    apply Replay.measurable_prod_sigma
    intro k
    have hSigma := @measurable_sigmaMk ℕ (fun j => Fin j → Agent n × Interval)
      (fun _ => inferInstance) (k+m)
    apply hSigma.comp
    apply Measurable.of_eval
    intro i
    refine Fin.addCases (motive := fun i => Measurable (fun z : (Fin m → Q) × (Fin k → Q) =>
        Fin.append z.2 z.1 i)) (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using
        (measurable_pi_apply j).comp (measurable_snd :
          Measurable (Prod.snd : (Fin m → Q) × (Fin k → Q) → Fin k → Q))
    · simpa only [Fin.append_right, Function.comp_def] using
        (measurable_pi_apply j).comp (measurable_fst :
          Measurable (Prod.fst : (Fin m → Q) × (Fin k → Q) → Fin m → Q))
  exact h.comp measurable_swap

def joinAt {n : ℕ} : (m : ℕ) → (Fin m → Division n) → Division n
  | 0, _ => ⟨0, Fin.elim0⟩
  | m + 1, cells => append (cells 0) (joinAt m (Fin.tail cells))

def join {n : ℕ} (cells : CellDivisions n) : Division n := joinAt cells.1 cells.2

private theorem measurable_joinAt (n m : ℕ) : Measurable (@joinAt n m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have ht : Measurable (Fin.tail : (Fin (m+1) → Division n) → Fin m → Division n) :=
      Measurable.of_eval fun j => measurable_pi_apply j.succ
    have hh : Measurable (fun cells : Fin (m+1) → Division n => cells 0) :=
      measurable_pi_apply 0
    change Measurable (fun cells : Fin (m+1) → Division n =>
      append (cells 0) ((joinAt m ∘ Fin.tail) cells))
    exact measurable_append.comp (hh.prodMk (ih.comp ht))

theorem measurable_join (n : ℕ) : Measurable (@join n) :=
  Measurable.of_comap_le (le_iInf fun j =>
    MeasurableSpace.comap_le_iff_le_map.2 (measurable_joinAt n j))

theorem joinAt_count {n m : ℕ} (cells : Fin m → Division n) :
    (joinAt m cells).1 = ∑ j, (cells j).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [joinAt, Fin.sum_univ_succ]
    change (cells 0).1 + (joinAt m (Fin.tail cells)).1 = _
    rw [ih (Fin.tail cells)]
    rfl

private def sigmaCons {m : ℕ} (F : Fin (m+1) → Type*) :
    F 0 ⊕ (Σ j : Fin m, F j.succ) ≃ Σ j : Fin (m+1), F j where
  toFun
    | .inl x => ⟨0,x⟩
    | .inr ⟨j,x⟩ => ⟨j.succ,x⟩
  invFun := fun ⟨j,x⟩ =>
    Fin.cases (motive := fun j => F j → _) Sum.inl (fun j x => Sum.inr ⟨j,x⟩) j x
  left_inv := by rintro (x | ⟨j,x⟩) <;> rfl
  right_inv := by
    rintro ⟨j,x⟩
    induction j using Fin.cases <;> rfl

def origin {n : ℕ} : (m : ℕ) → (cells : Fin m → Division n) →
    Fin (joinAt m cells).1 ≃ Σ j : Fin m, Fin (cells j).1
  | 0, cells => by
    change Fin 0 ≃ Σ j : Fin 0, Fin (cells j).1
    exact Equiv.equivOfIsEmpty _ _
  | m + 1, cells =>
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Equiv.refl _) (origin m (Fin.tail cells))).trans
        (sigmaCons fun j => Fin (cells j).1))

theorem joinAt_entry {n m : ℕ} (cells : Fin m → Division n) (i : Fin (joinAt m cells).1) :
    let p := origin m cells i
    (joinAt m cells).2 i = (cells p.1).2 p.2 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let rhs (p : Σ j : Fin (m+1), Fin (cells j).1) := (cells p.1).2 p.2
    change Fin ((cells 0).1 + (joinAt m (Fin.tail cells)).1) at i
    change Fin.append (cells 0).2 (joinAt m (Fin.tail cells)).2 i = rhs (origin (m+1) cells i)
    induction i using Fin.addCases with
    | left j =>
      have hp : origin (m+1) cells (Fin.castAdd _ j) = ⟨0,j⟩ := by
        change sigmaCons _ (Sum.map _ _ (finSumFinEquiv.symm (Fin.castAdd _ j))) = _
        rw [finSumFinEquiv_symm_apply_castAdd]
        rfl
      exact (Fin.append_left _ _ _).trans (congrArg rhs hp.symm)
    | right j =>
      let p := origin m (Fin.tail cells) j
      have hp : origin (m+1) cells (Fin.natAdd _ j) = ⟨p.1.succ,p.2⟩ := by
        change sigmaCons _ (Sum.map _ _ (finSumFinEquiv.symm (Fin.natAdd _ j))) = _
        rw [finSumFinEquiv_symm_apply_natAdd]
        rfl
      exact (Fin.append_right _ _ _).trans ((ih (Fin.tail cells) j).trans (congrArg rhs hp.symm))

private theorem origin_entry {n m : ℕ} (cells : Fin m → Division n)
    (p : Σ j : Fin m, Fin (cells j).1) :
    (joinAt m cells).2 ((origin m cells).symm p) = (cells p.1).2 p.2 := by
  have h := joinAt_entry cells ((origin m cells).symm p)
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem joinAt_cover {n m : ℕ} (cells : Fin m → Division n) :
    covered (joinAt m cells) = ⋃ j, covered (cells j) := by
  ext x
  simp only [covered, mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    rw [joinAt_entry cells i] at hi
    exact ⟨_, _, hi⟩
  · rintro ⟨j,k,hx⟩
    exact ⟨(origin m cells).symm ⟨j,k⟩, (origin_entry cells ⟨j,k⟩).symm ▸ hx⟩

theorem joinAt_piece {n m : ℕ} (cells : Fin m → Division n) (i : Agent n) :
    (joinAt m cells).piece i = ⋃ j, (cells j).piece i := by
  ext x
  simp only [Division.piece, mem_iUnion]
  constructor
  · rintro ⟨k,hk⟩
    rw [joinAt_entry cells k] at hk
    exact ⟨_, _, hk⟩
  · rintro ⟨j,k,hj⟩
    exact ⟨(origin m cells).symm ⟨j,k⟩, (origin_entry cells ⟨j,k⟩).symm ▸ hj⟩

theorem joinAt_endpoints {n m : ℕ} (cells : Fin m → Division n) :
    endpoints (joinAt m cells) = Finset.univ.biUnion fun j => endpoints (cells j) := by
  ext x
  simp only [endpoints, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,hi⟩
    rw [joinAt_entry cells i] at hi
    exact ⟨_, _, hi⟩
  · rintro ⟨j,k,hj⟩
    exact ⟨(origin m cells).symm ⟨j,k⟩, (origin_entry cells ⟨j,k⟩).symm ▸ hj⟩

theorem pairwiseDisjoint_slots {n : ℕ} {D : Division n} (h : DisjointSlots D) :
    Pairwise (Disjoint on fun j : Fin D.1 => (D.2 j).2.points) := by
  intro j k hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h j).2 k hlt |>.2
  · exact ((h k).2 j hgt).2.symm

theorem piece_subset_covered {n : ℕ} (D : Division n) (i : Agent n) :
    D.piece i ⊆ covered D := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  split at hj
  · exact mem_iUnion.mpr ⟨j,hj⟩
  · exact False.elim hj

private theorem slot_subset_covered {n : ℕ} (D : Division n) (j : Fin D.1) :
    (D.2 j).2.points ⊆ covered D :=
  subset_iUnion (fun i => (D.2 i).2.points) j

theorem join_covers {n : ℕ} (slots : Division n) (cells : Fin slots.1 → Division n)
    (hcells : ∀ j, Owns (cells j) (slots.2 j).2.points) :
    covered (join ⟨slots.1,cells⟩) = covered slots := by
  rw [join, joinAt_cover]
  exact iUnion_congr fun j => (hcells j).1

theorem join_owns {n : ℕ} (slots : Division n) (cells : Fin slots.1 → Division n)
    (hslots : DisjointSlots slots) (hcells : ∀ j, Owns (cells j) (slots.2 j).2.points) :
    Owns (join ⟨slots.1,cells⟩) (covered slots) := by
  refine ⟨join_covers slots cells hcells, ?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.1 hx
  obtain ⟨u,hu,huunique⟩ := (hcells j).2 x hj
  refine ⟨(origin slots.1 cells).symm ⟨j,u⟩, ?_, ?_⟩
  · change x ∈ ((joinAt slots.1 cells).2 ((origin slots.1 cells).symm ⟨j,u⟩)).2.points
    rw [origin_entry]
    exact hu
  intro i hi
  have hentry := joinAt_entry cells i
  let p := origin slots.1 cells i
  change (joinAt slots.1 cells).2 i = (cells p.1).2 p.2 at hentry
  change x ∈ ((joinAt slots.1 cells).2 i).2.points at hi
  rw [hentry] at hi
  have hc : x ∈ (slots.2 p.1).2.points :=
    (hcells p.1).1 ▸ slot_subset_covered (cells p.1) p.2 hi
  have hjp : p.1 = j := by
    by_contra hne
    exact (disjoint_left.1 (pairwiseDisjoint_slots hslots hne) hc hj).elim
  apply (origin slots.1 cells).injective
  rw [Equiv.apply_symm_apply]
  change p = _
  obtain ⟨k,v⟩ := p
  change k = j at hjp
  subst k
  exact congrArg (Sigma.mk j) (huunique v hi)

theorem join_refines {n : ℕ} (slots : Division n) (cells : Fin slots.1 → Division n)
    (hcells : ∀ j, Owns (cells j) (slots.2 j).2.points) :
    Refines (join ⟨slots.1,cells⟩) slots := by
  refine ⟨join_covers slots cells hcells, ?_⟩
  intro i
  let p := origin slots.1 cells i
  refine ⟨p.1, ?_⟩
  change ((joinAt slots.1 cells).2 i).2.points ⊆ _
  rw [joinAt_entry cells i, ← (hcells p.1).1]
  exact slot_subset_covered _ _

private theorem measurableSet_interval (I : Interval) : MeasurableSet I.points := by
  rcases I with ⟨a,b,l,r⟩
  cases l <;> cases r
  · exact measurableSet_Ioo
  · exact measurableSet_Ioc
  · exact measurableSet_Ico
  · exact measurableSet_Icc

theorem measurableSet_piece {n : ℕ} (D : Division n) (i : Agent n) :
    MeasurableSet (D.piece i) := by
  apply MeasurableSet.iUnion
  intro j
  split
  · exact measurableSet_interval _
  · exact MeasurableSet.empty

/-- Concatenation preserves every observed interval, its endpoint ownership, and its label. -/
theorem concatenate (n : ℕ) :
    ∃ joinFamily : CellDivisions n → Division n, Measurable joinFamily ∧
      ∀ (slots : Division n) (cells : Fin slots.1 → Division n),
        DisjointSlots slots →
        (∀ j, Owns (cells j) (slots.2 j).2.points) →
        let A := joinFamily ⟨slots.1,cells⟩
        Owns A (covered slots) ∧ Refines A slots ∧ A.1 = ∑ j, (cells j).1 ∧
          endpoints A ⊆ Finset.univ.biUnion (fun j => endpoints (cells j)) ∧
          (∀ i, A.piece i = ⋃ j, (cells j).piece i) ∧
          ∀ (profile : Profile n) i,
            (profile i).measure.real (A.piece i) =
              ∑ j, (profile i).measure.real ((cells j).piece i) := by
  refine ⟨join, measurable_join n, fun slots cells hS hC => ?_⟩
  refine ⟨join_owns slots cells hS hC, join_refines slots cells hC, joinAt_count cells,
    (joinAt_endpoints cells).le, joinAt_piece cells, ?_⟩
  intro profile i
  have hpiece (j) : (cells j).piece i ⊆ (slots.2 j).2.points :=
    (hC j).1 ▸ piece_subset_covered (cells j) i
  have hd : Pairwise (Disjoint on fun j => (cells j).piece i) :=
    fun j k hne => (pairwiseDisjoint_slots hS hne).mono (hpiece j) (hpiece k)
  change (profile i).measure.real ((joinAt slots.1 cells).piece i) = _
  rw [joinAt_piece, measureReal_iUnion_fintype hd (fun j => measurableSet_piece (cells j) i)]

end FairDivision.Cake.Concatenation
