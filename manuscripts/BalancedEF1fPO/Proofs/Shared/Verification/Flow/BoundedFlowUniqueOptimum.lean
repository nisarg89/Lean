import FairDivision.Computation.Optimization.Convexity.FiniteObjectiveDomination
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowIntegralOptimum

/-! Integrality of an actual optimal rational flow with a separating linear tie objective. -/
set_option autoImplicit false
namespace FairDivision.FE.BoundedFlowUniqueOptimum
open FairDivision.Optimization
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def IntegralFlow (x : E → ℚ) : Prop := ∀ e, ∃ t : ℤ, x e=t

noncomputable def atoms (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ) : Finset (E → ℚ) := by
  classical
  let d (z : (e : E) → Fin (cap e+1)) : E → ℚ := fun e => ((z e).val:ℚ)
  exact (Finset.univ.image d).filter (BoundedRationalFlowFeasible tail head supply cap)

theorem mem_atoms (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ) (x : E → ℚ) :
    x∈atoms tail head supply cap ↔ BoundedRationalFlowFeasible tail head supply cap x ∧ IntegralFlow x := by
  classical
  let d (z : (e : E) → Fin (cap e+1)) : E → ℚ := fun e => ((z e).val : ℚ)
  change x ∈ (Finset.univ.image d).filter _ ↔ _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx,hf⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hf, fun e => ⟨(z e).val, by simp [d]⟩⟩
  · rintro ⟨hf,hi⟩
    choose t ht using hi
    have hn (e : E) : 0 ≤ t e := by
      have hh := (hf.1 e).1
      rw [ht e] at hh
      exact_mod_cast hh
    have hu (e : E) : t e ≤ (cap e : ℤ) := by
      have hh := (hf.1 e).2
      rw [ht e] at hh
      exact_mod_cast hh
    let z (e : E) : Fin (cap e+1) := ⟨(t e).toNat, by
      have h := hu e
      have h' := hn e
      omega⟩
    refine ⟨Finset.mem_image.mpr ⟨z,Finset.mem_univ _,?_⟩,hf⟩
    funext e
    change ((t e).toNat : ℚ) = x e
    rw [ht e]
    exact_mod_cast Int.toNat_of_nonneg (hn e)

theorem lex_optimum (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ) (x c d : E → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap x)
    (first : ∀ y, BoundedRationalFlowFeasible tail head supply cap y → boundedFlowObjective c y ≤ boundedFlowObjective c x)
    (second : ∀ y, BoundedRationalFlowFeasible tail head supply cap y → boundedFlowObjective c y=boundedFlowObjective c x →
      boundedFlowObjective d y ≤ boundedFlowObjective d x)
    (distinct : ∀ y ∈ atoms tail head supply cap, ∀ z ∈ atoms tail head supply cap,
      boundedFlowObjective c y = boundedFlowObjective c x → boundedFlowObjective c z=boundedFlowObjective c x →
      boundedFlowObjective d y = boundedFlowObjective d z → y=z) : IntegralFlow x := by
  classical
  let S := atoms tail head supply cap
  let face := S.filter (fun y => boundedFlowObjective c y=boundedFlowObjective c x)
  have round (a : E → ℚ) : ∃ y ∈ S,
      FiniteObjectiveDomination.value a x ≤ FiniteObjectiveDomination.value a y := by
    obtain ⟨y,hy,hi,hr⟩ := exists_integral_bounded_flow_objective_ge tail head supply cap a x hf
      (∑ e,(cap e : ℚ)) (fun e => Finset.single_le_sum (fun j _ => Nat.cast_nonneg (cap j)) (Finset.mem_univ e))
    exact ⟨y,(mem_atoms tail head supply cap y).mpr ⟨hy,hi⟩,hr⟩
  have firstS (y) (hy : y∈S) := first y ((mem_atoms tail head supply cap y).mp hy).1
  have faceRound (a : E → ℚ) : ∃ y ∈ face,
      FiniteObjectiveDomination.value a x ≤ FiniteObjectiveDomination.value a y := by
    obtain ⟨y,hy,eq,hd⟩ := FiniteObjectiveDomination.on_face S x c a round firstS
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,eq⟩,hd⟩
  have secondS (y) (hy : y∈face) : boundedFlowObjective d y ≤ boundedFlowObjective d x := by
    obtain ⟨hS,eq⟩ := Finset.mem_filter.mp hy
    exact second y ((mem_atoms tail head supply cap y).mp hS).1 eq
  have inj : Set.InjOn (FiniteObjectiveDomination.value d) (face : Set (E → ℚ)) := by
    intro y hy z hz eq
    obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz,ez⟩ := Finset.mem_filter.mp hz
    exact distinct y hy z hz ey ez eq
  have hx := FiniteObjectiveDomination.mem_of_injective face x d faceRound secondS inj
  exact ((mem_atoms tail head supply cap x).mp (Finset.mem_filter.mp hx).1).2
end FairDivision.FE.BoundedFlowUniqueOptimum
