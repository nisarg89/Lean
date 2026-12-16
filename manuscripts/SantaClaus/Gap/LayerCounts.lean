import SantaClaus.Gap.Layered
import Algorithms.SC.Layered

/-! Counts for a regular displaced tree, shared by the allocation and
directed Steiner arguments. -/
noncomputable section
namespace SantaClaus
open Relation

variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P) [NeZero J]

-- uses: layerCard
theorem QueryNetwork.routeCounts (R : G.Vertex → G.Vertex → Prop) (B : ℕ) (h : G.Route R B) :
    (∀ i : Fin J, (G.reached R (3*i.val+2)).ncard = B ^ (2*i.val+1)) ∧
    (G.reached R (3*J)).ncard = B ^ (2*J) ∧
    (G.reached R (4*J+1)).ncard = B ^ (3*J) := by
  let _ : Finite G.Token := inferInstance
  let _ : Finite G.History := inferInstance
  let _ : Finite G.Digits := inferInstance
  let _ : Finite G.Station := by unfold Station; infer_instance
  let _ : Finite G.Gate := by unfold Gate; infer_instance
  let _ : Finite G.Leaf := by unfold Leaf; infer_instance
  let _ : Finite G.Vertex := by unfold Vertex; infer_instance
  have inc (x y) (e : R x y) : G.level y = G.level x + 1 := G.edge_level (h.1.1 _ _ e)
  let count (k : ℕ) := (G.reached R k).ncard
  have zero : count 0 = 1 := by
    have eq : G.reached R 0 = {G.root} := by
      ext v
      constructor
      · rintro ⟨hv, hl⟩
        rcases hv.cases_tail with rfl | ⟨x, _, e⟩
        · exact rfl
        · rw [inc _ _ e] at hl
          contradiction
      · intro he
        have hx : v = G.root := he
        subst v
        exact ⟨.refl, rfl⟩
    unfold count
    rw [eq]
    simp
  have step (k : ℕ) (hk : k ≤ 4*J) :
      count (k+1) = count k * (if (k < 3*J ∧ k%3 = 1) ∨ k = 4*J then 1 else B) := by
    apply layerCard G.root G.level R k _ rfl inc h.1.2
    intro x hx hl
    cases x with
    | inl o =>
      rw [h.2.1 o hx]
      symm
      apply ite_eq_right
      rcases o with ⟨i,u⟩ | ⟨i,u,a,w⟩ | ⟨i,u,t⟩ <;>
        simp only [level] at hl <;> omega
    | inr r =>
      cases r with
      | inl g =>
        rw [h.2.2 g hx]
        symm
        apply ite_eq_left
        rcases g with ⟨i,u,a⟩ | ⟨u,t⟩ <;> simp only [level] at hl <;> omega
      | inr z =>
        simp only [level] at hl
        omega
  have choiceStep (i : ℕ) (hi : i < J) : count (3*i+2) = count (3*i) * B := by
    rw [show 3*i+2 = 3*i+1+1 by omega, step (3*i+1) (by omega),
      ite_eq_left (by omega), mul_one, step (3*i) (by omega), ite_eq_right (by omega)]
  have stages (i : ℕ) (hi : i ≤ J) : count (3*i) = B ^ (2*i) := by
    induction i with
    | zero => simpa using zero
    | succ i ih =>
      rw [show 3*(i+1) = 3*i+2+1 by omega, step (3*i+2) (by omega),
        ite_eq_right (by omega), choiceStep i (by omega), ih (by omega),
        show 2*(i+1) = 2*i+1+1 by omega, pow_succ, pow_succ]
  have digitsStep (i : ℕ) (hi : i ≤ J) : count (3*J+i) = B ^ (2*J+i) := by
    induction i with
    | zero => simpa using stages J le_rfl
    | succ i ih =>
      rw [show 3*J+i.succ = 3*J+i+1 by omega, step (3*J+i) (by omega),
        ite_eq_right (by omega), ih (by omega), show 2*J+i.succ = 2*J+i+1 by omega, pow_succ]
  refine ⟨fun i => ?_, stages J le_rfl, ?_⟩
  · exact (choiceStep i i.isLt).trans (by rw [stages i i.isLt.le, pow_succ])
  · change count (4*J+1) = _
    rw [step _ le_rfl, ite_eq_left (Or.inr rfl), mul_one,
      show 4*J = 3*J+J by omega, digitsStep J le_rfl, show 2*J+J = 3*J by omega]


end SantaClaus
