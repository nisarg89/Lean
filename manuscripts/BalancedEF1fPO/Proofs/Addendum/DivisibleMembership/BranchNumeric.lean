import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchInstance

/-! Evaluate the affine rows on the recorded rational sample for branch selection. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership.BranchNumeric

open SquareUpdateWords BranchInstance

def rawEnvQ {N : ℕ} (a : PacketData N) (i j : Fin N) : ℚ :=
  (∑ g, a.x j g * a.v i g) - ∑ g, a.x i g * a.v i g

def rawStateQ {N : ℕ} (a : PacketData N) : StateCoordinate N → ℚ
  | .inl (i, g) => a.x i g + a.w i * a.v i g - a.ξ i - a.p g
  | .inr (.inl i) => a.ξ i + (∑ g, a.x i g) - 1 + a.P
  | .inr (.inr (.inl g)) => a.p g + (∑ i, a.x i g) - 1 + a.P
  | .inr (.inr (.inr i)) =>
    a.w i + (∑ j, max 0 (rawEnvQ a i j)) - ∑ j, max 0 (rawEnvQ a j i)

@[simp] private theorem eval_projection {n : ℕ} (j : Fin n) (u : Fin n → ℚ) :
    (projection j).eval u = u j := by
  simp [projection, RationalAffine.eval, ite_mul]

@[simp] private theorem eval_plus {n : ℕ} (f g : RationalAffine n) (u : Fin n → ℚ) :
    (plus f g).eval u = f.eval u + g.eval u := by
  simp only [plus, RationalAffine.eval, add_mul, Finset.sum_add_distrib]
  ring

@[simp] private theorem eval_minus {n : ℕ} (f g : RationalAffine n) (u : Fin n → ℚ) :
    (minus f g).eval u = f.eval u - g.eval u := by
  simp [minus, sub_eq_add_neg]

@[simp] private theorem eval_scaled {n : ℕ} (t : ℚ) (f : RationalAffine n) (u : Fin n → ℚ) :
    (scale t f).eval u = t * f.eval u := by
  simp [scale, RationalAffine.eval, Finset.mul_sum, mul_add, mul_assoc]

@[simp] private theorem eval_summed {n k : ℕ} (f : Fin k → RationalAffine n) (u : Fin n → ℚ) :
    (sumForms f).eval u = ∑ i, (f i).eval u := by
  simp only [sumForms, RationalAffine.eval, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

@[simp] private theorem pack_state {N : ℕ} (a : PacketData N) (j : StateCoordinate N) :
    pack a (forState j) = shiftedState a j := by
  simp [pack, forState]

@[simp] private theorem pack_envy {N : ℕ} (a : PacketData N) (i j : Fin N) :
    pack a (forEnvy i j) = max 0 (rawEnvQ a i j) := by
  have hd : (finProdFinEquiv (i,j)).divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
  have hm : (finProdFinEquiv (i,j)).modNat = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))
  simp [forEnvy, pack, hd, hm, rawEnvQ]

theorem envyRaw_at_sample {N : ℕ} (a : PacketData N) (i j : Fin N) :
    (envyRaw a.v i j).eval (pack a) = rawEnvQ a i j := by
  simp only [envyRaw, eval_summed, eval_scaled, eval_minus, alloc, eval_projection, pack_state,
    shiftedState, PacketData.coord, rawEnvQ, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem raw_at_sample {N : ℕ} (a : PacketData N) (j : StateCoordinate N) :
    (raw a.v a.P j).eval (pack a) = rawStateQ a j := by
  rcases j with ⟨i,g⟩ | (i | (g | i)) <;>
    simp [raw, rawStateQ, alloc, row, col, weight, BranchInstance.arc, shiftedState, PacketData.coord] <;> ring

end FairDivision.FE.MixedManna.DivisibleMembership.BranchNumeric
