import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoBankCoefficientRAM
import Mathlib.Tactic

/-!
# Physical source-bank offsets for every nonconstant LP entry

The first `n*m` words are valuations in row-major order, the next `n`
are candidate utilities, and the final word is their total. Signed
entries use the same offset and a separate sign bit.
-/

set_option autoImplicit false

namespace FairDivision.FE

def rationalParetoEntryBankIndex {n m : ℕ} :
    RationalParetoEntry n m → Option ℕ
  | .literal _ => none
  | .valuation i g _ => some (finProdFinEquiv (i, g)).val
  | .candidate i _ => some (n * m + i.val)
  | .total _ => some (n * m + n)

def rationalParetoEntryNegative {n m : ℕ} :
    RationalParetoEntry n m → Bool
  | .literal _ => false
  | .valuation _ _ b => b
  | .candidate _ b => b
  | .total b => b

theorem rationalParetoSourceBank_valuation
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (i : Fin n) (g : Fin m) :
    let k := (finProdFinEquiv (i, g)).val
    (h : k < (rationalParetoSourceBank v A).length) →
      (rationalParetoSourceBank v A)[k] = v i g := by
  intro k h
  have hk : k < n * m := (finProdFinEquiv (i, g)).isLt
  simp only [rationalParetoSourceBank, List.append_assoc]
  rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hk)]
  simp only [List.getElem_ofFn]
  change fixedAgentFlatRationalValues v (finProdFinEquiv (i, g)) = v i g
  simp only [fixedAgentFlatRationalValues, Equiv.symm_apply_apply]

theorem rationalParetoSourceBank_candidate
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (i : Fin n) :
    (h : n * m + i.val <
      (rationalParetoSourceBank v A).length) →
      (rationalParetoSourceBank v A)[n * m + i.val] =
        rationalCandidateValue v A i := by
  intro h
  simp only [rationalParetoSourceBank, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_ofFn,
    Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by simpa using i.isLt)]
  simpa only [List.getElem_ofFn, Fin.eta]

theorem rationalParetoSourceBank_total
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    (h : n * m + n <
      (rationalParetoSourceBank v A).length) →
      (rationalParetoSourceBank v A)[n * m + n] =
        ∑ i : Fin n, rationalCandidateValue v A i := by
  intro h
  simp only [rationalParetoSourceBank, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_ofFn,
    Nat.add_sub_cancel_left]
  rw [List.getElem_append_right (by simp)]
  simp

/-- For a nonliteral descriptor, the numerical bank offset and sign
bit reproduce its exact intended rational. -/
theorem rationalParetoEntry_bank_value
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (e : RationalParetoEntry n m)
    (k : ℕ)
    (he : rationalParetoEntryBankIndex e = some k)
    (hk : k < (rationalParetoSourceBank v A).length) :
    e.value v A =
      if rationalParetoEntryNegative e then
        -(rationalParetoSourceBank v A)[k]
      else (rationalParetoSourceBank v A)[k] := by
  cases e with
  | literal q => simp [rationalParetoEntryBankIndex] at he
  | valuation i g negative =>
      have hindex : k = (finProdFinEquiv (i, g)).val := by
        simpa [rationalParetoEntryBankIndex] using he.symm
      subst k
      simp only [RationalParetoEntry.value,
        rationalParetoEntryNegative,
        rationalParetoSourceBank_valuation v A i g hk]
  | candidate i negative =>
      have hindex : k = n * m + i.val := by
        simpa [rationalParetoEntryBankIndex] using he.symm
      subst k
      simp [RationalParetoEntry.value,
        rationalParetoEntryNegative,
        rationalParetoSourceBank_candidate v A i hk]
  | total negative =>
      have hindex : k = n * m + n := by
        simpa [rationalParetoEntryBankIndex] using he.symm
      subst k
      simp [RationalParetoEntry.value,
        rationalParetoEntryNegative,
        rationalParetoSourceBank_total v A hk]

end FairDivision.FE
