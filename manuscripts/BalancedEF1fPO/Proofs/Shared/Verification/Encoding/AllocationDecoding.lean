import BalancedEF1fPO.Proofs.Shared.Verification.Padding.ComputationalPaddingOutputSize
import ArithmeticPrograms.Rational.RationalTableBitstream

/-!
# Streaming decoder for the allocation output code

Mathlib's `Fin.cons` and `List.ofFn_cons` handle the finite tuple layout.
The only local parser is the manuscript-specific unary owner framing. This
proves exact round-trip correctness, not a polynomial machine-time bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Read one unary natural, beginning at the supplied accumulator. -/
def parseUnaryOwnerPrefix : ℕ → List Bool → Option (ℕ × List Bool)
  | k, false :: tail => some (k, tail)
  | k, true :: tail => parseUnaryOwnerPrefix (k + 1) tail
  | _, [] => none

theorem parseUnaryOwnerPrefix_replicate (k start : ℕ)
    (tail : List Bool) :
    parseUnaryOwnerPrefix start
      (List.replicate k true ++ false :: tail) =
      some (start + k, tail) := by
  induction k generalizing start with
  | zero => simp [parseUnaryOwnerPrefix]
  | succ k ih =>
      change parseUnaryOwnerPrefix (start + 1)
        (List.replicate k true ++ false :: tail) =
        some (start + (k + 1), tail)
      rw [ih]
      have hadd : (start + 1) + k = start + (k + 1) := by omega
      simp [hadd]

/-- Read an owner index, rejecting indices outside the agent set. -/
def decodeOwnerPrefix (n : ℕ) (bits : List Bool) :
    Option (Fin n × List Bool) := do
  let (k, tail) ← parseUnaryOwnerPrefix 0 bits
  if h : k < n then
    pure (⟨k, h⟩, tail)
  else none

theorem decodeOwnerPrefix_append {n : ℕ} (i : Fin n)
    (tail : List Bool) :
    decodeOwnerPrefix n (ownerBits i ++ tail) = some (i, tail) := by
  simp [decodeOwnerPrefix, ownerBits,
    parseUnaryOwnerPrefix_replicate, i.isLt]

/-- Read exactly `m` owner indices and retain the unconsumed tail. -/
def decodeAllocationPrefix (n : ℕ) :
    (m : ℕ) → List Bool → Option (Allocation n m × List Bool)
  | 0, bits => some (Fin.elim0, bits)
  | m + 1, bits => do
      let (owner, rest) ← decodeOwnerPrefix n bits
      let (others, tail) ← decodeAllocationPrefix n m rest
      pure (Fin.cons owner others, tail)

/-- The concrete allocation output code recovers every owner and leaves
following stream data untouched. -/
theorem decodeAllocationPrefix_append {n m : ℕ}
    (A : Allocation n m) (tail : List Bool) :
    decodeAllocationPrefix n m (allocationBits A ++ tail) =
      some (A, tail) := by
  induction m with
  | zero =>
      have hA : A = Fin.elim0 := by funext i; exact i.elim0
      subst A
      simp [allocationBits, decodeAllocationPrefix]
  | succ m ih =>
      let owner : Fin n := A 0
      let others : Allocation n m := Fin.tail A
      have hA : A = Fin.cons owner others :=
        (Fin.cons_self_tail A).symm
      rw [hA]
      simp only [allocationBits, List.ofFn_cons,
        List.flatten_cons, List.append_assoc]
      simp [decodeAllocationPrefix, decodeOwnerPrefix_append]
      change (decodeAllocationPrefix n m (allocationBits others ++ tail)).bind
        (fun a => some (Fin.cons owner a.1, a.2)) =
          some ((Fin.cons owner others : Allocation n (m + 1)), tail)
      rw [ih others]
      rfl

/-- The decoded allocation's complete code fits inside the concrete framed
valuation instance, using the already proved table-size inequalities. -/
theorem allocationBits_length_le_rationalInstanceBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    (allocationBits A).length ≤ (rationalInstanceBits v).length :=
  (allocationBits_length_le_instance v A).trans
    (rationalInstanceBitCost_le_bits_length v)

end FairDivision.FE
