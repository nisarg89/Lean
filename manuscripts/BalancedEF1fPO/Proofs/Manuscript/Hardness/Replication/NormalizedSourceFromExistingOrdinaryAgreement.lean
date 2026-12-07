import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingRawAgreement
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExisting

/-!
# Native ordinary-table normalization agreement

These are the unchanged two mathematical lemmas formerly placed beside the
optional grouped-packet worker. They have one owner here so the active raw
pipeline does not import or assume shared grouped codec services.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open FairDivision FairDivision.FE FairDivision.FE.Hardness
open FEBlueprint.CurrentExactHardness
open RawAgreement

/-- The old native word promise represents exactly a bounded nonnegative
integer table. Canonical parser equality transports its dependent dimensions
and entries to the supplied ordinary square table. -/
theorem valid_goods_natural_representation (T : ℕ) (ε : ℝ) {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hValid : DivisiblePublicRelations.goodsValid T ε (rationalInstanceBits u)) :
    ∃ a : Fin n → Fin n → ℕ,
      (∀ i g, a i g ≤ 4 * T) ∧ naturalValues a = u := by
  obtain ⟨N, M, _, _, v, hWord, hRange, _⟩ := hValid.2.2.1
  have hLeft : decodeRationalInstancePrefix (rationalInstanceBits (fun i g => (v i g : ℚ))) =
      some (⟨N, M, ((fun i g => (v i g : ℚ)), [])⟩ : RationalDecodedInstance) := by
    simpa only [List.append_nil] using
      decodeRationalInstancePrefix_append (fun i g => (v i g : ℚ)) []
  have hRight : decodeRationalInstancePrefix (rationalInstanceBits u) =
      some (⟨n, n, (u, [])⟩ : RationalDecodedInstance) := by
    simpa only [List.append_nil] using decodeRationalInstancePrefix_append u []
  have hParsed : (⟨N, M, ((fun i g => (v i g : ℚ)), [])⟩ : RationalDecodedInstance) =
      ⟨n, n, (u, [])⟩ := by
    apply Option.some.inj
    rw [← hLeft, ← hWord, hRight]
  have hNEq : N = n := congrArg (fun a : RationalDecodedInstance => a.1) hParsed
  have hMEq : M = n := congrArg (fun a : RationalDecodedInstance => a.2.1) hParsed
  subst N
  subst M
  have hInner : (⟨n, ((fun i g => (v i g : ℚ)), [])⟩ :
      Σ m : ℕ, (Fin n → Fin m → ℚ) × List Bool) = ⟨n, (u, [])⟩ :=
    eq_of_heq (Sigma.mk.inj hParsed).2
  have hPair : ((fun i g => (v i g : ℚ)), ([] : List Bool)) = (u, []) :=
    eq_of_heq (Sigma.mk.inj hInner).2
  have hTable : (fun i g => (v i g : ℚ)) = u := congrArg Prod.fst hPair
  let a : Fin n → Fin n → ℕ := fun i g => (v i g).toNat
  have hNonneg (i g : Fin n) : (0 : ℤ) ≤ v i g :=
    (by positivity : (0 : ℤ) ≤ ((2 * T : ℕ) : ℤ)).trans (hRange i g).1
  refine ⟨a, ?_, ?_⟩
  · intro i g
    have hInt : ((a i g : ℕ) : ℤ) ≤ ((4 * T : ℕ) : ℤ) := by
      change ((v i g).toNat : ℤ) ≤ ((4 * T : ℕ) : ℤ)
      rw [Int.toNat_of_nonneg (hNonneg i g)]
      exact (hRange i g).2
    exact_mod_cast hInt
  · funext i g
    have hCast : ((v i g).toNat : ℚ) = (v i g : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (hNonneg i g)
    exact hCast.trans (congrFun (congrFun hTable i) g)

/-- The complete literal normalizer agrees on every valid old ordinary
market, not merely on markets selected by a chosen existence witness. -/
theorem raw_normalize_on_valid {n : ℕ} (T : ℕ) (ε : ℝ) (hn : 0 < n)
    (u : Fin n → Fin n → ℚ)
    (hValid : DivisiblePublicRelations.goodsValid T ε (rationalInstanceBits u)) :
    RawLoop.normalize T (rationalInstanceBits u) =
      rationalInstanceBits (normalizedTable hn u) := by
  obtain ⟨a, hBound, hTable⟩ := valid_goods_natural_representation T ε u hValid
  simpa only [hTable] using normalize_on_natural_table T hn a hBound

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.valid_goods_natural_representation
#print axioms FEBlueprint.NormalizedSourceFromExisting.raw_normalize_on_valid
