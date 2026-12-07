import BalancedEF1fPO.Proofs.Addendum.ExactAlgorithms.Divisible.DivisiblePositiveExistenceBase
import ArithmeticPrograms.Rational.RationalTableReconstruction
import FairDivision.Computation.Optimization.Convexity.PromiseTotalization

/-! The public search relation for exact balanced divisible EF and PO. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

abbrev Word := List Bool

def validInstance (input : Word) : Prop :=
  ∃ (n m : ℕ) (v : Fin n → Fin m → ℚ), 0 < n ∧ input = rationalInstanceBits v

def isSolution {n m : ℕ} (v x : Fin n → Fin m → ℚ) : Prop :=
  IsEqualMassFractional (fun i g => (x i g : ℝ)) ∧
  IsDivisibleEF (fun i g => (v i g : ℝ)) (fun i g => (x i g : ℝ)) ∧
  IsDivisiblePO (fun i g => (v i g : ℝ)) (fun i g => (x i g : ℝ))

def answerLengthBound (length : ℕ) : ℕ :=
  (length + 1) ^ 128

def acceptedWith (cap : ℕ → ℕ) (input answer : Word) : Prop :=
  ∃ (n m : ℕ) (v x : Fin n → Fin m → ℚ),
    0 < n ∧ input = rationalInstanceBits v ∧ answer = rationalInstanceBits x ∧
      isSolution v x ∧ answer.length ≤ cap input.length

def balancedDivisibleRelationWith (cap : ℕ → ℕ) : Word → Word → Prop :=
  Optimization.PromiseTotalization.totalize validInstance (acceptedWith cap)

abbrev accepted := acceptedWith answerLengthBound
abbrev balancedDivisibleRelation := balancedDivisibleRelationWith answerLengthBound

theorem relation_on_table_with (cap : ℕ → ℕ) {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (answer : Word) :
    balancedDivisibleRelationWith cap (rationalInstanceBits v) answer ↔
      ∃ x : Fin n → Fin m → ℚ, answer = rationalInstanceBits x ∧ isSolution v x ∧
        answer.length ≤ cap (rationalInstanceBits v).length := by
  have hvalid : validInstance (rationalInstanceBits v) := ⟨n, m, v, hn, rfl⟩
  rw [balancedDivisibleRelationWith, Optimization.PromiseTotalization.on_valid hvalid]
  constructor
  · rintro ⟨n', m', v', x, _, hword, hanswer, hgood, hlength⟩
    have hdec {a b : ℕ} (w : Fin a → Fin b → ℚ) :
        decodeRationalInstancePrefix (rationalInstanceBits w) = some ⟨a, b, (w, [])⟩ := by
      simpa using decodeRationalInstancePrefix_append w []
    have hsame := congrArg decodeRationalInstancePrefix hword
    rw [hdec, hdec] at hsame
    cases hsame
    exact ⟨x, hanswer, hgood, hlength⟩
  · rintro ⟨x, hanswer, hgood, hlength⟩
    exact ⟨n, m, v, x, hn, rfl, hanswer, hgood, hlength⟩

theorem relation_on_table {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (answer : Word) :
    balancedDivisibleRelation (rationalInstanceBits v) answer ↔
      ∃ x : Fin n → Fin m → ℚ, answer = rationalInstanceBits x ∧ isSolution v x ∧
        answer.length ≤ answerLengthBound (rationalInstanceBits v).length :=
  relation_on_table_with answerLengthBound hn v answer

theorem relation_empty_items_with (cap : ℕ → ℕ) (hcap : ∀ length, length ≤ cap length)
    {n : ℕ} (hn : 0 < n) (v : Fin n → Fin 0 → ℚ) :
    balancedDivisibleRelationWith cap (rationalInstanceBits v) (rationalInstanceBits v) := by
  obtain ⟨x, hx, hEF, hPO⟩ := exists_divisibleEFPO_empty (fun i g => (v i g : ℝ))
  have h : x = fun i g => (v i g : ℝ) := by
    funext i g
    exact Fin.elim0 g
  subst x
  exact (relation_on_table_with cap hn v _).mpr ⟨v, rfl, ⟨hx, hEF, hPO⟩, hcap _⟩

theorem relation_empty_items {n : ℕ} (hn : 0 < n) (v : Fin n → Fin 0 → ℚ) :
    balancedDivisibleRelation (rationalInstanceBits v) (rationalInstanceBits v) := by
  apply relation_empty_items_with answerLengthBound _ hn v
  intro length
  unfold answerLengthBound
  exact (Nat.le_succ _).trans
    (Nat.le_pow (by decide : 0 < 128))

end FairDivision.FE.MixedManna.DivisibleMembership
