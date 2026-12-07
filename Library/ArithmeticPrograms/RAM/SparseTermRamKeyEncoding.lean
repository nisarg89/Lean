import ArithmeticPrograms.RAM.SparseTermListCompPolyBridge
import Lax109476Proofs.RamRationalArrays
import Mathlib.Data.Nat.Digits.Defs

/-!
# One-word encoding of bounded sparse monomial keys

For a fixed exponent cap `E`, a `d`-variable monomial is stored as the
base-`max 2 (E+1)` numeral of its `d` exponents. Thus each raw sparse term
occupies one key word and one canonical rational triple. Distinct terms may
share a key: coefficient lookup adds their rational coefficients.

This file states the exact array representation and proves that the packed
word comparison agrees with monomial equality on bounded inputs. It does not
claim a RAM cost for constructing the packed words.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp
open Lax109476Proofs.RamRationalArrays

/-- The radix exceeds every exponent under the cap and is at least two. -/
def sparseKeyBase (E : ℕ) : ℕ := max 2 (E + 1)

theorem sparseKeyBase_gt_one (E : ℕ) : 1 < sparseKeyBase E := by
  unfold sparseKeyBase
  omega

theorem sparseKeyBase_gt_exponent (E e : ℕ) (he : e ≤ E) :
    e < sparseKeyBase E := by
  unfold sparseKeyBase
  omega

/-- A fixed-width positional code. Its width is at most `d` times the
binary width of the radix; unlike an opaque `Encodable` code, this bound
follows directly from `code < base^d`. -/
def sparseKeyCode {d : ℕ} (E : ℕ) (m : Fin d →₀ ℕ) : ℕ :=
  Nat.ofDigits (sparseKeyBase E) (List.ofFn fun i : Fin d => m i)

def SparseMonomialBound {d : ℕ} (E : ℕ) (m : Fin d →₀ ℕ) : Prop :=
  ∀ i : Fin d, m i ≤ E

def SparseKeyBound {d : ℕ} (E : ℕ) (xs : List (SparseTerm d)) : Prop :=
  ∀ t ∈ xs, SparseMonomialBound E t.1

theorem sparseKeyCode_lt_pow {d : ℕ} (E : ℕ) (m : Fin d →₀ ℕ)
    (hm : SparseMonomialBound E m) :
    sparseKeyCode E m < (sparseKeyBase E) ^ d := by
  have hdigits :
      Nat.ofDigits (sparseKeyBase E)
        (List.ofFn fun i : Fin d => m i) <
      (sparseKeyBase E) ^ (List.ofFn fun i : Fin d => m i).length := by
    apply Nat.ofDigits_lt_base_pow_length (sparseKeyBase_gt_one E)
    intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' (fun j : Fin d => m j) x).mp hx
    exact sparseKeyBase_gt_exponent E (m i) (hm i)
  simpa [sparseKeyCode] using hdigits

/-- The packed word has at most `d * size(base)` binary digits. The radix
and `d` are explicit input parameters, so this is a polynomial width bound. -/
theorem sparseKeyCode_size_le {d : ℕ} (E : ℕ) (m : Fin d →₀ ℕ)
    (hm : SparseMonomialBound E m) :
    (sparseKeyCode E m).size ≤ (sparseKeyBase E).size * d := by
  apply Nat.size_le.mpr
  calc
    sparseKeyCode E m < (sparseKeyBase E) ^ d :=
      sparseKeyCode_lt_pow E m hm
    _ ≤ (2 ^ (sparseKeyBase E).size) ^ d := by
      gcongr
      exact le_of_lt (Nat.lt_size_self (sparseKeyBase E))
    _ = 2 ^ ((sparseKeyBase E).size * d) := by rw [pow_mul]

/-- Bounded finite exponent vectors have injective packed codes. -/
theorem sparseKeyCode_inj_of_bound {d : ℕ} (E : ℕ)
    (m n : Fin d →₀ ℕ)
    (hm : SparseMonomialBound E m)
    (hn : SparseMonomialBound E n)
    (hcode : sparseKeyCode E m = sparseKeyCode E n) : m = n := by
  have hdigits :
      List.ofFn (fun i : Fin d => m i) =
        List.ofFn (fun i : Fin d => n i) := by
    apply Nat.ofDigits_inj_of_len_eq (sparseKeyBase_gt_one E)
    · simp
    · intro x hx
      obtain ⟨i, rfl⟩ :=
        (List.mem_ofFn' (fun j : Fin d => m j) x).mp hx
      exact sparseKeyBase_gt_exponent E (m i) (hm i)
    · intro x hx
      obtain ⟨i, rfl⟩ :=
        (List.mem_ofFn' (fun j : Fin d => n j) x).mp hx
      exact sparseKeyBase_gt_exponent E (n i) (hn i)
    · simpa [sparseKeyCode] using hcode
  have hfun : (fun i : Fin d => m i) = (fun i : Fin d => n i) :=
    List.ofFn_injective hdigits
  exact Finsupp.ext (fun i => congrFun hfun i)

theorem sparseKeyCode_eq_iff {d : ℕ} (E : ℕ)
    (m n : Fin d →₀ ℕ)
    (hm : SparseMonomialBound E m)
    (hn : SparseMonomialBound E n) :
    sparseKeyCode E m = sparseKeyCode E n ↔ m = n := by
  constructor
  · exact sparseKeyCode_inj_of_bound E m n hm hn
  · intro h
    exact congrArg (sparseKeyCode E) h

/-- One key word per raw sparse term, in the same order as the coefficient
triples. -/
def sparseKeyWords {d : ℕ} (E : ℕ) (xs : List (SparseTerm d)) : List ℕ :=
  xs.map (fun t => sparseKeyCode E t.1)

@[simp] theorem sparseKeyWords_length {d : ℕ} (E : ℕ)
    (xs : List (SparseTerm d)) :
    (sparseKeyWords E xs).length = xs.length := by
  simp [sparseKeyWords]

theorem sparseKeyWords_getD {d : ℕ} (E : ℕ)
    (xs : List (SparseTerm d)) (i : ℕ) (hi : i < xs.length) :
    (sparseKeyWords E xs).getD i 0 = sparseKeyCode E xs[i].1 := by
  simpa [sparseKeyWords] using
    (Lax109476Proofs.RamRationalArrays.map_getD
      (fun t : SparseTerm d => sparseKeyCode E t.1) xs i hi)

/-- The RAM state has aligned packed-key and canonical rational-coefficient
arrays. Loading element `i` from both layouts reads the same raw term. -/
def SparseTermsRepresented {d : ℕ} (keyArray coeffBase : String)
    (E : ℕ) (xs : List (SparseTerm d)) (σ : Env) : Prop :=
  σ.arrs keyArray = sparseKeyWords E xs ∧
    Represents coeffBase (xs.map Prod.snd) σ

/-- The semantic query by packed key sums all matching coefficients;
the scan still counts duplicates and cancellation. -/
def encodedSparseCoefficient {d : ℕ} (E : ℕ) (key : Fin d →₀ ℕ) :
    List (SparseTerm d) → ℚ
  | [] => 0
  | t :: rest =>
      if sparseKeyCode E t.1 = sparseKeyCode E key then
        t.2 + encodedSparseCoefficient E key rest
      else
        encodedSparseCoefficient E key rest

/-- The one-word key comparison preserves the existing counted coefficient
scan on every bounded term list. -/
theorem encodedSparseCoefficient_eq_counted {d : ℕ} (E : ℕ)
    (key : Fin d →₀ ℕ) (xs : List (SparseTerm d))
    (hxs : SparseKeyBound E xs) (hkey : SparseMonomialBound E key) :
    encodedSparseCoefficient E key xs = (countedSparseCoefficient key xs).1 := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
      have ht : SparseMonomialBound E t.1 := hxs t (by simp)
      have hrest : SparseKeyBound E rest := by
        intro u hu
        exact hxs u (by simp [hu])
      by_cases hMatch:t.1=key
      all_goals simp [encodedSparseCoefficient,countedSparseCoefficient,
        sparseKeyCode_eq_iff E t.1 key ht hkey,hMatch,ih hrest]

/-- The packed-key scan therefore returns exactly the coefficient of the
original CompPoly polynomial, after its stored sparse map is copied to a raw
term list. -/
theorem encodedSparseCoefficient_compPoly {d : ℕ} (E : ℕ)
    (p : CPoly.CMvPolynomial d ℚ) (key : Fin d →₀ ℕ)
    (hxs : SparseKeyBound E (sparseTermsOfCompPoly p))
    (hkey : SparseMonomialBound E key) :
    encodedSparseCoefficient E key (sparseTermsOfCompPoly p) =
      (CPoly.fromCMvPolynomial p).coeff key := by
  rw [encodedSparseCoefficient_eq_counted E key _ hxs hkey,
    countedSparseCoefficient_compPoly]

end FairDivision.FE
