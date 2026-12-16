import Mathlib

/-! Simultaneous avoidance of prime collisions and bounded residue targets
for signed integer sums. The sample uses all bit strings of a fixed length.
No primality test is part of the reduction. -/
noncomputable section
namespace SantaClaus.PrimeCompression

def seedBits (n : ℕ) := 5*n+8

def forbidden {ι : Type*} [Fintype ι] (f : ι → ℤ) (u : ℤ) : Finset ℕ :=
  Finset.univ.biUnion fun i => (u-f i).natAbs.primeFactors

def clean {ι : Type*} [Fintype ι] (n : ℕ) (f : ι → ℤ) (u : ℤ) :=
  (2^seedBits n:ℕ).primesLE \ forbidden f u

theorem primes (d : ℕ) (hd : 1 ≤ d) :
    2^d ≤ d * (2^d:ℕ).primesLE.card + (d+1) := by
  have htwo : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  have hx : (1:ℝ) < (↑(2^d:ℕ):ℝ) := by exact_mod_cast htwo
  have pi := (div_le_iff₀ (Real.log_pos hx)).mp (Chebyshev.pi_ge (2^d))
  have step : (↑(2^d:ℕ):ℝ) + 1 ≤ (2:ℝ)^(d+1) := by
    rw [pow_succ]
    push_cast at hx ⊢
    linarith
  have lg := Real.log_le_log (by positivity) step
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at lg
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at pi
  rw [Nat.primesLE_card_eq_primeCounting]
  have h : (↑(2^d:ℕ):ℝ) ≤ (d:ℝ)*Nat.primeCounting (2^d)+(d+1) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
    push_cast at lg ⊢
    linarith only [pi,lg]
  exact_mod_cast h

theorem overhead (n : ℕ) :
    2 * seedBits n * (2^(2*n+1) + 2) ≤ 2 ^ seedBits n := by
  have hn : n < 2^n := Nat.lt_two_pow_self
  have hd : seedBits n ≤ 8*2^n := by unfold seedBits; omega
  have he : 2^(2*n+1)+2 ≤ 4*2^(2*n) := by
    rw [pow_succ]
    have : 1 ≤ 2^(2*n) := NeZero.one_le
    omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) he).trans
  calc
    _ = 2^(3*n+6) := by rw [show 3*n+6 = n+2*n+6 by omega,pow_add,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold seedBits; omega)

theorem divisors (z : ℤ) : z.natAbs.primeFactors.card ≤ z.natAbs.size := by
  by_cases h : z.natAbs = 0
  · simp [h]
  have h₁ : 2^z.natAbs.primeFactors.card ≤ ∏ p ∈ z.natAbs.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd _)
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((h₁.trans h₂).trans_lt (Nat.size_le.mp le_rfl))).le

variable {ι : Type*} [Fintype ι] {n : ℕ} {f : ι → ℤ} {u : ℤ}

-- uses: primes overhead divisors
theorem density (hc : Fintype.card ι ≤ 2^n)
    (hd : ∀ i, (u-f i).natAbs.size ≤ 2^(n+1)) :
    2^seedBits n ≤ 2*seedBits n*(clean n f u).card := by
  let d := seedBits n
  have hd' : 1 ≤ d := by unfold d seedBits; omega
  have bad : (forbidden f u).card ≤ 2^(2*n+1) := by
    apply (Finset.card_biUnion_le_card_mul _ _ (2^(n+1))
      (fun i _ => (divisors (u-f i)).trans (hd i))).trans
    rw [Finset.card_univ]
    exact (Nat.mul_le_mul_right _ hc).trans_eq (by rw [← pow_add]; congr 1; omega)
  have cut : (2^d:ℕ).primesLE.card ≤ (clean n f u).card + 2^(2*n+1) :=
    (Finset.card_le_card_sdiff_add_card (t := forbidden f u)).trans
      (Nat.add_le_add_left bad _)
  have pl := (primes d hd').trans (Nat.add_le_add_right (Nat.mul_le_mul_left d cut) _)
  have extra : 2*d*(2^(2*n+1)+2) ≤ 2^d := overhead n
  change 2^d ≤ 2*d*(clean n f u).card
  nlinarith only [pl,extra,hd']

theorem preserve {q : ℕ} (h : q ∈ clean n f u) :
    1 ≤ q ∧ q ≤ 2^seedBits n ∧ ∀ i, (f i ≡ u [ZMOD q]) ↔ f i = u := by
  obtain ⟨hq,hbad⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hq
  refine ⟨hp.pos,hle,fun i => ⟨?_,fun e => e ▸ Int.ModEq.refl _⟩⟩
  intro he
  by_contra hne
  apply hbad
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Nat.mem_primeFactors.mpr
    ⟨hp,Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp he),
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))⟩⟩

theorem targets {k q : ℕ} (hq : 0 < q) (v : Fin k → ℤ) (target : ℤ) :
    ((∑ i, v i) ≡ target [ZMOD q]) ↔
    ∃ j : Fin (k+1), (∑ i, v i % q) = target % q + (j.val:ℤ)*q := by
  let z := ∑ i, v i % q
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have sum : z ≡ ∑ i, v i [ZMOD q] :=
    Int.ModEq.sum fun _ _ => Int.emod_emod _ _
  rw [show ((∑ i, v i) ≡ target [ZMOD q]) ↔ z ≡ target [ZMOD q] from
    ⟨fun h => sum.trans h, fun h => sum.symm.trans h⟩]
  constructor
  · intro h
    have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ => Int.emod_nonneg _ hq'.ne'
    have hu : z ≤ k*(q:ℤ) := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun i =>
        fun _ => (Int.emod_lt_of_pos (v i) hq').le)
    have he := Int.emod_add_ediv_mul z q
    have hv : z / q ≤ (k:ℤ) := by
      apply le_of_mul_le_mul_right _ hq'
      linarith [Int.emod_nonneg z hq'.ne']
    have hp := Int.ediv_nonneg hz hq'.le
    refine ⟨⟨(z/q).toNat,by omega⟩,?_⟩
    change z = target % q + ((z/q).toNat:ℤ)*q
    rw [Int.toNat_of_nonneg hp,← show z % q = target % q from h]
    exact he.symm
  · rintro ⟨j,h⟩
    change z = _ at h
    change z % q = target % q
    rw [h,mul_comm (j.val:ℤ),Int.add_mul_emod_self_left,Int.emod_emod]

end SantaClaus.PrimeCompression
