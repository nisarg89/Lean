import Algorithms.SC.PrimeCompression
import SantaClaus.Applications.CompressionRows

/-! Uniform integer list queries for every prefix of the recovered witness.
All modulus choices, including composite choices, give small ordinary
integer instances. Only clean seeds are used in the completeness proof. -/
noncomputable section
namespace SantaClaus.Compression
open PrimeCompression

variable {k q n : ℕ}

def value (v : ListCells.Values) (a : Pick k q) := ∑ i, v i.val (column (a i))

def safe (k q : ℕ) (v : ListCells.Values) (u : ℤ) :=
  clean (k*q) (fun a : Pick k q => value v a) u

def lift (u : ℤ) (m j : ℕ) : ℤ := u % m + (j:ℤ)*m

def intQuery (k q : ℕ) (v : ListCells.Values) (u : ℤ) (w : Word) (m j : ℕ) :=
  Source.sum (rows k q fun i z => v i (column (fixBit w i z)) % m) (lift u m j)

-- uses:
theorem difference (v : Fin k → ℤ) (u : ℤ) (hk : k ≤ n)
    (hu : u.natAbs.size ≤ 2^n) (hv : ∀ i, (v i).natAbs.size ≤ 2^n) :
    (u - ∑ i, v i).natAbs.size ≤ 2^(n+1) := by
  have ht : (∑ i, v i).natAbs ≤ k*2^(2^n) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (Nat.size_le.mp (hv i)).le))
  have hp : n < 2^n := Nat.lt_two_pow_self
  apply Nat.size_le.mpr
  calc
    _ ≤ _ := Int.natAbs_sub_le _ _
    _ < 2^(2^n)+k*2^(2^n) := Nat.add_lt_add_of_lt_of_le (Nat.size_le.mp hu) ht
    _ = (k+1)*2^(2^n) := by ring
    _ ≤ 2^n*2^(2^n) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2^(2^(n+1)) := by
      rw [← pow_add,Nat.pow_succ 2 n]
      exact Nat.pow_le_pow_right (by decide) (by omega)

-- uses: PrimeCompression.density difference pick_card Enumeration.code_lt
theorem safe_density {v : ListCells.Values} {u : ℤ} (hq : 1 ≤ q)
    (hu : u.natAbs.size ≤ 2^(k*q))
    (hv : ∀ i < k, ∀ j < 2^q, (v i j).natAbs.size ≤ 2^(k*q)) :
    2^seedBits (k*q) ≤ 2*seedBits (k*q)*(safe k q v u).card := by
  unfold safe
  apply density (pick_card k q).le
  intro a
  exact difference _ u (Nat.le_mul_of_pos_right _ hq) hu
    (fun i => hv i.val i.isLt _ (Enumeration.code_lt _ (a i)))

-- uses: PrimeCompression.preserve PrimeCompression.targets rows_iff
theorem safe_query {v : ListCells.Values} {u : ℤ} {m : ℕ} (h : m ∈ safe k q v u) (w : Word) :
    (∃ j < k+1, (intQuery k q v u w m j).yes) ↔
      possible (fun a : Pick k q => value v a = u) w := by
  obtain ⟨hm,_,he⟩ := preserve h
  let f := fun i (z : Bits q) => v i (column (fixBit w i z)) % m
  have eq (j : ℕ) : (intQuery k q v u w m j).yes ↔
      ∃ a : Pick k q, (∑ i, f i.val (a i)) = lift u m j := by
    simpa only [intQuery,Source.yes,List.sum_ofFn] using
      (rows_iff (k := k) f (fun l => l.sum = lift u m j))
  constructor
  · rintro ⟨j,hj,hj'⟩
    obtain ⟨a,ha⟩ := (eq j).mp hj'
    exact ⟨a,(he (force w a)).mp ((targets hm
      (fun i => v i.val (column (force w a i))) u).mpr ⟨⟨j,hj⟩,ha⟩)⟩
  · rintro ⟨a,ha⟩
    obtain ⟨j,hj⟩ := (targets hm (fun i => v i.val (column (force w a i))) u).mp
      ((he (force w a)).mpr ha)
    exact ⟨j.val,j.isLt,(eq _).mpr ⟨a,hj⟩⟩

-- uses:
theorem lift_size {m j : ℕ} (hm : 1 ≤ m) (hM : m ≤ 2^seedBits n) (hj : j ≤ k)
    (hk : k ≤ n) (u : ℤ) : (lift u m j).natAbs.size ≤ 6*n+8 := by
  have h : (0:ℤ) < m := by exact_mod_cast hm
  have hp : lift u m j < ((j:ℤ)+1)*m := by
    rw [lift,add_mul,one_mul,add_comm]
    exact add_lt_add_right (Int.emod_lt_of_pos _ h) _
  have hl : (lift u m j).natAbs < (j+1)*m := by
    have hz : 0 ≤ lift u m j :=
      add_nonneg (Int.emod_nonneg _ h.ne') (by positivity)
    have hc : ((lift u m j).natAbs:ℤ) = lift u m j := by omega
    rw [← hc] at hp
    exact_mod_cast hp
  apply Nat.size_le.mpr
  have hp' : j+1 ≤ 2^n := (hj.trans hk).trans_lt Nat.lt_two_pow_self
  apply hl.trans_le
  apply (Nat.mul_le_mul hp' hM).trans_eq
  rw [← pow_add, seedBits]
  congr 1
  omega

end SantaClaus.Compression

