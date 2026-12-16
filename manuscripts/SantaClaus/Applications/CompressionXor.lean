import Algorithms.SC.LinearCompression
import SantaClaus.Applications.CompressionRows

/-! Binary linear compression and exact verification of XOR witnesses.
One hash is used for the target and every row at every restriction. -/
noncomputable section
namespace SantaClaus.Compression
open LinearCompression

abbrev Naturals := ℕ → ℕ → ℕ

variable {k q d m : ℕ}

def binary (d x : ℕ) : Bits d := fun j => x.testBit j.val

def parity (v : Naturals) (a : Pick k q) :=
  (List.ofFn fun i => v i.val (column (a i))).foldl Nat.xor 0

def linear (k q d : ℕ) (v : Naturals) (u : ℕ) :=
  clean (k*q+4) (fun a : Pick k q => binary d (parity v a)) (binary d u)

def shrink (r : LinearCompression.Seed d m) (x : ℕ) := column (hash r (binary d x))

def xorQuery (k q : ℕ) (v : Naturals) (u : ℕ) (w : Word) (r : LinearCompression.Seed d m) :=
  Source.xor (rows k q fun i z => shrink r (v i (column (fixBit w i z)))) (shrink r u)

-- uses: LinearCompression.density pick_card
theorem linear_density (k q d : ℕ) (v : Naturals) (u : ℕ) :
    Fintype.card (LinearCompression.Seed d (k*q+4))*15 ≤ (linear k q d v u).card * 16 := by
  apply LinearCompression.density
  rw [pick_card,pow_add]
  norm_num

-- uses:
theorem binary_zero (d : ℕ) : binary d 0 = 0 := by
  funext i
  simp [binary]
  rfl

-- uses:
theorem binary_xor (d x y : ℕ) : binary d (x ^^^ y) = binary d x + binary d y := by
  funext i
  simp [binary,Nat.testBit_xor,Bool.add_eq_xor]

-- uses: Enumeration.decode_code
theorem binary_column (v : Bits d) : binary d (column v) = v := by
  apply Eq.trans _ (Enumeration.decode_code (Equiv.refl _) v)
  funext i
  simp only [Enumeration.decode,Equiv.refl_apply,binary,column,
    Complexity.toBitsLE_eq_map_range,Nat.testBit_eq_decide_div_mod_eq]
  rw [List.getElem?_eq_getElem (by simp),List.getElem_map,List.getElem_range]
  rfl

-- uses:
theorem binary_inj {x y : ℕ} (hx : x < 2^d) (hy : y < 2^d) :
    binary d x = binary d y ↔ x = y := by
  refine ⟨fun he => ?_,fun he => by rw [he]⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < d
  · exact congrFun he ⟨j,h⟩
  · have hp : 2^d ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]

-- uses:
theorem xor_small {xs : List ℕ} (h : ∀ x ∈ xs, x < 2^d)
    {x : ℕ} (hx : x < 2^d) : xs.foldl Nat.xor x < 2^d := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
    exact ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
      (Nat.xor_lt_two_pow hx (h _ (List.mem_cons_self)))

-- uses: Enumeration.code_lt
theorem shrink_lt (r : LinearCompression.Seed d m) (x : ℕ) : shrink r x < 2^m := by
  exact Enumeration.code_lt _ _

-- uses: binary_xor binary_column LinearCompression.hash_add
theorem hash_fold (r : LinearCompression.Seed d m) (xs : List ℕ) (x y : ℕ)
    (hy : binary m y = hash r (binary d x)) :
    binary m ((xs.map (shrink r)).foldl Nat.xor y) =
      hash r (binary d (xs.foldl Nat.xor x)) := by
  induction xs generalizing x y with
  | nil => exact hy
  | cons z zs ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    apply ih
    change binary m (y ^^^ shrink r z) = hash r (binary d (x ^^^ z))
    rw [binary_xor,binary_xor,hash_add,hy]
    exact congrArg (_ + ·) (binary_column _)

-- uses: binary_zero binary_column binary_inj xor_small shrink_lt hash_fold
theorem shrink_eq (r : LinearCompression.Seed d m) (xs : List ℕ) (u : ℕ) :
    (xs.map (shrink r)).foldl Nat.xor 0 = shrink r u ↔
      hash r (binary d (xs.foldl Nat.xor 0)) = hash r (binary d u) := by
  have ha : (xs.map (shrink r)).foldl Nat.xor 0 < 2^m := by
    apply xor_small _ (by positivity)
    intro z hz
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
    exact shrink_lt r y
  have h₀ : binary m 0 = hash r (binary d 0) := by
    rw [binary_zero,binary_zero]
    funext i
    exact (dotProduct_zero _).symm
  rw [← binary_inj ha (shrink_lt r u),hash_fold r xs 0 0 h₀]
  exact iff_of_eq (congrArg (_ = ·) (binary_column _))

-- uses: rows_iff shrink_eq LinearCompression.preserve binary_inj xor_small Enumeration.code_lt
theorem linear_query {v : Naturals} {u : ℕ} {r : LinearCompression.Seed d (k*q+4)}
    (h : r ∈ linear k q d v u) (hu : u < 2^d)
    (hv : ∀ i < k, ∀ j < 2^q, v i j < 2^d) (w : Word) :
    (xorQuery k q v u w r).yes ↔ possible (fun a : Pick k q => parity v a = u) w := by
  let f := fun i (z : Bits q) => shrink r (v i (column (fixBit w i z)))
  apply (rows_iff (k := k) f (fun l => l.foldl Nat.xor 0 = shrink r u)).trans
  apply exists_congr
  intro a
  let l := List.ofFn fun i : Fin k => v i.val (column (force w a i))
  have small : parity v (force w a) < 2^d := by
    apply xor_small _ (by positivity)
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact hv _ i.isLt _ (Enumeration.code_lt _ _)
  have he : List.ofFn (fun i => f i.val (a i)) = l.map (shrink r) := by
    unfold l
    rw [List.map_ofFn]
    rfl
  rw [he]
  exact (shrink_eq r l u).trans
    ((LinearCompression.preserve h (force w a)).trans (binary_inj small hu))

end SantaClaus.Compression

