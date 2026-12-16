import SantaClaus.Applications.CompressionInput
import SantaClaus.Applications.CompressionBounds
import SantaClaus.Applications.CompressionSearch

/-! Random words, lifted tests and the good seeds for a fixed raw input. -/
noncomputable section
namespace SantaClaus.Compression
open PrimeCompression
open scoped Classical

def modulus (w : Word) := Nat.fromBitsLE w + 1

def matrix (d m : ℕ) (w : Word) : LinearCompression.Seed d m :=
  fun i j => w[j.val+d*i.val]?.getD false

namespace Raw
variable (r : Raw)

def coins := if r.tag = 2 then (r.budget+4)*r.d else seedBits r.budget

def query (seed w : Word) (j : ℕ) :=
  if r.tag = 2 then xorQuery r.k r.q r.naturals (Nat.fromBitsLE r.target) w
    (matrix r.d (r.budget+4) seed)
  else intQuery r.k r.q r.integers (signed r.target) w (modulus seed) j

def lucky (seed : Word) : Prop :=
  if r.tag = 2 then matrix r.d (r.budget+4) seed ∈
    linear r.k r.q r.d r.naturals (Nat.fromBitsLE r.target)
  else modulus seed ∈ safe r.k r.q r.integers (signed r.target)

-- uses: int_padded xor_padded
theorem query_padded (hk : 1 ≤ r.k) {seed : Word} (hs : seed.length = r.coins)
    (w : Word) (j : ℕ) (hj : j < r.k+1) : Padded r.k r.q r.degree (r.query seed w j) := by
  have hi := Nat.fromBitsLE_lt_pow_length seed
  rw [hs,coins] at hi
  rw [query,degree]
  split
  · exact xor_padded _ _ _ _ hk
  · rename_i h
    rw [ite_eq_right h] at hi
    exact int_padded _ _ _ hk (Nat.succ_pos _) (Nat.succ_pos _) hi (Nat.le_of_lt_succ hj)

-- uses: linear_query safe_query word_width
theorem query_exact {seed : Word} (h : r.lucky seed) (w : Word) :
    (∃ j < r.k+1, (r.query seed w j).yes) ↔
      possible (fun a : Pick r.k r.q => r.accepts a) w := by
  have h₀ : Nat.fromBitsLE r.target < 2^r.d :=
    (Nat.fromBitsLE_lt_pow_length _).trans_le (Nat.pow_le_pow_right (by decide) (by
      unfold d; omega))
  have h₁ (i j : ℕ) : r.naturals i j < 2^r.d :=
    (Nat.fromBitsLE_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (word_width r i j))
  by_cases ht : r.tag = 2
  · simp only [lucky,ht,↓reduceIte] at h
    simp only [query,accepts,ht,↓reduceIte]
    have he := linear_query h h₀ (fun i _ j _ => h₁ i j) w
    exact ⟨fun ⟨_,_,hj⟩ => he.mp hj,fun hh => ⟨0,Nat.succ_pos _,he.mpr hh⟩⟩
  · simp only [lucky,ht,↓reduceIte] at h
    simp only [query,accepts,ht,↓reduceIte]
    exact safe_query h w

end Raw

-- uses:
theorem sample {α : Type} {n : ℕ} {f : Word → α} (good : Finset α)
    (h : ∀ a ∈ good, ∃ v : Bits n, f (List.ofFn v) = a) :
    (good.card:ℝ) / 2^n ≤ eventProb n (fun w => f w ∈ good) := by
  let G := Finset.univ.filter fun v : Bits n => f (List.ofFn v) ∈ good
  have hl : good.card ≤ G.card := by
    apply le_trans _ (Finset.card_image_le (s := G) (f := fun v => f (List.ofFn v)))
    apply Finset.card_le_card
    intro a ha
    obtain ⟨v,rfl⟩ := h a ha
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
  unfold eventProb bitAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  dsimp only
  refine le_trans (b := ∑ _v ∈ G, (1:ℝ)) ?_ ?_
  · rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hl
  unfold G
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro b _
  by_cases hv : f (List.ofFn b) ∈ good <;> simp [hv]

-- uses: Enumeration.code_decode
theorem sample_int {n : ℕ} {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2^n) :
    ∃ v : Bits n, modulus (List.ofFn v) = m := by
  have he : Enumeration.code (Equiv.refl (Fin n)) (Enumeration.decode (Equiv.refl _) (m-1))
      = m-1 := Enumeration.code_decode _ (by omega)
  refine ⟨Enumeration.decode (Equiv.refl _) (m-1),?_⟩
  change Enumeration.code (Equiv.refl (Fin n)) (Enumeration.decode (Equiv.refl _) (m-1))
      +1 = m
  omega

-- uses:
theorem sample_matrix {d m : ℕ} (r : LinearCompression.Seed d m) :
    ∃ v : Bits (m*d), matrix d m (List.ofFn v) = r := by
  let e : Fin m × Fin d ≃ Fin (m*d) := finProdFinEquiv
  refine ⟨fun z => r (e.symm z).1 (e.symm z).2,?_⟩
  funext i j
  change (List.ofFn (fun z => r (e.symm z).1 (e.symm z).2))[(e (i,j)).val]?.getD false = _
  have hl : (e (i,j)).val <
      (List.ofFn (fun z => r (e.symm z).1 (e.symm z).2)).length := by
    rw [List.length_ofFn]
    exact (e (i,j)).isLt
  rw [List.getElem?_eq_getElem hl,List.getElem_ofFn]
  simp

set_option maxHeartbeats 750000 in
-- uses: sample sample_int sample_matrix linear_density safe_density PrimeCompression.preserve signed_width word_width
theorem Raw.lucky_probability (r : Raw) (hd : r.d ≤ 2^r.budget) :
    1/(2*(seedBits r.budget:ℝ)) ≤ eventProb r.coins r.lucky := by
  have weight (m n c : ℕ) (h : 2^n ≤ 2*m*c) :
      (2:ℝ)^n ≤ 2*(m:ℝ)*c := by exact_mod_cast h
  have ht : 1 ≤ seedBits r.budget := by unfold seedBits; omega
  have hh : 0 < (seedBits r.budget:ℝ) := by exact_mod_cast ht
  by_cases h : r.tag = 2
  · unfold lucky
    simp only [coins,h,↓reduceIte]
    refine le_trans ?_ (sample (n:=(r.budget+4)*r.d) (f:=matrix r.d (r.budget+4))
      (linear r.k r.q r.d r.naturals (Nat.fromBitsLE r.target)) (fun a _ => sample_matrix a))
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (2 * _)]
    have hv := linear_density r.k r.q r.d r.naturals (Nat.fromBitsLE r.target)
    simp only [LinearCompression.Seed,LinearCompression.Vec,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,← pow_mul,mul_comm r.d] at hv
    apply weight
    apply le_trans _ (Nat.mul_le_mul_right _ (show 2 ≤ 2*seedBits r.budget by omega))
    unfold budget
    omega
  · unfold lucky
    simp only [coins,h,↓reduceIte]
    refine le_trans ?_ (sample (n:=seedBits r.budget) (f:=modulus)
      (safe r.k r.q r.integers (signed r.target)) (fun _ hm =>
        sample_int (PrimeCompression.preserve hm).1 (PrimeCompression.preserve hm).2.1))
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (2 * _)]
    have hv := safe_density (k:=r.k) (q:=r.q) (u:=signed r.target) (v:=r.integers)
      (Nat.succ_pos _) ((signed_width _).trans ((show r.target.length ≤ r.d by
        unfold d; omega).trans hd)) (fun i _ j _ => (signed_width _).trans ((word_width r i j).trans hd))
    exact weight _ _ _ hv

end SantaClaus.Compression

