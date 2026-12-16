import Algorithms.SC.WordDeadline
import Algorithms.SC.Frame

/-! The word driver as a source of fresh, uniformly distributed finite tapes. -/
namespace SantaClaus
noncomputable section
open Complexity
open scoped ENNReal

def paddedBits (n : ℕ) (bits : Word) := bits ++ List.replicate (n - bits.length) false
def bitAverage (n : ℕ) (f : Word → ℝ) :=
  (∑ b : Fin n → Bool, f (List.ofFn b)) / (2 : ℝ)^n

theorem paddedBits_fp {n : Word → ℕ} {b : Word → Word} (hn : UnaryFn n) (hb : b ∈ FP) :
    (fun z => paddedBits (n z) (b z)) ∈ FP := by
  exact Cobham.appendFn_mem_FP hb ((hn.sub (UnaryFn.length hb)).replicate_mem_FP false)

theorem paddedBits_length {n j : ℕ} (h : j < 2^n) : (paddedBits n (natBits j)).length = n := by
  have hl : (natBits j).length ≤ n := by
    rw [natBits,Nat.size_eq_bits_len]
    exact Nat.size_le.mpr h
  rw [paddedBits,List.length_append,List.length_replicate,Nat.add_sub_of_le hl]

-- uses: drawRead_bits paddedBits_length
theorem paddedBits_bijective (n : ℕ) :
    ∃ e : Fin (2^n) ≃ (Fin n → Bool), ∀ j, List.ofFn (e j) = paddedBits n (natBits j.val) := by
  have exist (w : Word) (k : ℕ) (h : w.length = k) :
      ∃ b : Fin k → Bool, List.ofFn b = w := by
    subst k
    exact ⟨w.get,List.ofFn_get w⟩
  choose f hf using fun j : Fin (2^n) => exist _ _ (paddedBits_length j.isLt)
  have hz (k : ℕ) : drawRead 0 (List.replicate k false) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      exact ih
  have he (j : Fin (2^n)) : drawRead 0 (List.ofFn (f j)).reverse = j.val := by
    rw [hf,paddedBits,List.reverse_append,List.reverse_replicate]
    unfold drawRead
    rw [List.foldl_append]
    change drawRead (drawRead 0 (List.replicate _ false)) (natBits j.val).reverse = _
    rw [hz,drawRead_bits]
  have hi : Function.Injective f := by
    intro i j h
    exact Fin.ext (by rw [← he i,← he j,h])
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by simp⟩
  exact ⟨Equiv.ofBijective f hb,hf⟩

-- uses: paddedBits_bijective
theorem bitAverage_eq (n : ℕ) (f : Word → ℝ) :
    bitAverage n f = (∑ j ∈ Finset.range (2^n), f (paddedBits n (natBits j))) / (2 : ℝ)^n := by
  obtain ⟨e,he⟩ := paddedBits_bijective n
  rw [bitAverage,← Equiv.sum_comp e (fun b => f (List.ofFn b)),Finset.sum_range]
  simp_rw [he]

theorem bitAverage_append (n m : ℕ) (f : Word → ℝ) :
    bitAverage (n+m) f = bitAverage n (fun b => bitAverage m (fun c => f (b++c))) := by
  let e : ((Fin n → Bool) × (Fin m → Bool)) ≃ (Fin (n+m) → Bool) := Fin.appendEquiv n m
  have hl (b : Fin n → Bool) (c : Fin m → Bool) :
      List.ofFn (e (b,c)) = List.ofFn b ++ List.ofFn c := by
    rw [List.ofFn_add]
    change List.ofFn (fun i => Fin.append b c (Fin.castAdd m i)) ++
      List.ofFn (fun i => Fin.append b c (Fin.natAdd n i)) = _
    simp
  unfold bitAverage
  rw [← Equiv.sum_comp e (fun b => f (List.ofFn b)), Fintype.sum_prod_type,
    pow_add,div_mul_eq_div_div_swap]
  simp_rw [hl,div_eq_mul_inv,Finset.sum_mul]

-- uses: bitAverage_eq paddedBits_length
theorem WordRule.tape {M : Machine} {k n : ℕ} {x s : Word} {p v : ℝ}
    {fee : Word → ℝ≥0∞} {R : Word → ℝ≥0∞ → Prop}
    (hp : 0 ≤ p) (h : wordComplete M x (driverAsk (2^k) s) n)
    (W : Word → ℝ) (hw : ∀ b, b.length = k → 0 ≤ W b)
    (hr : ∀ j < 2^k, R (driverReply j s) (ENNReal.ofReal (W (paddedBits k (natBits j)))))
    (hv : p * (requestCost x s (2^k) n + 2*drawClock (2^k) + (3*k + 4) : ℕ) +
      bitAverage k W ≤ v) : WordRule M (ENNReal.ofReal p) fee R x (ENNReal.ofReal v) := by
  let a := fun j => W (paddedBits k (natBits j))
  let b := fun j => ENNReal.ofReal (a j)
  let P := ENNReal.ofReal p
  have ha (j : ℕ) (hj : j ∈ Finset.range (2^k)) : 0 ≤ a j :=
    hw _ (paddedBits_length (Finset.mem_range.mp hj))
  have hb : 0 ≤ bitAverage k W := by
    rw [bitAverage_eq]
    exact div_nonneg (Finset.sum_nonneg ha) (by positivity)
  have he : ENNReal.ofReal (bitAverage k W) = (∑ j ∈ Finset.range (2^k), b j) / (↑(2^k:ℕ) : ℝ≥0∞) := by
    rw [bitAverage_eq,ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg ha,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  have hcost (j : ℕ) (hj : j ∈ Finset.range (2^k)) :
      replyCost (2^k) j ≤ 3*k+4 := by
    have hl : (natBits j).length ≤ k := by
      rw [natBits,Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (Finset.mem_range.mp hj)
    rw [replyCost,Nat.clog_pow _ _ Nat.one_lt_two]
    omega
  let u := P * (↑(3*k+4 : ℕ) : ℝ≥0∞)
  have hu : (∑ j ∈ Finset.range (2^k), (P * replyCost (2^k) j + b j)) / (↑(2^k:ℕ) : ℝ≥0∞) ≤
      u + ENNReal.ofReal (bitAverage k W) := by
    rw [he,Finset.sum_add_distrib,ENNReal.add_div]
    apply add_le_add_left
    have hs : ∑ j ∈ Finset.range (2^k), P * replyCost (2^k) j ≤
        ∑ _ ∈ Finset.range (2^k), u := Finset.sum_le_sum fun j hj =>
      mul_le_mul_right (Nat.cast_le.mpr (hcost j hj)) P
    refine (ENNReal.div_le_div_right hs _).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm,ENNReal.mul_div_cancel_right
      (by positivity) (by finiteness)]
  refine WordRule.ask h (by positivity) b hr (le_trans ?_ (ENNReal.ofReal_le_ofReal hv))
  rw [ENNReal.ofReal_add (by positivity) hb,ENNReal.ofReal_mul hp,ENNReal.ofReal_natCast,
    continuationCharge]
  apply le_trans (add_le_add le_rfl (add_le_add le_rfl hu))
  simp only [u,P,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end SantaClaus
