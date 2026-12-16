import SantaClaus.Hardness.SignedChunks
import Algorithms.SC.Sources
import Algorithms.SC.Frame

/-! The input integers can have many more bits than the local exponential
budget permits in unary. Read just the desired window of magnitude bits. -/
noncomputable section
namespace SantaClaus.DigitFP
open Complexity Finset

def Signed (f : Word → ℤ) : Prop :=
  ∃ a b : Word → ℕ, UnaryFn a ∧ UnaryFn b ∧ ∀ z, f z = (a z : ℤ) - b z

def magnitude (w : Word) (n j y : ℕ) :=
  cappedNat (((w.drop 1).drop (n*j)).take n) y

def chunk (w : Word) (n j y : ℕ) : ℤ :=
  if w[0]?.getD false then -(magnitude w n j y : ℤ) else magnitude w n j y

variable {f g : Word → ℤ} {n j y : Word → ℕ}

-- uses:
theorem split_bits (w : Word) (n : ℕ) : Nat.fromBitsLE w =
    Nat.fromBitsLE (w.take n) + 2^n * Nat.fromBitsLE (w.drop n) := by
  induction n generalizing w with
  | zero => simp; rfl
  | succ n ih =>
    cases w with
    | nil => simp; rfl
    | cons b w =>
      rw [List.take_succ_cons,List.drop_succ_cons,Nat.fromBitsLE_cons,Nat.fromBitsLE_cons,ih w,
        pow_succ]
      ring

-- uses: split_bits
theorem window (w : Word) (n : ℕ) :
    Nat.fromBitsLE (w.take n) = Nat.fromBitsLE w % 2^n ∧
    Nat.fromBitsLE (w.drop n) = Nat.fromBitsLE w / 2^n := by
  have h : Nat.fromBitsLE (w.take n) < 2^n :=
    (Nat.fromBitsLE_lt_pow_length _).trans_le (Nat.pow_le_pow_right (by decide)
      (by rw [List.length_take];exact min_le_left _ _))
  rw [split_bits w n,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

-- uses: window
theorem magnitude_eq (z : ℤ) (n j y : ℕ) (h : 2^n ≤ y) :
    magnitude (Source.intWord z) n j y = z.natAbs / (2^n)^j % 2^n := by
  simp only [magnitude,Source.intWord,List.drop_succ_cons,List.drop_zero,cappedNat,
    (window _ _).1,(window _ _).2,natBits,Nat.fromBitsLE_bits,Nat.pow_mul,
    min_eq_left ((Nat.mod_lt _ (by positivity : 0 < 2^n)).le.trans h)]

-- uses: magnitude_eq
theorem chunk_eq (z : ℤ) (n j y : ℕ) (h : 2^n ≤ y) :
    chunk (Source.intWord z) n j y = SignedChunks.digit (2^n) j z := by
  rw [chunk,magnitude_eq z n j y h]
  rcases lt_trichotomy z 0 with hz|hz|hz
  · simp [Source.intWord,hz,SignedChunks.digit,Int.sign_eq_neg_one_of_neg hz]
  · subst z
    simp [Source.intWord,SignedChunks.digit]
  · simp [Source.intWord,not_lt_of_ge hz.le,SignedChunks.digit,Int.sign_eq_one_of_pos hz]

-- uses:
theorem digit_neg (n j : ℕ) (x : ℤ) :
    SignedChunks.digit n j (-x) = -SignedChunks.digit n j x := by
  simp only [SignedChunks.digit,Int.sign_neg,Int.natAbs_neg,neg_mul]

-- uses:
theorem Signed.diff (hn : UnaryFn n) (hj : UnaryFn j) : Signed (fun z => (n z : ℤ) - j z) := by
  exact ⟨_,_,hn,hj,fun _ => rfl⟩

-- uses:
theorem Signed.ofNat (hn : UnaryFn n) : Signed (fun z => (n z : ℤ)) := by
  exact ⟨_,_,hn,UnaryFn.const 0,fun _ => by simp⟩

-- uses:
theorem Signed.neg (hf : Signed f) : Signed (fun z => -f z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  exact ⟨b,a,hb,ha,fun z => by simp only [he,neg_sub]⟩

-- uses:
theorem Signed.add (hf : Signed f) (hg : Signed g) : Signed (fun z => f z + g z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hk⟩ := hg
  refine ⟨_,_,ha.add hc,hb.add hd,fun z => ?_⟩
  simp only [he,hk,Nat.cast_add]
  ring

-- uses:
theorem Signed.mul (hn : UnaryFn n) (hf : Signed f) : Signed (fun z => (n z : ℤ) * f z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  refine ⟨_,_,hn.mul ha,hn.mul hb,fun z => ?_⟩
  simp only [he,Nat.cast_mul,mul_sub]

-- uses:
theorem Signed.ite {p : Word → Prop} [DecidablePred p] (hp : FPPred p)
    (hf : Signed f) (hg : Signed g) : Signed (fun z => if p z then f z else g z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hk⟩ := hg
  refine ⟨_,_,UnaryFn.ite hp ha hc,UnaryFn.ite hp hb hd,fun z => ?_⟩
  dsimp only
  split
  · exact he z
  · exact hk z

-- uses:
theorem Signed.sum {a : Word → ℕ → ℤ} (hn : UnaryFn n)
    (ha : Signed (fun z => a (pairFst z) (pairSnd z).length)) :
    Signed (fun z => ∑ i ∈ range (n z), a z i) := by
  obtain ⟨x,y,hx,hy,he⟩ := ha
  refine ⟨_,_,hn.sum hx,hn.sum hy,fun z => ?_⟩
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simpa only [pairFst_pair,pairSnd_pair,List.length_replicate] using
    he (pair z (List.replicate i true))

-- uses:
theorem Signed.eq (hf : Signed f) (hg : Signed g) : FPPred (fun z => f z = g z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hk⟩ := hg
  apply (FPPred.eq (ha.add hd) (hc.add hb)).of_iff
  intro z
  rw [he,hk]
  omega

-- uses: Signed.ofNat Signed.neg Signed.ite cappedNat_fp
theorem chunk_fp {w : Word → Word} (hw : w ∈ FP)
    (hn : UnaryFn n) (hj : UnaryFn j) (hy : UnaryFn y) :
    Signed (fun z => chunk (w z) (n z) (j z) (y z)) := by
  have h := Signed.ofNat (cappedNat_fp
    (take_mem_FP (drop_mem_FP (drop_mem_FP hw (UnaryFn.const 1)) (hn.mul hj)) hn) hy)
  exact Signed.ite (FPPred.getBit hw (UnaryFn.const 0)) h.neg h

end SantaClaus.DigitFP
