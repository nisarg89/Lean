import SantaClaus.Algorithm.RationalEstimate
import SantaClaus.Algorithm.ExchangeProgram
import ArithmeticPrograms.RAM.RationalHeight

/-! Height growth of rational messages. At a given good, one pass involves
the children of one node only. In particular the growth factor per pass
does not depend on the number of goods. -/
noncomputable section
namespace SantaClaus.Estimate
open ExchangeTree EF1FPO.V5RamSize

variable {ι : Type} {s : ExchangeInput} {B C : ℕ}

def PairBound (b : ℕ) (v : DualNumber ℚ) : Prop := Height b v.fst ∧ Height b v.snd

def RowBound (b : ℕ) (r : Row s) : Prop :=
  Height b r.value ∧ ∀ g, PairBound b (r.load g)

theorem RowBound.mono {v : Row s} (h : RowBound B v) (hbc : B ≤ C) : RowBound C v := by
  exact ⟨h.1.mono hbc, fun g => ⟨(h.2 g).1.mono hbc, (h.2 g).2.mono hbc⟩⟩

theorem signed_sum (S : Finset ι) (f : ι → ℚ) (hf : ∀ i, Height B (f i)) :
    Height ((B+1)*S.card) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Height]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ]
    exact ((hf i).add ih).mono (by omega)

theorem keep_bound {p : ℚ} {v : DualNumber ℚ} (hb : 1 ≤ B) (hp : Height B p)
    (hv : PairBound B v) : PairBound (4*B) (keepMoment p v) := by
  have ho : Height 0 1 := by simp [Height]
  exact ⟨(ho.add (hp.mul (hv.1.sub ho))).mono (by omega), (hp.mul hv.2).mono (by omega)⟩

theorem pair_prod (S : Finset ι) (v : ι → DualNumber ℚ) (h : ∀ i, PairBound B (v i)) :
    PairBound ((B+B*S.card+1)*S.card) (∏ i ∈ S, v i) := by
  classical
  unfold PairBound
  rw [fst_prod, snd_prod]
  have ho : Height B 1 := by simp [Height, Nat.one_le_pow]
  constructor
  · exact (height_prod S _ (fun i _ => (h i).1)).mono (Nat.mul_le_mul_right _ (by omega))
  · apply signed_sum
    intro i
    apply (h i).2.mul
    apply height_prod
    intro j _
    split
    · exact ho
    · exact (h j).1

theorem pair_mul {v w : DualNumber ℚ} (hv : PairBound B v) (hw : PairBound C w) :
    PairBound (2*B+2*C+1) (v*w) := by
  exact ⟨(hv.1.mul hw.1).mono (by omega), ((hv.1.mul hw.2).add (hv.2.mul hw.1)).mono (by omega)⟩

theorem growth {n : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ B) :
    B + (B+B+1)*n + 1 ≤ n^10*B ∧
      2*B + 2*((4*B+4*B*n+1)*n)+1 ≤ n^10*B := by
  have hn' : 0 < n := by omega
  have h₁ : B ≤ n*B := Nat.le_mul_of_pos_left _ hn'
  have h₂ : n ≤ n*B := Nat.le_mul_of_pos_right _ hb
  have h₃ : n*B ≤ n^2*B := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_of_pos_left _ hn')
  have h₄ : 256*(n^2*B) ≤ n^10*B := by
    rw [show (10 : ℕ) = 8+2 by decide, pow_add, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 8)
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hb]

theorem join_bound {v : Row s} {p : Agent s → ℚ} {c : Agent s → Row s}
    (hb : 1 ≤ B) (hv : RowBound B v) (hp : ∀ i, Height B (p i))
    (hc : ∀ i, RowBound B (c i)) :
    RowBound (s.I.n^10*B) (join v p c) := by
  have hg := growth s.hn hb
  constructor
  · have h := signed_sum Finset.univ (fun i => p i * (c i).value)
      (fun i => (hp i).mul (hc i).1)
    simp only [Agent, Finset.card_univ, Fintype.card_fin] at h
    exact (hv.1.add h).mono hg.1
  · intro g
    have h := pair_prod Finset.univ (fun i => keepMoment (p i) ((c i).load g))
      (fun i => keep_bound hb (hp i) ((hc i).2 g))
    simp only [Agent, Finset.card_univ, Fintype.card_fin] at h
    have m := pair_mul (hv.2 g) h
    exact ⟨m.1.mono hg.2, m.2.mono hg.2⟩

variable {T : History s → ExchangeTree.Flow s} {A : Parts s} {p : Coins s}

def InitialBound (T : History s → ExchangeTree.Flow s) (A : Parts s) (p : Coins s) (b : ℕ) :=
  1 ≤ b ∧ ∀ u : History s, u.length ≤ s.h →
    RowBound b (seed T A p u) ∧ ∀ i, Height b (p u i)

theorem rows_bound (h : InitialBound T A p B) (k : ℕ)
    (u : History s) (hu : u.length ≤ s.h) :
    RowBound ((s.I.n^10)^k*B) (rows T A p k u) := by
  have hn : 0 < s.I.n := lt_of_lt_of_le (by decide) s.hn
  have hl (t : ℕ) : B ≤ (s.I.n^10)^t*B := Nat.le_mul_of_pos_left B (by positivity)
  induction k generalizing u with
  | zero => simpa [rows] using (h.2 u hu).1
  | succ k ih =>
    rw [rows]
    split
    · rename_i hi
      rw [pow_succ', Nat.mul_assoc]
      apply join_bound (h.1.trans (hl k)) ((h.2 u hu).1.mono (hl k))
        (fun i => ((h.2 u hu).2 i).mono (hl k))
      intro i
      exact ih (i :: u) (by simp only [List.length_cons]; exact hi.2)
    · exact (h.2 u hu).1.mono (hl _)

theorem count_lower (n h : ℕ) : n^h ≤ Layout.count n h := by
  induction h with
  | zero => simp [Layout.count]
  | succ h ih =>
    rw [pow_succ, Layout.count]
    exact (Nat.mul_le_mul_right _ ih).trans (Nat.le_add_right _ _)

theorem bounded (h : InitialBound T A p B) (k : ℕ) (hk : k ≤ s.h)
    (u : History s) (hu : u.length ≤ s.h) :
    RowBound ((Layout.count s.I.n s.h)^10 * B) (rows T A p k u) := by
  apply (rows_bound h k u hu).mono
  apply Nat.mul_le_mul_right
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by have := s.hn; omega) hk).trans
    (count_lower _ _)) 10

theorem bits_bound {q : ℚ} (h : Height B q) : (ratBits q).length ≤ 4*B+9 := by
  have size (x : ℕ) (hx : x ≤ 2^B) : x.size ≤ B + 1 :=
    Nat.size_le.mpr (hx.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self B)))
  have hn := size _ h.1
  have hd := size _ h.2
  simp [ratBits, pack, frame, natBits, Nat.size_eq_bits_len]
  omega

theorem bits_height (q : ℚ) : Height (ratBits q).length q := by
  constructor <;> apply le_of_lt <;> apply Nat.size_le.mp <;>
    simp [ratBits, pack, frame, natBits, Nat.size_eq_bits_len] <;> omega

end SantaClaus.Estimate
