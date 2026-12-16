import SantaClaus.Algorithm.ExchangeData
import SantaClaus.Appendix.RowWords
import Complexitylib.Classes.P.Iterate

/-! Polynomial binary residue computation for lifted list tests. The
zero modulus also reads a noncanonical seed as an ordinary integer. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity ExchangeTree.Writer
open scoped Classical

def stepBits (z : ℕ × ℕ × Word) :=
  pair (pair (ratBits z.1) (ratBits z.2.1)) z.2.2

def bitStep (b : Bool) (m x : ℕ) :=
  let t := b.toNat + 2*x
  if 0 < m ∧ m ≤ t then t-m else t

-- uses:
theorem step_correct (b : Bool) (m x : ℕ) :
    bitStep b m (x%m) = (b.toNat + 2*x) % m := by
  by_cases h : 0 < m
  · have rem : (b.toNat + 2*x) % m = (b.toNat + 2*(x%m)) % m := by
      rw [Nat.add_mod _ (2*x), Nat.mul_mod _ x, Nat.add_mod _ (2*(x%m)),
        Nat.mul_mod 2 (x%m),Nat.mod_mod]
    rw [rem,bitStep]
    have := Nat.mod_lt x h
    have : b.toNat ≤ 1 := by cases b <;> decide
    split
    · rename_i hc
      rw [Nat.mod_eq_sub_mod hc.2]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp [show m = 0 by omega,bitStep]

-- uses: ExchangeTree.Writer.Q.le ExchangeTree.Writer.Q.add ExchangeTree.Writer.P.choose
theorem step_writer (b : Bool) :
    Q stepBits (fun z => (bitStep b z.1 z.2.1 : ℚ)) := by
  have hm : Q stepBits (fun z => z.1) := by
    refine ⟨_,mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP,?_⟩
    intro a
    simp [stepBits]
  have hx : Q stepBits (fun z => z.2.1) := by
    refine ⟨_,mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP,?_⟩
    intro a
    simp [stepBits]
  have ht := (Q.const (b.toNat : ℚ)).add ((Q.const 2).mul hx)
  have hc := ((Q.const 0).lt hm).and (hm.le ht)
  refine (hc.choose (ht.sub hm) ht).congr ?_
  intro z
  have hp : (0 < (z.1:ℚ) ∧ z.1 ≤ (b.toNat:ℚ)+2*z.2.1) ↔
      (0 < z.1 ∧ z.1 ≤ b.toNat+2*z.2.1) := by norm_cast
  rw [bitStep]
  split_ifs with h1 h2 h2
  · rw [Nat.cast_sub h2.2]
    push_cast
    rfl
  · exact (h2 (hp.mp h1)).elim
  · exact (h1 (hp.mpr h2)).elim
  · push_cast
    rfl

-- uses: wordAsInteger_natBits
theorem state_size (t : Word) (m : ℕ) :
    (ratBits (Nat.fromBitsLE t % m : ℕ)).length ≤ 2*t.length+7 := by
  have hl := (Nat.mod_le (Nat.fromBitsLE t) m).trans_lt (Nat.fromBitsLE_lt_pow_length t)
  have hs : (natBits (Nat.fromBitsLE t % m)).length ≤ t.length := by
    rw [natBits,Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hl
  rw [← wordAsInteger_natBits]
  simp only [wordAsInteger,pack,List.flatMap_cons,List.flatMap_nil,frame,
    List.length_cons,List.length_nil,List.length_append,List.length_replicate]
  omega

-- uses: state_size step_writer step_correct
theorem reduce_fp {s : Word → Word} {m : Word → ℕ} (hs : s ∈ FP)
    (hl : ∀ z, (s z).length ≤ z.length) (hm : (fun z => ratBits (m z)) ∈ FP) :
    (fun z => ratBits (Nat.fromBitsLE (s z) % m z : ℕ)) ∈ FP := by
  choose f hf he using step_writer
  let g := fun z t => ratBits (Nat.fromBitsLE t % m z : ℕ)
  have step (b : Bool) (z t : Word) : g z (b::t) =
      f b (pair (pair (ratBits (m z)) (g z t)) t) := by
    change _ = f b (stepBits (m z,Nat.fromBitsLE t % m z,t))
    rw [he]
    change _ = ratBits (bitStep b (m z) (Nat.fromBitsLE t % m z) : ℚ)
    rw [step_correct]
    unfold g
    rw [Nat.fromBitsLE_cons]
    cases b <;> rfl
  have base (z : Word) : g z [] = ratBits 0 := by
    change ratBits (0 % m z : ℕ) = _
    simp
  exact recFold_mem_FP_of_bound (g := g) (hf false) (hf true) (constFn_mem_FP _)
    hm hs base (step false) (step true)
    (((PolyBound.const 2).mul PolyBound.id).add (PolyBound.const 7))
    (fun z t ht => (state_size t (m z)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (ht.length_le.trans (hl z))) _))

-- uses: reduce_fp
theorem natural_fp : (fun t => ratBits (Nat.fromBitsLE t)) ∈ FP := by
  have h := reduce_fp (m := fun _ => 0) id_mem_FP (fun _ => le_rfl)
    (constFn_mem_FP _)
  simpa only [id_eq,Nat.mod_zero] using h

variable {α : Type} {e t : α → Word} {m n : α → ℕ}

-- uses: natural_fp
theorem read_natural (ht : W e t) : Q e fun a => (Nat.fromBitsLE (t a) : ℚ) := by
  obtain ⟨u,hu,h⟩ := ht
  refine ⟨_,mem_FP_comp hu natural_fp,?_⟩
  intro a
  simp only [Function.comp_apply,h]

-- uses: ExchangeTree.Writer.W.field
theorem natural_bits (hm : Q e fun a => (m a : ℚ)) : W e fun a => natBits (m a) := by
  apply ((show W e _ from hm).field (N.const 1)).congr
  intro a
  rw [← wordAsInteger_natBits,wordAsInteger,fieldAt_pack _ _ (by simp)]
  rfl

-- uses: natural_fp reduce_fp natural_bits
theorem read_mod (hn : Q e fun a => (n a : ℚ)) (hm : Q e fun a => (m a : ℚ)) :
    Q e fun a => (n a % m a : ℕ) := by
  obtain ⟨u,hu,eu⟩ := natural_bits hn
  obtain ⟨v,hv,ev⟩ := natural_bits hm
  have h' := mem_FP_comp Cobham.sndBlock_mem_FP natural_fp
  have h := reduce_fp (s := pairFst) (m := fun z => Nat.fromBitsLE (pairSnd z))
    Cobham.fstBlock_mem_FP pairFst_length_le h'
  refine ⟨_,mem_FP_comp (mem_FP_pair hu hv) h,?_⟩
  intro a
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,eu,ev,natBits,Nat.fromBitsLE_bits]

end SantaClaus.Compression

