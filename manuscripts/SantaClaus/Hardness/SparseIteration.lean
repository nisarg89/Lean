import SantaClaus.Hardness.SparseWires

/-! Capping the work stack makes the controller polynomial-time on arbitrary bit strings. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity

def space (j : ℕ) : ℕ :=
  3*((j+1)*(2*(128*(j + 16*(2*j+1)^3 + 1)^2)+1))+2

def clipped (f : Word → Word) (b : ℕ) (x : Word) : Word := (f x).take b

-- uses:
theorem space_fp {j : Word → ℕ} (hj : UnaryFn j) : UnaryFn (fun z => space (j z)) := by
  have one := UnaryFn.const 1
  have two := UnaryFn.const 2
  have c := (((two.mul hj).add one).pow_const 3)
  have t := (hj.add ((UnaryFn.const 16).mul c)).add one
  have node := (UnaryFn.const 128).mul (t.pow_const 2)
  exact ((UnaryFn.const 3).mul ((hj.add one).mul ((two.mul node).add one))).add two

-- uses:
theorem clipped_fp {F : Word → Word → Word} {n b : Word → ℕ} {u : Word → Word}
    (hF : (fun t => F (pairFst t) (pairSnd t)) ∈ FP)
    (hn : UnaryFn n) (hb : UnaryFn b) (hu : u ∈ FP) :
    (fun z => (clipped (F z) (b z))^[n z] (u z)) ∈ FP := by
  let turn (t : Word) := pair (pairFst t) (clipped (F (pairFst t)) (b (pairFst t)) (pairSnd t))
  let start (z : Word) := pair z (u z)
  have ht : turn ∈ FP := mem_FP_pair pairFst_mem_FP (take_mem_FP hF hb.lift)
  have hi : start ∈ FP := mem_FP_pair id_mem_FP hu
  have sim (z : Word) (k : ℕ) :
      turn^[k] (start z) = pair z ((clipped (F z) (b z))^[k] (u z)) := by
    induction k with
    | zero => rfl
    | succ k hk =>
      rw [Function.iterate_succ_apply', hk, Function.iterate_succ_apply']
      simp only [turn, pairFst_pair, pairSnd_pair]
  have width := (((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add
    (UnaryFn.const 2)).add (hb.add (UnaryFn.length hu))
  have short (z : Word) (k : ℕ) (_ : k ≤ (List.replicate (n z) true).length) :
      (turn^[k] (start z)).length ≤ (List.replicate
        (2 * z.length + 2 + (b z + (u z).length)) true).length := by
    rw [sim, pair_length, List.length_replicate]
    cases k with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply']
      simp only [clipped, List.length_take]
      omega
  apply mem_FP_of_eq (mem_FP_comp (iterate_mem_FP ht hi hn.mem_FP width.mem_FP short)
    pairSnd_mem_FP)
  intro z
  rw [Function.comp_apply, List.length_replicate, sim, pairSnd_pair]

-- uses:
theorem clipped_exact (f : Word → Word) (x : Word) (b k : ℕ)
    (h : ∀ i ≤ k, (f^[i] x).length ≤ b) :
    (clipped f b)^[k] x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (by omega))]
    have hk := h (k+1) le_rfl
    rw [Function.iterate_succ_apply'] at hk ⊢
    exact List.take_of_length_le hk

end SantaClaus.Sparse
