import SantaClaus.Hardness.CliqueRead
import SantaClaus.Hardness.Sweep

/-! Grid graphs, including the empty input. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity EqualityMachine Filter
open scoped Classical

abbrev Grid := Σ n : ℕ, Fin (n*n) → Fin (n*n) → Bool

def gridWord (x : Grid) := (Source.grid x.1 x.2).bits
def grid (x : Grid) := if x.1 = 0 then Source.clique (tiny true) else Source.grid x.1 x.2
def gridWidth (x : Grid) := max 2 (x.1*x.1)

theorem grid_yes (x : Grid) : (grid x).yes ↔ (Source.grid x.1 x.2).yes := by
  rcases x with ⟨k,e⟩
  dsimp only [grid]
  split
  · rename_i h
    subst k
    exact iff_of_true ((tiny_yes true).mpr rfl)
      ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · rfl

theorem grid_length (x : Grid) : x.1 ≤ (gridWord x).length ∧
    (gridWord x).length ≤ 128*(gridWidth x)^2 := by
  rcases x with ⟨k,e⟩
  change k ≤ (pack [natBits 5,natBits k,CliqueProgram.matrix e]).length ∧
    (pack [natBits 5,natBits k,CliqueProgram.matrix e]).length ≤ 128*(max 2 (k*k))^2
  simp only [pack_length,matrix_length,show (pack []).length = 0 by rfl]
  have hk : k ≤ k*k := by nlinarith
  have hV : k*k ≤ max 2 (k*k) := le_max_right _ _
  have hW : 2 ≤ max 2 (k*k) := le_max_left _ _
  have h₂ := Nat.pow_le_pow_left hV 2
  constructor <;> nlinarith [nat_length k,nat_length 5]

theorem grid_range (x : Grid) : max 1 x.1 ≤ (grid x).k ∧
    (grid x).k ≤ x.1+2 ∧ 1 ≤ (grid x).V ∧ (grid x).V ≤ gridWidth x := by
  unfold grid gridWidth
  split
  · rename_i h
    simp [h,tiny,Source.k,Source.V]
  · rename_i h
    have hx : 1 ≤ x.1 := by omega
    exact ⟨(max_eq_right hx).le,Nat.le_add_right _ _,Nat.mul_pos hx hx,le_max_right _ _⟩

theorem grid_read : Nonempty (Read gridWord grid (fun x => (grid x).k) 6) := by
  let bit (w : Word) := if kRead w = 0 then (Source.clique (tiny true)).bits else w
  let n (w : Word) := if kRead w = 0 then 2 else kRead w
  let V (w : Word) := if kRead w = 0 then 2 else kRead w * kRead w
  have hk := fixed_fp.2.1
  have he := FPPred.eq hk (UnaryFn.const 0)
  have hb : bit ∈ FP := he.ite_mem_FP (constFn_mem_FP _) id_mem_FP
  have hn : UnaryFn n := UnaryFn.ite he (UnaryFn.const 2) hk
  have hv : UnaryFn V := UnaryFn.ite he (UnaryFn.const 2) (hk.mul hk)
  have hk' (x : Grid) : kRead (gridWord x) = x.1 := by
    simp only [kRead,show fieldAt (gridWord x) 1 = natBits x.1 from fieldAt_pack _ 1 (by simp)]
    exact cappedNat_bits ((grid_length x).1.trans (Nat.le_succ _))
  have hn' (x : Grid) : n (gridWord x) = (grid x).k := by
    simp only [n,hk',grid]
    split <;> rfl
  refine ⟨⟨bit,n,V,n,hb,hn,hv,hn,?_,hn',?_,hn',?_,?_,
    fun x => (grid_range x).2.2.1,
    fun x => (le_max_left _ _).trans (grid_range x).1,fun _ => le_rfl⟩⟩
  · intro x
    simp only [bit,hk',grid]
    split <;> rfl
  · intro x
    simp only [V,hk',grid]
    split <;> rfl
  · intro x
    unfold grid
    split <;> rfl
  · intro x
    unfold grid
    split
    · exact .inr (.inl ⟨_,rfl,le_rfl⟩)
    · exact .inr (.inr ⟨_,_,rfl⟩)

theorem grid_fast
    (h : Fast gridWord (fun x => (grid x).yes) Sigma.fst gridWidth (fun _ => True)) :
    GridFast := by
  obtain ⟨M,f,_,hlim,run⟩ := h
  let F (n : ℕ) := lg (max 2 (n*n) : ℕ) * f n
  refine ⟨M,F,?_,?_⟩
  · have h₂ : Tendsto (fun k : ℕ => 2*(f k / k)) atTop (nhds 0) := by
      simpa using hlim.const_mul 2
    apply h₂.congr'
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hlog : 1 ≤ lg k := by
      rw [←Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk)
    have hpos : lg k ≠ 0 := by linarith
    have hL : lg ((max 2 (k*k) : ℕ):ℝ) = 2*lg k := by
      rw [max_eq_right (by nlinarith : 2 ≤ k*k),←pow_two,Nat.cast_pow]
      unfold lg
      rw [Real.log_pow]
      push_cast
      ring
    unfold F
    rw [hL]
    have hk' : (k:ℝ) ≠ 0 := by positivity
    field_simp
  · intro k e
    let x : Grid := ⟨k,e⟩
    refine ⟨_,(run x trivial).mono ?_,decide_eq_true_iff.trans (grid_yes x)⟩
    change (gridWidth x:ℝ)^f k ≤ (2:ℝ)^(lg (gridWidth x) * f k)
    have hx : (0:ℝ) < gridWidth x := by unfold gridWidth; positivity
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      show (2:ℝ)^lg (gridWidth x) = gridWidth x from
        Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hx]

end SantaClaus.Trial
