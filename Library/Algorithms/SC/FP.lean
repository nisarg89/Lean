import Algorithms.SC.TMSimulation
import Complexitylib.Classes.P.Defs

/-! Source-matched solver bridge from Complexitylib FP to the stream machine. -/
namespace SantaClaus

private theorem global_budget {T : ℕ → ℕ} {d : ℕ} (h : Complexity.BigO T (· ^ d)) :
    ∃ C : ℕ, ∀ n, 2 * n + 3 * T n + 4 ≤ C * (n + 1) ^ (d + 1) := by
  obtain ⟨c, N, hN⟩ := Complexity.BigO.exists_nat_bound h
  let B := ∑ i ∈ Finset.range N, T i
  refine ⟨2 + 3 * (c + B) + 4, fun n => ?_⟩
  let p := (n + 1) ^ (d + 1)
  have h1 : n + 1 ≤ p := by
    change n + 1 ≤ (n + 1) ^ (d + 1)
    exact Nat.le_self_pow (Nat.succ_ne_zero d) (n + 1)
  have hT : T n ≤ (c + B) * p := by
    rcases le_or_gt N n with hn|hn
    · refine (hN n hn).trans (Nat.mul_le_mul (by omega) ?_)
      exact (Nat.pow_le_pow_left (Nat.le_succ n) d).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d))
    · have hB : T n ≤ B := Finset.single_le_sum (f := T) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hn)
      exact hB.trans ((show B ≤ c + B by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
  change _ ≤ (2 + 3 * (c + B) + 4) * p
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3]
  omega


theorem runs_of_fp {f : Word → Word} (hf : f ∈ Complexity.FP) :
    ∃ (M : Machine) (C d : ℕ), ∀ x : Word,
      Runs M x (f x) ((C : ℝ) * (x.length + 1 : ℝ) ^ d) := by
  obtain ⟨d, n, tm, T, htime, hbound⟩ := hf
  obtain ⟨C, hC⟩ := global_budget hbound
  refine ⟨fromTM tm, C, d + 1, fun x => ?_⟩
  obtain ⟨c, t, ht, hr, hhalt, hout⟩ := htime x
  apply (runs_fromTM hr hhalt hout).mono
  have hle : 2 * x.length + 3 * t + 4 ≤ C * (x.length + 1) ^ (d + 1) :=
    le_trans (by omega) (hC x.length)
  exact_mod_cast hle

theorem poly_of_fp {X : Type} {enc : X → Word} {post : X → Word → Prop}
    {f : Word → Word} (hf : f ∈ Complexity.FP) (h : ∀ x, post x (f (enc x))) :
    Poly enc post := by
  obtain ⟨M, C, d, hm⟩ := runs_of_fp hf
  exact ⟨M, C, d, fun x => ⟨_, hm (enc x), h x⟩⟩

end SantaClaus
