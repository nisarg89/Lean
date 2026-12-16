import Algorithms.SC.Clock
import Algorithms.SC.Unary
import Algorithms.SC.Compose

/-! Simulate all indexed trials, including each trial's setup time, at increasing
deadlines. Invalid or inconclusive trials may diverge or return no output. -/
noncomputable section
namespace SantaClaus
open Complexity

def raceSchedule (w : Word) : Word :=
  let j := (w.takeWhile id).length
  let p := Nat.unpair (j-2)
  searchInput (searchInput (w.drop (j+1)) p.2) p.1

theorem raceSchedule_fp : raceSchedule ∈ FP := by
  have j := UnaryFn.leadingTrueLength id_mem_FP
  obtain ⟨clock, trial⟩ := unary_unpair (j.sub (UnaryFn.const 2))
  have mk {f : Word → Word} {a : Word → ℕ} (h : f ∈ FP) (ha : UnaryFn a) :
      (fun w => searchInput (f w) (a w)) ∈ FP :=
    Cobham.appendFn_mem_FP ha.mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) h)
  exact mk (mk (drop_mem_FP id_mem_FP (j.add (UnaryFn.const 1))) trial) clock

theorem raceSchedule_exact (x : Word) (k t : ℕ) :
    raceSchedule (searchInput x (Nat.pair k t + 2)) =
      searchInput (searchInput x t) k := by
  let j := Nat.pair k t + 2
  have hl : ((searchInput x j).takeWhile id).length = j := by
    rw [searchInput,List.takeWhile_append_of_pos (by simp)]
    simp
  have hd : (searchInput x j).drop (j+1) = x := by
    rw [searchInput]
    rw [← show (List.replicate j true).length + 1 = j + 1 by simp, ← List.drop_drop,
      List.drop_left]
    rfl
  unfold raceSchedule
  rw [hl]
  simp only [hd,j,Nat.add_sub_cancel,Nat.unpair_pair]

private theorem race_bound (L t k : ℕ) (T : ℝ) (hk : (k : ℝ) ≤ T) :
    (L : ℝ) + (Nat.pair k t : ℝ) + 4 ≤ 5 * ((L : ℝ) + t + T + 1)^2 := by
  have h : Nat.pair k t ≤ (k+t)^2 + (k+t) := by
    unfold Nat.pair
    split <;> nlinarith
  have ht : (Nat.pair k t : ℝ) ≤ ((k : ℝ)+t)^2 + (k+t : ℝ) := by exact_mod_cast h
  have hh : (0 : ℝ) ≤ T := (Nat.cast_nonneg k).trans hk
  have hlt : ((k : ℝ)+t)^2 ≤ ((L : ℝ)+t+T)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℝ) ≤ L by positivity]) _
  linarith [show (0 : ℝ) ≤ L by positivity, sq_nonneg ((L : ℝ)+t+T)]

private theorem race_search_bound {L j : ℕ} {D A : ℝ} (C : ℕ)
    (hD : 1 ≤ D) (h : (L : ℝ) + j + 1 ≤ D)
    (hA : A ≤ (2*(C : ℝ)+5)*D) :
    searchTime L j A ≤ (4*(C : ℝ)+20)*D^2 := by
  have hj : (j : ℝ) ≤ D := by linarith [show (0 : ℝ) ≤ L by positivity]
  have hm : 3*((L : ℝ)+j+1)+2*A+4 ≤ (4*(C : ℝ)+17)*D := by linarith
  have hd : 0 < D := by linarith
  unfold searchTime
  have f := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j)
  have g := mul_le_mul_of_nonneg_right hj (show 0 ≤ (4*(C : ℝ)+17)*D by positivity)
  nlinarith only [f, g, hD, sq_nonneg (D-1)]

theorem deterministicRace (M : Machine) :
    ∃ (R : Machine) (C d : ℕ), ∀ (x : Word) (t : ℕ) (T : ℝ) (b : Bool),
      (∀ j y s, Runs M (searchInput x j) y s → y = [] ∨ y = [b]) →
      Runs M (searchInput x t) [b] T →
      Runs R x [b] ((C : ℝ) * (x.length + (t : ℝ) + T + 1)^d) := by
  classical
  obtain ⟨S,C,d,hS⟩ := runs_of_fp raceSchedule_fp
  let P := compose S (clockTrial M)
  refine ⟨sequentialSearch P, (4*C+20)*5^(2*(d+1)), 4*(d+1), ?_⟩
  intro x t T b hall ht
  obtain ⟨k,hk,hk'⟩ := ht
  let U := (x.length : ℝ) + t + T + 1
  let D := (5*U^2)^(d+1)
  let A := (2*(C : ℝ)+5)*D
  have hU : 1 ≤ U := by
    unfold U
    linarith [show (0 : ℝ) ≤ x.length by positivity, show (0 : ℝ) ≤ t by positivity,
      show (0 : ℝ) ≤ k by positivity]
  have hU' : 1 ≤ 5*U^2 := by nlinarith
  have hD : 1 ≤ D := one_le_pow₀ hU'
  have hD' : 5*U^2 ≤ D := le_self_pow₀ hU' (Nat.succ_ne_zero _)
  have hB : (x.length : ℝ) + (Nat.pair k t : ℝ) + 4 ≤ 5*U^2 := race_bound _ _ _ _ hk
  let ans (l : ℕ) :=
    clockAnswer M (searchInput x (Nat.unpair l).2) (Nat.unpair l).1
  have he : ∃ l, ans l = [b] := by
    refine ⟨Nat.pair k t, ?_⟩
    have hrun : Runs M (searchInput x t) [b] k := ⟨k, le_rfl, hk'⟩
    simp only [ans,Nat.unpair_pair,clockAnswer_of_halt hrun]
    rfl
  let j := Nat.find he
  have hj : j ≤ Nat.pair k t := Nat.find_min' he (by
    have hrun : Runs M (searchInput x t) [b] k := ⟨k, le_rfl, hk'⟩
    simp only [ans,Nat.unpair_pair,clockAnswer_of_halt hrun]
    rfl)
  have hj' : (j : ℝ) ≤ Nat.pair k t := by exact_mod_cast hj
  have trial (l : ℕ) (hl : l ≤ j) :
      Runs P (searchInput x (l+2)) (ans l) A := by
    let i := (Nat.unpair l).2
    let r := (Nat.unpair l).1
    have hrl : (r : ℝ) ≤ l := by exact_mod_cast Nat.unpair_left_le l
    have hlj : (l : ℝ) ≤ j := by exact_mod_cast hl
    have heq : raceSchedule (searchInput x (l+2)) = searchInput (searchInput x i) r := by
      simpa only [Nat.pair_unpair] using
        raceSchedule_exact x (Nat.unpair l).1 (Nat.unpair l).2
    have hlen : ((searchInput x (l+2)).length : ℝ)+1 ≤ 5*U^2 := by
      simp only [searchInput,List.length_append,List.length_cons,List.length_replicate]
      push_cast
      linarith
    have hp : (((searchInput x (l+2)).length : ℝ)+1)^d ≤ D :=
      (pow_le_pow_left₀ (by positivity) hlen _).trans (pow_le_pow_right₀ hU' (Nat.le_succ d))
    have hs : Runs S (searchInput x (l+2)) (searchInput (searchInput x i) r) (C*D) := by
      rw [← heq]
      exact (hS _).mono (mul_le_mul_of_nonneg_left hp (by positivity))
    apply (hs.comp (clockTrial_runs M (searchInput x i) r)).mono
    unfold A
    linarith [hs.length_le, show (0 : ℝ) ≤ x.length by positivity]
  have run : Runs (sequentialSearch P) x [b] (searchTime x.length (j+2) A) := by
    apply sequentialSearch_runs (by omega) (by simp)
    · intro l h₂ hl
      have hn : ans (l-2) ≠ [b] := Nat.find_min he (by change l-2 < j; omega)
      have hs : ans (l-2) = [] := (clockAnswer_sound (hall _)).resolve_right hn
      have hh := trial (l-2) (by omega)
      rwa [Nat.sub_add_cancel h₂, hs] at hh
    · have h := trial j le_rfl
      rwa [show ans j = [b] from Nat.find_spec he] at h
  apply run.mono
  apply le_trans (race_search_bound C hD (by push_cast; linarith) (le_refl A))
  change _ ≤ (((4*C+20)*5^(2*(d+1)) : ℕ) : ℝ) * U^(4*(d+1))
  unfold D
  push_cast
  rw [← pow_mul, mul_pow, ← pow_mul]
  ring_nf
  exact le_rfl

end SantaClaus
