import SantaClaus.Hardness.Probe
import SantaClaus.Hardness.SweepBounds

/-! A fixed fallback group count suffices without a computable cutoff. -/
noncomputable section
namespace SantaClaus
open Complexity Filter
open scoped Classical

def Subpower (α : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, α n ≤ (n : ℝ)^ε

namespace Trial
variable {α : ℕ → ℝ} {both : Bool} (B : Builder)

def Ready (α : ℕ → ℝ) (E t k : ℕ) :=
  ∀ n : ℕ, E ≤ n → k ≤ B.C*n*t → α n ≤ (n:ℝ)^(1/(parameter (a := 6) B t:ℝ))

theorem ready (hs : Subpower α) :
    ∃ E, (∀ k, Ready B α E 1 k) ∧
      ∀ t, 1 ≤ t → ∀ᶠ k in atTop, Ready B α E t k := by
  have h (t : ℕ) (ht : 1 ≤ t) : ∃ N, ∀ n ≥ N,
      α n ≤ (n:ℝ)^(1/(parameter (a := 6) B t:ℝ)) := by
    have hp : 0 < parameter (a := 6) B t := accuracy_pos B.pos ht
    exact eventually_atTop.mp (hs _ (by positivity))
  obtain ⟨E,hE⟩ := h 1 le_rfl
  refine ⟨E,fun _ n hn _ => hE n hn,?_⟩
  intro t ht
  obtain ⟨N,hN⟩ := h t ht
  filter_upwards [eventually_ge_atTop (B.C*N*t)] with k hk
  intro n _ hn
  exact hN n (le_of_mul_le_mul_left (le_of_mul_le_mul_right (hk.trans hn) ht) B.pos)

def Active (α : ℕ → ℝ) (both : Bool) (E t : ℕ) (s : Source) (y : Word) :=
  (y = [] ∨ y = [decide s.yes]) ∧
    (t = 1 ∨ Ready B α E t s.k ∧ (s.yes ∨ both = true) → y = [decide s.yes])

def release (z : Word) :=
  let u := frameBody z
  let w := frameRest z
  if w.length = 0 then
    if (frameRest u).length = 0 ∨ cappedNat (frameBody u) 2 = 1 then [false] else []
  else w

theorem release_fp : release ∈ FP := by
  have h₁ := FPPred.eq (UnaryFn.length frameRest_fp) (UnaryFn.const 0)
  have h₂ := FPPred.eq (UnaryFn.length (mem_FP_comp frameBody_fp frameRest_fp)) (UnaryFn.const 0)
  have h₃ := FPPred.eq (cappedNat_fp (mem_FP_comp frameBody_fp frameBody_fp) (UnaryFn.const 2))
    (UnaryFn.const 1)
  exact h₁.ite_mem_FP ((h₂.or h₃).ite_mem_FP (constFn_mem_FP [false]) (constFn_mem_FP []))
    frameRest_fp

variable {E t : ℕ} {s : Source}

theorem ready_gap {n A : ℕ} (ht : 1 ≤ t) (hk : t ≤ s.k) (hv : 1 ≤ s.V)
    (hn : 1 ≤ n) (ha : 1 ≤ A)
    (hr : Ready B α E t s.k)
    (hl : (height (a := 6) B (fun _ => E) s t:ℝ) ≤ B.C * lg n)
    (hu : lg n ≤ B.C * (height (a := 6) B (fun _ => E) s t:ℝ))
    (hg : (height (a := 6) B (fun _ => E) s t:ℝ) ≤ B.C * lg A * (t:ℝ)^6) :
    2 * α n ≤ A := by
  let H := height (a := 6) B (fun _ => E) s t
  obtain ⟨hb,hres,_⟩ := budget_bounds (C₀ := B.C₀) (C := B.C) (a := 6) (e := E) hv ht hk
  obtain ⟨hE,hg'⟩ := margin B.pos ht hn ha hres hl hu hg
  have hlg : lg n ≤ n := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self : n < 2^n).le
  have hc : (s.k:ℝ) / t ≤ H := by
    have hf : (1:ℝ) ≤ B.C₀ := by exact_mod_cast B.first
    refine le_trans ?_ hb
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hf)
    exact le_trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (roundsLog_bounds hv).1) (by positivity))
      (le_max_left _ _)
  have h₁ := (div_le_iff₀ (by positivity : (0:ℝ) < t)).mp
    (hc.trans (hl.trans (mul_le_mul_of_nonneg_left hlg (by positivity))))
  have hα := hr n hE (by exact_mod_cast h₁)
  apply le_trans _ hg'
  exact mul_le_mul_of_nonneg_left (hα.trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))) (by norm_num)

theorem release_exact (h₀ : ∀ k, Ready B α E 1 k) (q : Question) (y : Word)
    (he : q.yes = s.yes) (hy : Reliable α both q y)
    (hg : Ready B α E t s.k → 2*α q.I.n ≤ q.A) :
    Active B α both E t s (release (frame (frame (natBits t) ++ q.word) ++ y)) := by
  have hw : q.word.length ≠ 0 := by simp [Question.word,pack,frame]
  have ht : cappedNat (natBits t) 2 = 1 ↔ t = 1 := by
    simp only [cappedNat,natBits,Nat.fromBitsLE_bits]
    omega
  simp only [release,(frame_split _ _).1,(frame_split _ _).2,hw,ht,false_or]
  have hq : y = [] ∨ y = [decide s.yes] := by simpa only [he] using hy.1
  have hc (h : Ready B α E t s.k) (hk : s.yes ∨ both = true) :
      y = [decide s.yes] := by
    rw [←he]
    exact hy.2 (hg h) (he.symm ▸ hk)
  rcases hq with rfl | rfl
  · have hn (hr : Ready B α E t s.k) : ¬(s.yes ∨ both = true) := by
      intro hh
      have := hc hr hh
      contradiction
    by_cases h : t = 1
    · have hf := hn (h.symm ▸ h₀ _)
      have hno : ¬s.yes := fun h => hf (.inl h)
      simp [Active,h,hno]
    · simp only [List.length_nil,ite_true,Active,h,false_or]
      exact ⟨.inl rfl,fun h => (hn h.1 h.2).elim⟩
  · simp [Active]

theorem release_call (h₀ : ∀ k, Ready B α E 1 k) (ht : 1 ≤ t) (hk : t ≤ s.k)
    (hv : 1 ≤ s.V) (hd : s.a = 6)
    {w : Word} (hw : Result s B.C t (height (a := 6) B (fun _ => E) s t) w)
    {M : Machine} {C d : ℕ} (run : ∀ q : Question, ∃ y, Runs M q.word y
      (C * (q.word.length + 1 : ℝ)^d) ∧ Reliable α both q y) :
    ∃ y, Runs (skipEmpty M) w y (C * (w.length + 1 : ℝ)^d + 1) ∧
      Active B α both E t s (release (frame (frame (natBits t) ++ w) ++ y)) := by
  rcases hw with ⟨rfl,hn⟩ | ⟨I,A,rfl,hI,hm,ha,hA,hsize,hg,hy,hn⟩
  · refine ⟨[],(skipEmpty_nil M).mono (le_add_of_nonneg_left (by positivity)),?_⟩
    simp only [release,(frame_split _ _).1,(frame_split _ _).2]
    simp [Active,hn]
  let q : Question := ⟨I,A,s.yes,hI,hm,ha,hA,hy,hn⟩
  obtain ⟨y,run,hrs⟩ := run q
  have hw : q.word ≠ [] := by simp [Question.word,pack,frame]
  rw [hd] at hg
  exact ⟨y,run.skipEmpty hw,release_exact B h₀ q y rfl hrs (fun hr =>
    ready_gap B ht hk hv I.hn ha hr (hsize .agents).1 (hsize .agents).2 hg)⟩

end Trial
end SantaClaus
