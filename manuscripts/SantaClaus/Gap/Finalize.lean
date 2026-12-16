import Algorithms.SC.Compose
import SantaClaus.Gap.Numbering
import SantaClaus.Gap.RegularBudget

/-! Reduction to producing the numbered candidate targets. The same first
machine can feed either table writer without changing the order of growth
of the exponential time bound. -/
noncomputable section
namespace SantaClaus
open IncidenceList

/-- The preprocessor must emit actual targets and the threshold, with
the code length and choice counts checked for the given source. -/
def PreparesTargets : Prop :=
  ∃ (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383)
    (M : Machine) (B : ℝ), 0 < B ∧
    ∀ x : GapSource, GapValid x → x.K ^ x.d ≤ x.H →
      ∃ (p : CodePair) (J s L : ℕ) (G : QueryNetwork p J s L)
        (hn : NeZero J) (b : RegularBudget G x.d x.K x.H),
        p.Good ∧ (gapYes x ↔ G.hasZero) ∧
          letI : NeZero J := hn
          let t := G.indexTargets e u (G.largeD (regularBudgetBounds G b).1)
          Runs M (gapBits x) (pack [source t, natBits G.factor]) (2^(B*x.H))

def RendersTargets (f : WideNet → Word) : Prop :=
  ∃ (M : Machine) (C d : ℕ), ∀ (N : WideNet) (t : Targets N) (A : ℕ), N.separated →
    Runs M (pack [source t, natBits A]) (pack [f N, natBits A])
      ((C:ℝ)*((pack [source t, natBits A]).length+1:ℝ)^d)

-- uses: Runs.comp Runs.length_le Runs.mono
theorem renderTime {B : ℝ} (hB : 0 < B) (C d : ℕ) :
    ∃ K : ℝ, 2^60 ≤ K ∧ ∀ {M N : Machine} {x y z : Word} {H : ℕ}, 1 ≤ H →
      Runs M x y (2^(B*H)) → Runs N y z ((C:ℝ)*(y.length+1:ℝ)^d) →
      Runs (compose M N) x z (2^(K*H)) := by
  let D := 3 + C*2^d
  let K : ℝ := D + B*(d+1:ℕ)
  refine ⟨max (2^60) K, le_max_left _ _, ?_⟩
  intro M N x y z H hH hm hn
  apply (hm.comp hn).mono
  let T : ℝ := 2^(B*H)
  have ht : 1 ≤ T := Real.one_le_rpow (by norm_num) (by positivity)
  have ht' : 0 ≤ T := zero_le_one.trans ht
  have hy : (y.length:ℝ) ≤ T := hm.length_le
  have h1 : T ≤ T^(d+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ ht (show 1 ≤ d+1 by omega)
  have h2 : ((y.length:ℝ)+1)^d ≤ 2^d*T^(d+1) := by
    calc
      _ ≤ (2*T)^d := pow_le_pow_left₀ (by positivity) (by linarith only [hy, ht]) d
      _ = (2:ℝ)^d * T^d := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.le_succ d)) (by positivity)
  have hd : (D:ℝ) ≤ 2^(D:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show D < 2^D from Nat.lt_two_pow_self).le
  calc
    _ ≤ (D:ℝ) * T^(d+1) := by
      change T + y.length + 1 + _ ≤ _
      dsimp only [D]
      push_cast
      linarith only [ht, hy, h1, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg C)]
    _ ≤ 2^(D:ℝ) * T^(d+1) := mul_le_mul_of_nonneg_right hd (pow_nonneg ht' _)
    _ ≤ _ := by
      unfold T
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ K) (Nat.cast_nonneg H))
      unfold K
      have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg D)]

-- uses: renderTime regularGapOutput tableSeparated
theorem finalizeTargets (raw : PreparesTargets)
    {f : WideNet → Word} (emit : RendersTargets f) :
    ∃ (C : ℝ) (M : Machine), 0 < C ∧
      ∀ x : GapSource, GapValid x → x.K ^ x.d ≤ x.H →
      ∃ (N : WideNet) (A : ℕ), GapOutput x N.instanceSC A 1 C ∧
        SchedGap x N.splitNet.table A N.D ∧
        Runs M (gapBits x) (pack [f N, natBits A]) (2^(C*x.H)) := by
  obtain ⟨e,u,M,B,hB,first⟩ := raw
  obtain ⟨P,C,d,last⟩ := emit
  obtain ⟨K,hK,time⟩ := renderTime hB C d
  refine ⟨K, compose M P, lt_of_lt_of_le (by norm_num) hK, ?_⟩
  intro x hx hsize
  obtain ⟨p,J,s,L,G,hn,b,hp,heq,hM⟩ := first x hx hsize
  let : NeZero J := hn
  let hd := G.largeD (regularBudgetBounds G b).1
  let N := G.table (G.numbering e u) hd
  let t := G.indexTargets e u hd
  obtain ⟨ha, hs⟩ := regularGapOutput G b hp (G.numbering e u) heq hK
  refine ⟨N, G.factor, ha, hs, ?_⟩
  exact time hx.2.1 hM (last N t G.factor (G.tableSeparated _ _))

-- uses: finalizeTargets
theorem allocationOfTargets (raw : PreparesTargets)
    (emit : RendersTargets fun N => encode N.instanceSC) :
    ∃ (c C : ℝ) (M : Machine), 0 < c ∧ 0 < C ∧
      ∀ x : GapSource, GapValid x → x.K ^ x.d ≤ x.H →
      ∃ (I : Inst) (A : ℕ), GapOutput x I A c C ∧
        Runs M (gapBits x) (pack [encode I, natBits A]) ((2 : ℝ) ^ (C * x.H)) := by
  obtain ⟨C,M,hC,hM⟩ := finalizeTargets raw emit
  refine ⟨1,C,M,one_pos,hC,?_⟩
  intro x hx hsize
  obtain ⟨N,A,ha,_,hr⟩ := hM x hx hsize
  exact ⟨N.instanceSC,A,ha,hr⟩

-- uses: finalizeTargets
theorem schedulingOfTargets (raw : PreparesTargets)
    (emit : RendersTargets fun N => schedBits N.splitNet.table) :
    ∃ (c C : ℝ) (P : Machine), 0 < c ∧ 0 < C ∧
      ∀ x : GapSource, GapValid x → x.d = 3 → x.K ^ 3 ≤ x.H →
      ∃ (s : ScheduleInput) (A D : ℕ), SchedGap x s A D ∧
        (2 : ℝ) ^ (c * x.H / (x.K : ℝ) ^ 3) ≤ A ∧
        Runs P (gapBits x) (pack [schedBits s, natBits A]) ((2 : ℝ) ^ (C * x.H)) := by
  obtain ⟨C,M,hC,hM⟩ := finalizeTargets raw emit
  refine ⟨1,C,M,one_pos,hC,?_⟩
  intro x hx hd hsize
  obtain ⟨N,A,ha,hs,hr⟩ := hM x hx (by rwa [hd])
  refine ⟨N.splitNet.table,A,N.D,hs,?_,hr⟩
  rw [← hd]
  exact ha.2.2.2.2.2.1

end SantaClaus
