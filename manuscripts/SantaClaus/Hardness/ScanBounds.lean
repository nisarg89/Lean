import FairDivision.SC.Model
import SantaClaus.Hardness.ScanControl
import Algorithms.SC.Poly
import Algorithms.SC.RatioLog
import Algorithms.SC.Search
import Algorithms.SC.LeadingBits
import Algorithms.SC.Output

/-! Generalized inverse, exact integer test and uniform search controls. -/
noncomputable section
namespace SantaClaus
open Filter Topology

def LogEvaluator (α : ℕ → ℝ) : Prop :=
  Poly (fun n : ℕ+ => List.replicate n.val true)
    (fun n w => w = natBits ⌈lg (α n.val)⌉₊)

def UpperEvaluator (α : ℕ → ℝ) : Prop :=
  Poly (fun n : ℕ+ => List.replicate n.val true)
    (fun n w => ∃ q : ℚ, w = ratBits q ∧ α n.val ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * α n.val)

def satRate (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  (lg n ^ 4 / lg (2 * α n)) ^ (1 / 3 : ℝ)

def firstCrossing (α : ℕ → ℝ) (x : ℝ) : ℕ :=
  sInf {n : ℕ | 2 ≤ n ∧ x ≤ satRate α n}

def LogBound (α : ℕ → ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, lg (α n) ≤ C * f n

def PowerFactor (α : ℕ → ℝ) (ε : ℝ) : Prop :=
  LogBound α (fun n => lg n ^ (1 - ε))

def VariableSaving : Prop :=
  ∃ (M : Machine) (C d : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
    ∀ (v : ℕ) (cs : List (List (Fin v × Bool))), (∀ c ∈ cs, c.length ≤ 3) →
      let s := SATInput.cnf v cs
      Decision M (satBits s) (satYes s)
        ((2 : ℝ) ^ (C * (v : ℝ)^ρ) * ((satBits s).length + 1 : ℝ)^d)

/-- Compute a factor-two upper estimate of n^e in polynomial time on binary input. -/
def PowerRounding (e : ℝ) : Prop :=
  Poly (fun n : ℕ+ => natBits n.val) (fun n w => ∃ m : ℕ,
    w = natBits m ∧ (n.val : ℝ)^e ≤ m ∧ (m : ℝ) ≤ 2 * (n.val : ℝ)^e)

def ListTime (s : Source) (ε : ℝ) (C : ℕ) : ℝ :=
  let a := (s.a : ℝ)
  (s.V : ℝ)^C * (2 : ℝ) ^ (C * s.x ^ (a / (a+ε)))

def ListBounds (M : Machine) (s : Source) (ε : ℝ) (C : ℕ) : Prop :=
  Decision M s.bits s.yes (ListTime s ε C) ∧
  Decision M s.bits s.yes ((s.V : ℝ)^C * (2 : ℝ) ^ (C * (s.k : ℝ)^((s.a : ℝ)/ε)))

-- uses:
theorem firstCrossing_spec {α : ℕ → ℝ} (hf : Factor α)
    (hp : ∃ d : ℕ, ∀ n : ℕ, 1 ≤ n → α n ≤ ((n : ℝ) + 1)^d) (x : ℝ) :
    2 ≤ firstCrossing α x ∧ x ≤ satRate α (firstCrossing α x) := by
  obtain ⟨d, hd⟩ := hp
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((max x 0)^3 * (1 + 2 * (d : ℝ))))
  obtain ⟨hk₁, hk₂⟩ := max_lt_iff.mp hk
  have hk' : 1 ≤ k := by exact_mod_cast hk₁.le
  have hn : 2 ≤ (2 : ℕ)^k := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk'
  have hα := hf (2^k) (by omega)
  have hpα := hd (2^k) (by omega)
  push_cast at hpα
  have ht : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpos : 0 < lg (2 * α (2^k)) :=
    div_pos (Real.log_pos (by linarith)) h₂
  have hlg : lg (2 * α (2^k)) ≤ (1 + 2 * d) * (k : ℝ) := by
    have hpow : 2 * α (2^k) ≤ (2 : ℝ)^(1 + (k + 1) * d) := by
      rw [pow_add, pow_one, pow_mul, pow_succ]
      exact mul_le_mul_of_nonneg_left
        (hpα.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)) (by norm_num)
    apply (div_le_iff₀ h₂).mpr
    apply (Real.log_le_log (by linarith) hpow).trans
    rw [Real.log_pow]
    apply mul_le_mul_of_nonneg_right _ h₂.le
    push_cast
    nlinarith
  have hc : (max x 0)^3 ≤ (k : ℝ)^4 / lg (2 * α (2^k)) := by
    apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ (max x 0)^3 * ((1 + 2 * d) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlg (by positivity)
      _ ≤ (k : ℝ)^2 := by
        rw [← mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_right hk₂.le (by positivity)
      _ ≤ _ := pow_le_pow_right₀ hk₁.le (by decide)
  apply Nat.sInf_mem (s := {n : ℕ | 2 ≤ n ∧ x ≤ satRate α n})
  refine ⟨2^k, hn, ?_⟩
  have hlgk : lg ((↑((2 : ℕ)^k)) : ℝ) = k := by
    simp only [lg, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ h₂.ne']
  unfold satRate
  rw [hlgk]
  have h := Real.rpow_le_rpow (by positivity) hc (by norm_num : 0 ≤ ((3 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at h
  simpa only [one_div, Nat.cast_ofNat] using (le_max_left x 0).trans h

-- uses:
theorem firstCrossing_le {α : ℕ → ℝ} {x : ℝ} {n : ℕ} (hn : 2 ≤ n) (h : x ≤ satRate α n) :
    firstCrossing α x ≤ n := by
  exact Nat.sInf_le (s := {m : ℕ | 2 ≤ m ∧ x ≤ satRate α m}) ⟨hn, h⟩

-- uses:
theorem roundPower_ceil {e : ℝ} (he : 0 ≤ e) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^e ≤ (⌈(n : ℝ)^e⌉₊ : ℝ) ∧ (⌈(n : ℝ)^e⌉₊ : ℝ) ≤ 2 * (n : ℝ)^e := by
  have ht := Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) he
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans ht)]⟩


/-- An integer logarithm returned by either evaluator, before adding one. -/
def ScanEstimate (a : ℝ) (m : ℕ) : Prop :=
  lg (2*a) ≤ (m : ℝ) + 1 ∧ (m : ℝ) + 1 ≤ 3 * lg (2*a)

def scanStop (K N : ℕ) (g : ℕ → ℕ) : ℕ :=
  sInf {y : ℕ | 2 ≤ y ∧ ScanPass K N y (g y)}

def scanGroups (C N j : ℕ) : ℕ := (C*N + j - 1) / j

def scanConstant (C : ℕ) : ℕ := C * (2*C)^4

-- uses:
theorem scanEstimate_of_upper {a q : ℝ} (ha : 1 ≤ a) (hl : a ≤ q) (hu : q ≤ 2*a) :
    ScanEstimate a ⌈lg q⌉₊ := by
  have hab : 0 < a := by linarith
  have hq := hab.trans_le hl
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hlog : lg (2*a) = 1 + lg a := by
    change Real.logb 2 (2*a) = 1 + Real.logb 2 a
    rw [Real.logb_mul (by norm_num) hab.ne', Real.logb_self_eq_one h₂]
  have h₀ : 0 ≤ lg a := Real.logb_nonneg h₂ ha
  have h₁ : lg a ≤ lg q := (Real.logb_le_logb h₂ hab hq).mpr hl
  have h₂' : lg q ≤ lg (2*a) := (Real.logb_le_logb h₂ hq (by positivity)).mpr hu
  have h₃ := Nat.ceil_lt_add_one (h₀.trans h₁)
  have h₄ := Nat.le_ceil (lg q)
  constructor <;> linarith

-- uses:
theorem scanLogBounds {y : ℕ} (hy : 2 ≤ y) :
    1 ≤ Nat.log 2 y ∧ (Nat.log 2 y : ℝ) ≤ lg y ∧ lg y ≤ 2 * (Nat.log 2 y : ℝ) := by
  have hj : 1 ≤ Nat.log 2 y := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (by omega : y ≠ 0)).mpr (by simpa using hy)
  have hfloor : ⌊lg y⌋₊ = Nat.log 2 y := by
    simpa [Real.logb, lg] using Real.natFloor_logb_natCast 2 y
  have h₀ : 0 ≤ lg y := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast show 1 ≤ y by omega)
  have h₁ : (1 : ℝ) ≤ Nat.log 2 y := by exact_mod_cast hj
  refine ⟨hj, ?_, ?_⟩
  · rw [← hfloor]
    exact Nat.floor_le h₀
  · have h := Nat.lt_floor_add_one (lg y)
    rw [hfloor] at h
    linarith

-- uses:
theorem scanGroups_bound {C N j m : ℕ} (hC : 1 ≤ C) (hj : 1 ≤ j) (hjN : j ≤ N)
    (hpass : scanConstant C * N^3 * (m+1) ≤ j^4) :
    let t := scanGroups C N j
    1 ≤ t ∧ t ≤ N ∧ t^4 ≤ N ∧ C*N ≤ j*t ∧ C*t^4*(m+1) ≤ N := by
  let t := scanGroups C N j
  have hN : 1 ≤ N := hj.trans hjN
  have hCN : N ≤ C*N := by simpa using Nat.mul_le_mul_right N hC
  have hlo : C*N ≤ j*t := by
    have hdiv : C*N + j - 1 ≤ t*j + j - 1 :=
      (Nat.div_le_iff_le_mul hj).mp (le_refl t)
    rw [Nat.mul_comm j]
    omega
  have ht : 1 ≤ t := by
    by_contra! h
    have : t = 0 := by omega
    rw [this, Nat.mul_zero] at hlo
    omega
  have hhi : t*j ≤ 2*C*N := by
    have hdiv : t*j ≤ C*N + j - 1 := Nat.div_mul_le_self _ _
    rw [Nat.mul_assoc]
    omega
  have hmass : C*t^4*(m+1) ≤ N := by
    apply Nat.le_of_mul_le_mul_right (c := (2*C)^4 * N^3) _ (by positivity)
    calc
      _ = t^4 * (scanConstant C * N^3 * (m+1)) := by unfold scanConstant; ring
      _ ≤ t^4 * j^4 := Nat.mul_le_mul_left _ hpass
      _ = (t*j)^4 := (mul_pow t j 4).symm
      _ ≤ (2*C*N)^4 := Nat.pow_le_pow_left hhi _
      _ = _ := by ring
  have ht4 : t^4 ≤ N := by
    apply le_trans _ hmass
    have h := Nat.mul_le_mul_right (t^4) hC
    simp only [one_mul] at h
    exact h.trans (by simpa using Nat.mul_le_mul_left (C*t^4) (Nat.succ_pos m))
  exact ⟨ht, (Nat.le_self_pow (by decide : 4 ≠ 0) t).trans ht4, ht4, hlo, hmass⟩

-- uses: scanLogBounds
theorem scanPass_of_rate {α : ℕ → ℝ} {K N y m : ℕ} (hK : 1 ≤ K)
    (hy : 2 ≤ y) (ha : 1 ≤ α y) (hm : ScanEstimate (α y) m)
    (h : (48 * (K : ℝ)) * N ≤ satRate α y) : ScanPass K N y m := by
  obtain ⟨_, hj, hlg⟩ := scanLogBounds hy
  have hb : 0 < lg (2*α y) := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hpow := pow_le_pow_left₀ (by positivity) h 3
  unfold satRate at hpow
  rw [show (1/3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow (by positivity) (by decide)] at hpow
  have hmain := (le_div_iff₀ hb).mp hpow
  have hj₀ : 0 ≤ lg y := (Nat.cast_nonneg _).trans hj
  have hK₁ : (1 : ℝ) ≤ 48 * K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK₃ : 48 * (K : ℝ) ≤ (48 * K)^3 := by
    simpa using pow_le_pow_right₀ hK₁ (by decide : 1 ≤ (3 : ℕ))
  have hm' := mul_le_mul_of_nonneg_left hm.2 (by positivity : 0 ≤ (K : ℝ) * (N : ℝ)^3)
  have h' := mul_le_mul_of_nonneg_right hK₃ (by positivity : 0 ≤ (N : ℝ)^3 * lg (2*α y))
  have h'' := pow_le_pow_left₀ hj₀ hlg 4
  unfold ScanPass
  suffices (K : ℝ) * (N : ℝ)^3 * ((m : ℝ)+1) ≤ (Nat.log 2 y : ℝ)^4 by exact_mod_cast this
  linarith only [hmain, hm', h', h'']

-- uses: scanPass_of_rate firstCrossing_spec
theorem scanStop_spec {α : ℕ → ℝ} (hf : Factor α)
    (hp : ∃ d : ℕ, ∀ n : ℕ, 1 ≤ n → α n ≤ ((n : ℝ)+1)^d)
    (g : ℕ → ℕ) (hg : ∀ y : ℕ, 2 ≤ y → ScanEstimate (α y) (g y))
    (K N : ℕ) (hK : 1 ≤ K) :
    let y := scanStop K N g
    2 ≤ y ∧ y ≤ firstCrossing α ((48 * (K : ℝ)) * N) ∧ ScanPass K N y (g y) ∧
    ∀ z, 2 ≤ z → z < y → ¬ ScanPass K N z (g z) := by
  let y := firstCrossing α ((48 * (K : ℝ)) * N)
  obtain ⟨hy, hrate⟩ := firstCrossing_spec hf hp ((48 * (K : ℝ)) * N)
  have hpass := scanPass_of_rate hK hy (hf y (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hy))
    (hg y hy) hrate
  let S := {z : ℕ | 2 ≤ z ∧ ScanPass K N z (g z)}
  have hmem : y ∈ S := ⟨hy, hpass⟩
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨y, hmem⟩
  exact ⟨hmin.1, Nat.sInf_le hmem, hmin.2, fun z hz hz' hp' =>
    (not_le_of_gt hz') (Nat.sInf_le (s := S) ⟨hz, hp'⟩)⟩

-- uses: scanLogBounds scanGroups_bound
theorem scanGrouping_spec {α : ℕ → ℝ} (hf : Factor α) (hmono : MonotoneOn α (Set.Ici 1))
    {C N y m : ℕ} (hC : 1 ≤ C) (hy : 2 ≤ y) (hm : ScanEstimate (α y) m)
    (hpass : ScanPass (scanConstant C) N y m) :
    let j := Nat.log 2 y
    let t := scanGroups C N j
    N < j ∨
      (1 ≤ t ∧ t ≤ N ∧ t^4 ≤ N ∧ C * ((N : ℝ)/t) ≤ lg y ∧
        ∀ n A : ℕ, 1 ≤ n → 1 ≤ A →
          lg n ≤ C * ((N : ℝ)/t) →
          (N : ℝ)/t ≤ C * lg A * (t : ℝ)^3 →
          n ≤ y ∧ 2 * α n ≤ A) := by
  obtain ⟨hj, hj', _⟩ := scanLogBounds hy
  let j := Nat.log 2 y
  let t := scanGroups C N j
  rcases lt_or_ge N j with hN | hN
  · exact Or.inl hN
  obtain ⟨ht, htn, ht₄, hcost, hgap⟩ := scanGroups_bound hC hj hN hpass
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hc' : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C from hC)
  have hbound : C * ((N : ℝ)/t) ≤ lg y := by
    apply le_trans _ hj'
    rw [← mul_div_assoc, div_le_iff₀ ht']
    exact_mod_cast hcost
  refine Or.inr ⟨ht, htn, ht₄, hbound, ?_⟩
  intro n A hn hA hn' hA'
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hny : n ≤ y := by
    exact_mod_cast (Real.logb_le_logb h₂ (by positivity : 0 < (n : ℝ))
      (by positivity : 0 < (y : ℝ))).mp (hn'.trans hbound)
  have ha : 0 < α y := zero_lt_one.trans_le (hf y (by omega))
  refine ⟨hny, (mul_le_mul_of_nonneg_left (hmono hn (by exact Nat.le_trans hn hny) hny)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_⟩
  apply (Real.logb_le_logb h₂ (by positivity) (by positivity)).mp
  apply le_trans hm.1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (C : ℝ) * (t : ℝ)^4)
  have hgap' : C * (t : ℝ)^4 * ((m : ℝ)+1) ≤ (N : ℝ) := by exact_mod_cast hgap
  have hA'' := (div_le_iff₀ ht').mp hA'
  change _ ≤ (C : ℝ) * (t : ℝ)^4 * lg A
  linarith only [hgap', hA'']


/-- One trial checks the integral threshold. On passing it solves SAT, including
the exhaustive branch. The time accounts for the test and the whole decision. -/
def SATScanTrial (M : Machine) (K A d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ s : SATInput, ∀ y : ℕ, 2 ≤ y → ∃ w,
    Runs M (searchInput (satBits s) y) w
      (A * ((satBits s).length + (y : ℝ) + 1)^d) ∧
    (¬ ScanPass K (satSize s) y (g y) → w = []) ∧
    (ScanPass K (satSize s) y (g y) → ∃ b : Bool, w = [b] ∧ (b = true ↔ satYes s))

-- uses:
theorem scanTime_bound {L N y K m : ℕ} (A d : ℕ)
    (hL : L ≤ 128*(N+1)^2) (hy : 2 ≤ y) (hK : 1 ≤ K)
    (hpass : ScanPass K N y m) :
    searchTime L y (A * ((L : ℝ) + y + 1)^d) ≤
      ((1549 + 2*A*514^d : ℕ) : ℝ) * (y : ℝ)^(8*d+9) := by
  have hN : N ≤ y^4 := by
    calc
      _ ≤ N^3 := Nat.le_self_pow (by decide) _
      _ ≤ K*N^3 := by simpa using Nat.mul_le_mul_right (N^3) hK
      _ ≤ K*N^3*(m+1) := by simpa using Nat.mul_le_mul_left (K*N^3) (Nat.succ_pos m)
      _ ≤ (Nat.log 2 y)^4 := hpass
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log_le_self _ _) _
  have hsize : L + y + 1 ≤ 514*y^8 := by
    have hy₄ : 1 ≤ y^4 := one_le_pow₀ (by omega)
    have hy₈ : y ≤ y^8 := Nat.le_self_pow (by decide) _
    have h := Nat.pow_le_pow_left (show N+1 ≤ 2*y^4 by omega) 2
    rw [show (2*y^4)^2 = 4*y^8 by ring] at h
    omega
  have hs : (L : ℝ) + y + 1 ≤ 514*(y : ℝ)^8 := by exact_mod_cast hsize
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hw : (1 : ℝ) ≤ (y : ℝ)^(8*d+8) := one_le_pow₀ hy'
  have hs' := hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy' (show 8 ≤ 8*d+8 by omega)) (by norm_num))
  have hp := pow_le_pow_left₀ (by positivity) hs d
  rw [mul_pow, ← pow_mul] at hp
  have hp' := hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy' (show 8*d ≤ 8*d+8 by omega)) (by positivity))
  have hty := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg y : 0 ≤ (y : ℝ))
  have hpy := mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ (y : ℝ)*A)
  have hwy := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg y : 0 ≤ (y : ℝ))
  unfold searchTime
  push_cast
  rw [show 8*d+9 = 8*d+8+1 by omega, pow_succ]
  linarith only [hty, hpy, hwy, hy']

-- uses: scanTime_bound satBits_length scanStop_spec sequentialSearch_runs Runs.mono
theorem satTime_of_scanTrial {α : ℕ → ℝ} (hf : Factor α)
    (hp : ∃ d : ℕ, ∀ n : ℕ, 1 ≤ n → α n ≤ ((n : ℝ)+1)^d)
    (g : ℕ → ℕ) (hg : ∀ y, 2 ≤ y → ScanEstimate (α y) (g y))
    {K A d : ℕ} (hK : 1 ≤ K) {M : Machine} (h : SATScanTrial M K A d g) :
    SATTime (fun n => (firstCrossing α ((48 * (K : ℝ)) * n) : ℝ)) := by
  refine ⟨sequentialSearch M, 1549 + 2*A*514^d, 8*d+9, ?_⟩
  intro s
  let y := scanStop K (satSize s) g
  obtain ⟨hy, hcross, hpass, hmin⟩ := scanStop_spec hf hp g hg K (satSize s) hK
  obtain ⟨w, hlast, _, hyes⟩ := h s y hy
  obtain ⟨b, rfl, hb⟩ := hyes hpass
  refine ⟨b, ?_, hb⟩
  have hprev : ∀ z : ℕ, 2 ≤ z → z < y →
      Runs M (searchInput (satBits s) z) []
        (A * ((satBits s).length + (y : ℝ) + 1)^d) := by
    intro z hz hzy
    obtain ⟨v, hv, hno, _⟩ := h s z hz
    rw [hno (hmin z hz hzy)] at hv
    apply hv.mono
    gcongr
  have hs := sequentialSearch_runs hy (List.cons_ne_nil b []) hprev hlast
  apply hs.mono
  apply (scanTime_bound A d (satBits_length s) hy hK hpass).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hcross) _) (by positivity)

open scoped Classical

def ScanEvaluator (g : ℕ → ℕ) : Prop :=
  Poly (fun n : ℕ+ => List.replicate n.val true)
    (fun n w => w = natBits (g n.val))

abbrev ScanInput := SATInput × {y : ℕ // 2 ≤ y}

def scanWord (p : ScanInput) := searchInput (satBits p.1) p.2.val

def trialPass (K : ℕ) (g : ℕ → ℕ) (p : ScanInput) :=
  ScanPass K (satSize p.1) p.2.val (g p.2.val)

/-- The SAT algorithm is required only at a successful threshold. -/
def PassingAlgorithm (K : ℕ) (g : ℕ → ℕ) : Prop :=
  Poly (fun p : {p : ScanInput // trialPass K g p} => scanWord p.val)
    (fun p w => ∃ b : Bool, w = [b] ∧ (b = true ↔ satYes p.val.1))

-- uses: scanEstimate_of_upper ratioLog_spec ratioLog_fp poly_of_fp Poly.bind
theorem scanEvaluator_of_factor {α : ℕ → ℝ} (hf : Factor α)
    (hev : LogEvaluator α ∨ UpperEvaluator α) :
    ∃ g : ℕ → ℕ, ScanEvaluator g ∧ ∀ y, 2 ≤ y → ScanEstimate (α y) (g y) := by
  have h : Poly (fun n : ℕ+ => List.replicate n.val true)
      (fun n w => ∃ m : ℕ, w = natBits m ∧ ScanEstimate (α n.val) m) := by
    rcases hev with exactLog | upper
    · apply Poly.map exactLog
      intro n w hw
      have one := hf n.val n.property
      exact ⟨_, hw, scanEstimate_of_upper one le_rfl (by linarith)⟩
    apply Poly.bind upper
    apply poly_of_fp (Complexity.bits_mem_FP ratioLog_fp)
    intro p
    obtain ⟨q, hq, hl, hu⟩ := p.property
    have one := hf p.val.1.val p.val.1.property
    have pos : 0 < (q : ℝ) := by linarith
    refine ⟨⌈lg (q : ℝ)⌉₊, ?_, scanEstimate_of_upper one hl hu⟩
    rw [hq, ratioLog_spec pos]
    rfl
  obtain ⟨M, A, d, hM⟩ := h
  choose w hw hp using hM
  choose m hm hs using hp
  let g (y : ℕ) := if h : 0 < y then m ⟨y, h⟩ else 0
  refine ⟨g, ⟨M, A, d, ?_⟩, ?_⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, hw ⟨n, hn⟩, by simpa [g, hn] using hm ⟨n, hn⟩⟩
  intro y hy
  have py : 0 < y := by omega
  simpa [g, py] using hs ⟨y, py⟩

-- uses: poly_of_fp searchBody_input Poly.pull Poly.bind Poly.retain Poly.map
theorem scanObserve {g : ℕ → ℕ} (hg : ScanEvaluator g) :
    Poly scanWord (fun p w => w = frame (scanWord p) ++ natBits (g p.2.val)) := by
  have input : Poly scanWord (fun p w => w = List.replicate p.2.val true) := by
    apply poly_of_fp (Complexity.UnaryFn.leadingTrueLength Complexity.id_mem_FP).mem_FP
    intro p
    exact congrArg (fun k => List.replicate k true) (searchBody_input (satBits p.1) p.2.val).1
  have eval : Poly scanWord (fun p w => w = natBits (g p.2.val)) := by
    apply input.bind
    let F := {p : ScanInput × Word // p.2 = List.replicate p.1.2.val true}
    let n (p : F) : ℕ+ := ⟨p.val.1.2.val, Nat.lt_of_lt_of_le (by decide : 0 < 2)
      p.val.1.2.property⟩
    have E : (fun p : F => p.val.2) = fun p => List.replicate (n p).val true :=
      funext fun p => p.property
    rw [E]
    exact Poly.pull hg n
  apply eval.retain.map
  rintro p w ⟨z, rfl, rfl⟩
  rfl

-- uses: scanObserve scanGate_spec scanGate_fp poly_of_fp Poly.bind
theorem scanFilter {g : ℕ → ℕ} (hg : ScanEvaluator g) {K : ℕ} (hK : 1 ≤ K) :
    Poly scanWord (fun p w => w = if trialPass K g p then scanWord p else []) := by
  apply (scanObserve hg).bind
  apply poly_of_fp (scanGate_fp K)
  intro p
  rw [p.property]
  exact scanGate_spec hK p.val.1.1 p.val.1.2.val (g p.val.1.2.val)

set_option maxHeartbeats 650000 in
-- uses: scanFilter Poly.skipEmpty Poly.bind Runs.mono
theorem scanTrial_of_passing {g : ℕ → ℕ} (hg : ScanEvaluator g) {K : ℕ} (hK : 1 ≤ K)
    (hsolve : PassingAlgorithm K g) : ∃ (M : Machine) (A d : ℕ), SATScanTrial M K A d g := by
  let gate (p : ScanInput) := if trialPass K g p then scanWord p else []
  let answer (p : ScanInput) (w : Word) :=
    ∃ b : Bool, w = [b] ∧ (b = true ↔ satYes p.1)
  have passed (p : {p : ScanInput // gate p ≠ []}) : trialPass K g p.val := by
    by_contra he
    exact p.property (by simp [gate, he])
  have guarded : Poly gate (fun p w => if gate p = [] then w = [] else answer p w) := by
    apply Poly.skipEmpty (post := answer)
    have eq : (fun p : {p : ScanInput // gate p ≠ []} => gate p.val) =
        fun p => scanWord p.val := funext fun p => ite_eq_left (passed p)
    rw [eq]
    obtain ⟨M,A,d,hM⟩ := hsolve
    exact ⟨M,A,d, fun p => hM ⟨p.val, passed p⟩⟩
  have full : Poly scanWord (fun p w => if gate p = [] then w = [] else answer p w) := by
    apply (scanFilter hg hK).bind
    let F := {p : ScanInput × Word // p.2 = gate p.1}
    have eq : (fun p : F => p.val.2) = fun p => gate p.val.1 := funext fun p => p.property
    rw [eq]
    obtain ⟨M,A,d,hM⟩ := guarded
    exact ⟨M,A,d, fun p => hM p.val.1⟩
  obtain ⟨M,A,d,hM⟩ := full
  refine ⟨M,A*2^d,d,?_⟩
  intro s y hy
  let p : ScanInput := (s,⟨y,hy⟩)
  obtain ⟨w,hw,hresp⟩ := hM p
  refine ⟨w, hw.mono ?_, ?_, ?_⟩
  · have len : (scanWord p).length = (satBits s).length + y + 1 := by
      simp [p,scanWord, searchInput]
      omega
    have bound : ((scanWord p).length : ℝ)+1 ≤
        2 * ((satBits s).length + (y : ℝ) + 1) := by
      rw [len]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) y, Nat.cast_nonneg (α := ℝ) (satBits s).length]
    have pow := pow_le_pow_left₀ (by positivity) bound d
    rw [mul_pow] at pow
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left pow (by positivity)
  · intro hfail
    have he : gate p = [] := ite_eq_right hfail
    simpa [he] using hresp
  · intro hpass
    have he : gate p = scanWord p := ite_eq_left hpass
    have hn : scanWord p ≠ [] := by simp [scanWord, searchInput]
    simpa only [he, ite_eq_right hn] using hresp

-- uses: scanTrial_of_passing scanEvaluator_of_factor satTime_of_scanTrial
theorem satTime_of_passing {α : ℕ → ℝ} (hf : Factor α)
    (hp : ∃ d : ℕ, ∀ n : ℕ, 1 ≤ n → α n ≤ ((n : ℝ)+1)^d)
    (hev : LogEvaluator α ∨ UpperEvaluator α) {K : ℕ} (hK : 1 ≤ K)
    (hsolve : ∀ g : ℕ → ℕ, (∀ y, 2 ≤ y → ScanEstimate (α y) (g y)) → PassingAlgorithm K g) :
    SATTime (fun n => (firstCrossing α ((48 * (K : ℝ)) * n) : ℝ)) := by
  obtain ⟨g, hEval, hApprox⟩ := scanEvaluator_of_factor hf hev
  obtain ⟨M, A, d, hTrial⟩ := scanTrial_of_passing hEval hK (hsolve g hApprox)
  exact satTime_of_scanTrial hf hp g hApprox hK hTrial

end SantaClaus
