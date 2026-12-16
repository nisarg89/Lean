import SantaClaus.Hardness.RateCompiler
import SantaClaus.Hardness.ListLengths

/-! Charge every input bit, including a potentially long binary Clique
parameter, to the same exponential time bound as the grouped construction. -/
noncomputable section
namespace SantaClaus.ListScale
open PowerControl RateCompiler

def expense (ε : ℝ) (s : Source) :=
  lg (2*s.V) + rate (max 1 s.x) s.a ε

def cap (B : ℕ) (L : ℝ) := (B+1)*(2^⌈L⌉₊)^2

variable {ε L x : ℝ} {a B : ℕ} {s : Source}

-- uses: PowerControl.split RateCompiler.degree roundsLog_bounds
theorem lower (hε : 0 < ε) (hv : 1 ≤ s.V) :
    1 ≤ lg (2*s.V) ∧ 1 ≤ rate (max 1 s.x) s.a ε ∧ 2 ≤ expense ε s := by
  have hv' := (roundsLog_bounds hv).1
  have hr := (PowerControl.split (le_max_left 1 s.x) (degree s).1 hε).2.1
  exact ⟨hv',hr,by unfold expense; linarith⟩

-- uses: RateCompiler.size
theorem positive (hk : 1 ≤ s.k) (hv : 1 ≤ s.V) : expense ε s = bill ε s := by
  rw [expense,max_eq_right (RateCompiler.size hk hv)]
  rfl

-- uses:
theorem square (hx : 1 ≤ x) (ha : 1 ≤ a) (hε : 0 < ε) (he : ε ≤ 1) :
    x ≤ rate x a ε ^ 2 := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h : 1 ≤ (a:ℝ)/(a+ε) * ((2:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    norm_num
    linarith
  rw [rate,← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  exact (Real.rpow_one x).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx h)

-- uses:
theorem ceiling (h : 1 ≤ L) : L ≤ ((2^⌈L⌉₊:ℕ):ℝ) ∧ ((2^⌈L⌉₊:ℕ):ℝ) ≤ ((2:ℝ)^L)^2 := by
  refine ⟨(Nat.le_ceil L).trans (Nat.cast_le.mpr Nat.lt_two_pow_self.le),?_⟩
  push_cast
  rw [← Real.rpow_natCast (2:ℝ) ⌈L⌉₊,← Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]

-- uses: lower square ceiling RateCompiler.degree ListLengths.polynomial
theorem length (hε : 0 < ε) (he : ε ≤ 1) (hv : 1 ≤ s.V) (hb : s.bounded B) :
    s.bits.length ≤ 2048 * (cap B (expense ε s))^3 := by
  obtain ⟨hlog,hr,hl⟩ := lower hε hv
  let L := expense ε s
  let n := 2^⌈L⌉₊
  have h₁ : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have h₂ : n ≤ n^2 := by nlinarith
  have hn : L ≤ (n:ℝ) := (ceiling (by linarith : 1 ≤ expense ε s)).1
  have hL : lg (2*s.V) ≤ L := by unfold L expense; linarith
  have hR : rate (max 1 s.x) s.a ε ≤ (n:ℝ) :=
    le_trans (by unfold L expense; linarith) hn
  have hV : s.V ≤ n := by
    have h : 2*(s.V:ℝ) ≤ (2:ℝ)^⌈L⌉₊ := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp
        (hL.trans (Nat.le_ceil L))
    exact_mod_cast (show (s.V:ℝ) ≤ (2:ℝ)^⌈L⌉₊ by linarith)
  have hx : s.x ≤ (n:ℝ)^2 := by
    apply (le_max_right 1 s.x).trans
    apply (square (le_max_left 1 s.x) (degree s).1 hε he).trans
    exact pow_le_pow_left₀ (zero_le_one.trans hr) hR _
  have hk : s.k ≤ n^2 := by
    have h : (s.k:ℝ) ≤ s.x := le_mul_of_one_le_right (by positivity) hlog
    exact_mod_cast h.trans hx
  have hcap : n^2 ≤ cap B L := le_mul_of_one_le_left (by positivity) (Nat.succ_pos _)
  apply ListLengths.polynomial ((h₁.trans h₂).trans hcap)
    (hk.trans hcap) ((hV.trans h₂).trans hcap)
  intro y hy
  have h := (hb _ hy).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg B))
  have h' : y.size ≤ B*n^2 := by exact_mod_cast h
  exact h'.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

-- uses: ceiling length
theorem small {X : Type} {f : X → Source} (hε : 0 < ε) (he : ε ≤ 1)
    (hv : ∀ x, 1 ≤ (f x).V) (hb : ∀ x, (f x).bounded B)
    (hl : ∀ x, 1 ≤ expense ε (f x)) :
    (RunEnvelope.scale _ hl).Small (fun x => (f x).bits.length) := by
  refine ⟨2048*(B+1)^3,12,fun x => ?_⟩
  let L := expense ε (f x)
  have hh : (((f x).bits.length : ℕ) : ℝ) ≤ 2048 * ((cap B L : ℕ) : ℝ)^3 := by
    exact_mod_cast length hε he (hv x) (hb x)
  apply hh.trans
  change 2048 * ((cap B L : ℕ) : ℝ)^3 ≤ _ * ((2:ℝ)^L)^12
  have h := (ceiling (hl x)).2
  change ((2^⌈L⌉₊:ℕ):ℝ) ≤ ((2:ℝ)^L)^2 at h
  unfold cap
  push_cast at h ⊢
  calc
    _ ≤ 2048 * (((B:ℝ)+1) * (((2:ℝ)^L)^2)^2)^3 := by gcongr
    _ = _ := by ring

end SantaClaus.ListScale
