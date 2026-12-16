import SantaClaus.Gap.AllocationGap
import SantaClaus.Gap.Output
import SantaClaus.Applications.MakespanBounds
import SantaClaus.Gap.SteinerBudget

/-! The regular code lengths and size estimates for the master construction.
Both source encodings give the same bit bound for a full tag and hence the
same exponential bound on the set of vertices. -/
noncomputable section
namespace SantaClaus

def regularCodeLength (d K H : ℕ) : ℕ :=
  if d = 3 then max (1024 * (2 * paddedLists K)) (shortCodeLength K H)
  else roundQuotient (1024*H) (K^3)

structure RegularArithmetic (d K H J s r : ℕ) : Prop where
  stages : J ≤ 8*H
  length : 1024*J ≤ r
  capacity : 8*H ≤ r*(s+1)*J
  upper : r*(s+1)*J ≤ 2^34 * H
  ratio : 512*H*J ≤ r*K^d

-- uses: paddedBounds shortCodeBounds shortPacking
theorem regularEquality {K H r : ℕ} (hk : 0 < K) (hh : K^3 ≤ H)
    (hl : regularCodeLength 3 K H ≤ r) (hu : r ≤ 16256 * regularCodeLength 3 K H) :
    RegularArithmetic 3 K H (2*paddedLists K) (paddedLists K + 1) r ∧
    roundQuotient (4*H) (paddedLists K) ≤ paddedLists K * (r/16) ∧
    paddedLists K * roundQuotient (4*H) (paddedLists K) ≤ 8*H := by
  simp only [regularCodeLength, ite_true, max_le_iff] at hl hu
  have h₂ := (Nat.pow_le_pow_right hk (show 2 ≤ 3 by decide)).trans hh
  have h₁ : K ≤ H := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hk (show 1 ≤ 3 by decide)).trans hh
  obtain ⟨hlo, hhi, _⟩ := paddedBounds hk
  let q := paddedLists K
  let T := shortCodeLength K H
  have he : T ≤ 16256*T := Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨_, hmin, _, _⟩ := shortCodeBounds hk h₂
    (le_refl (shortCodeLength K H)) he
  have hlower := hmin.trans (Nat.mul_le_mul_right _ hl.2)
  have hmax := (shortCodeBounds hk h₂ he (le_refl _)).2.2.1
  have hcube : q^3 ≤ 64 * H := by
    unfold q
    nlinarith only [Nat.pow_le_pow_left hhi 3, hh]
  have hupper : r * q^2 ≤ 2^31 * H := by
    have hmul := Nat.mul_le_mul_right (q^2) hu
    apply hmul.trans
    rcases le_total (1024 * (2*paddedLists K)) (shortCodeLength K H) with h | h
    · rw [max_eq_right h]
      exact hmax
    · rw [max_eq_left h]
      change 16256 * (1024 * (2*q)) * q^2 ≤ _
      norm_num
      nlinarith only [hcube, Nat.zero_le H]
  refine ⟨⟨by omega, hl.1, ?_, ?_, ?_⟩, shortPacking hk h₂ hl.2⟩
  · nlinarith only [hlower, Nat.zero_le (r * paddedLists K)]
  · have hbound := Nat.mul_le_mul_right (2*q)
      (Nat.mul_le_mul_left r (show q+1+1 ≤ 3*q by unfold q; omega))
    apply hbound.trans
    norm_num at hupper ⊢
    nlinarith only [hupper, Nat.zero_le H]
  · have hs : q^2 ≤ 16 * K^2 := by
      unfold q
      nlinarith only [Nat.pow_le_pow_left hhi 2]
    have hm : 4096 * H ≤ r * K^2 := by
      nlinarith only [hlower, Nat.mul_le_mul_left r hs]
    nlinarith only [Nat.mul_le_mul_left H hhi, Nat.mul_le_mul_right K hm]

theorem regularXOR {K H r : ℕ} (hk : 0 < K) (hh : K^4 ≤ H)
    (hl : regularCodeLength 4 K H ≤ r) (hu : r ≤ 16256 * regularCodeLength 4 K H) :
    RegularArithmetic 4 K H K (K^2+1) r ∧ K*H ≤ (K^2)^2 * (r/16) := by
  simp only [regularCodeLength, show (4:ℕ) ≠ 3 by decide, ite_false, roundQuotient] at hl hu
  have hk3 : 0 < K^3 := by positivity
  have h₃ := (Nat.pow_le_pow_right hk (show 3 ≤ 4 by decide)).trans hh
  have h₁ : K ≤ H := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hk (show 1 ≤ 4 by decide)).trans hh
  have h0 := Nat.div_add_mod (1024*H+K^3-1) (K^3)
  rw [Nat.mul_comm] at h0
  have hm := Nat.mod_lt (1024*H+K^3-1) hk3
  have low : 1024*H ≤ r*K^3 := by
    have := Nat.mul_le_mul_right (K^3) hl
    omega
  have up : r*K^3 ≤ 2^24 * H := by
    have hm' := Nat.mul_le_mul_right (K^3) hu
    rw [Nat.mul_assoc] at hm'
    have he : 1024*H+K^3-1 ≤ 1025*H := by omega
    have hv := Nat.div_mul_le_self (1024*H+K^3-1) (K^3)
    norm_num
    linarith only [hm', hv, he, Nat.zero_le H]
  have hlength : 1024*K ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ hk3
    nlinarith only [low, hh]
  refine ⟨⟨by omega, hlength, ?_, ?_, ?_⟩, ?_⟩
  · nlinarith only [low, Nat.zero_le H, Nat.zero_le (r*K)]
  · have h₂ := Nat.one_le_pow 2 K hk
    have hbound := Nat.mul_le_mul_right K
      (Nat.mul_le_mul_left r (show K^2+1+1 ≤ 3*K^2 by omega))
    apply hbound.trans
    norm_num at up ⊢
    nlinarith only [up, Nat.zero_le H]
  · nlinarith only [Nat.mul_le_mul_right K low, Nat.zero_le (H*K)]
  · have hd := Nat.mul_le_mul_right (K^3) (show r ≤ 16*(r/16)+15 by omega)
    have ht : H ≤ (r/16)*K^3 := by nlinarith only [hd, low, h₃, Nat.zero_le H]
    nlinarith only [Nat.mul_le_mul_left K ht]

variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P)

structure RegularBudget (d K H : ℕ) : Prop where
  positive : 0 < K
  enough : K^d ≤ H
  shape : (d = 3 ∧ J = 2*paddedLists K ∧ s = paddedLists K+1) ∨
    (d = 4 ∧ J = K ∧ s = K^2+1)
  lower : regularCodeLength d K H ≤ p.r
  upper : p.r ≤ 16256 * regularCodeLength d K H
  choices : ∀ i, G.count i ≤ 2^(8*H)

attribute [local instance] QueryNetwork.vertexFinite

variable [NeZero J]

-- uses: tokenCount
theorem regularFactor {d K H : ℕ} (hk : 0 < K) (a : RegularArithmetic d K H J s p.r) :
    16384^(p.r/(128*J)) ∣ G.D ∧
    (2 : ℝ)^(1*H/(K:ℝ)^d) ≤ (16384^(p.r/(128*J)) : ℕ) := by
  have hj := NeZero.pos J
  have hlen := a.length
  constructor
  · rw [G.tokenCount]
    apply pow_dvd_pow
    exact (Nat.div_le_self p.r _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · let f := p.r / (128*J)
    have hm := Nat.mod_lt p.r (show 0 < 128*J by positivity)
    have hd := Nat.div_add_mod p.r (128*J)
    have hr : p.r ≤ 2 * (128*J * f) := by unfold f; omega
    have hcap : H ≤ f*K^d := by
      apply Nat.le_of_mul_le_mul_right _ hj
      nlinarith only [Nat.mul_le_mul_right (K^d) hr, a.ratio, Nat.zero_le (H*J)]
    have hK : 0 < (K:ℝ) := by exact_mod_cast hk
    calc
      _ ≤ (2 : ℝ) ^ (f : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [one_mul, div_le_iff₀ (by positivity)]
        exact_mod_cast hcap
      _ ≤ _ := by
        rw [Real.rpow_natCast]
        exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 16384) f

-- uses: vertexBudget tokenCount
theorem regularCard {d K H : ℕ} (hh : 0 < H) (a : RegularArithmetic d K H J s p.r)
    (choices : ∀ i, G.count i ≤ 2^(8*H)) :
    2^H ≤ G.D^(4*J) ∧ Nat.card G.Vertex ≤ 2^(2^60 * H) := by
  have hd : G.D ^ J = 2 ^ (917448 * (p.r * (s+1) * J)) := by
    rw [G.tokenCount, show 16384 = (2:ℕ)^14 by decide, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have low : 2^(8*H) ≤ G.D ^ J := by
    rw [hd]
    apply Nat.pow_le_pow_right (by decide)
    have := a.capacity
    omega
  have high : G.D ^ J ≤ 2^(2^54*H) := by
    rw [hd]
    apply Nat.pow_le_pow_right (by decide)
    have := a.upper
    norm_num at this ⊢
    omega
  have h₂ : 2 ≤ G.D ^ J := le_trans (by decide : 2 ≤ 2^1)
    ((Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ 8*H)).trans low)
  have hj := a.stages.trans ((show 8*H < 2^(8*H) from Nat.lt_two_pow_self).le.trans low)
  have hv := vertexBudget G h₂ hj (fun i => (choices i).trans low)
  constructor
  · apply le_trans ((Nat.pow_le_pow_right (by decide) (by omega : H ≤ 8*H)).trans low)
    apply Nat.pow_le_pow_right
    · rw [G.tokenCount]
      positivity
    · omega
  · apply hv.trans
    apply (Nat.pow_le_pow_left high 9).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    norm_num
    omega

-- uses: regularEquality regularXOR regularFactor regularCard
theorem regularBudgetBounds {d K H : ℕ} (b : RegularBudget G d K H) :
    1024*J ≤ p.r ∧ 16384^(p.r/(128*J)) ∣ G.D ∧
    (2 : ℝ)^(1*H/(K:ℝ)^d) ≤ (16384^(p.r/(128*J)) : ℕ) ∧
    ∀ n : ℕ, G.D^(4*J) ≤ n → n ≤ Nat.card G.Vertex →
      (2:ℝ)^((1:ℝ)*H) ≤ n ∧ (n:ℝ) ≤ (2:ℝ)^((2:ℝ)^60*H) := by
  have a : RegularArithmetic d K H J s p.r := by
    have hk := b.positive
    have hh := b.enough
    have hl := b.lower
    have hu := b.upper
    rcases b.shape with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (regularEquality hk hh hl hu).1
    · exact (regularXOR hk hh hl hu).1
  have hh : 0 < H := (Nat.one_le_pow d K b.positive).trans b.enough
  obtain ⟨hd, hf⟩ := regularFactor G b.positive a
  obtain ⟨hlo, hhi⟩ := regularCard G hh a b.choices
  refine ⟨a.length, hd, hf, ?_⟩
  intro n hl hu
  constructor
  · rw [one_mul, Real.rpow_natCast]
    exact_mod_cast hlo.trans hl
  · have he : (2 : ℝ)^60 * H = ((2^60 * H : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_natCast]
    exact_mod_cast hu.trans hhi

/-- The allocation and scheduling instances are built from the very same
numbered network. Its coding and indexing data remain explicit inputs. -/
-- uses: regularBudgetBounds allocationGap tableSeparated scheduleGapOutput
theorem regularGapOutput {x : GapSource} (b : RegularBudget G x.d x.K x.H)
    (hp : p.Good) (e : G.Numbering) (equiv : gapYes x ↔ G.hasZero)
    {C : ℝ} (hc : 2^60 ≤ C) :
    let N := G.table e (G.largeD (regularBudgetBounds G b).1)
    GapOutput x N.instanceSC G.factor 1 C ∧ SchedGap x N.splitNet.table G.factor G.D := by
  obtain ⟨hr, hd, hf, size⟩ := regularBudgetBounds G b
  let N := G.table e (G.largeD hr)
  let I := N.instanceSC
  obtain ⟨hres, hlo, hnm, hmn, ha, han, hy, hn⟩ := G.allocationGap e hp hr
  have hm : I.m = Nat.card G.Vertex := by
    rw [Nat.card_congr e.good, Nat.card_fin]
    rfl
  obtain ⟨l, u⟩ := size I.n hlo (hnm.trans hm.le)
  have hu : (I.n : ℝ) ≤ 2^(C*x.H) := u.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hc (by positivity)))
  have yes : gapYes x → opt I = 1 := by
    intro hx
    obtain ⟨a, hz⟩ := equiv.mp hx
    exact hy (fun h => h a hz)
  have no : ¬gapYes x → opt I < 1/(G.factor : ℚ) := by
    intro hx
    exact hn (fun a hz => hx (equiv.mpr ⟨a,hz⟩))
  exact ⟨⟨hres, hnm, hmn, l, hu, hf, han, yes, no⟩,
    scheduleGapOutput x N (G.tableSeparated e (G.largeD hr)) ha hd yes no⟩

end SantaClaus
