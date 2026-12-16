import SantaClaus.Hardness.SATThreshold
import SantaClaus.Hardness.ListScale

/-! A single deterministic packet suffices for either one-sided testing
or ordinary deterministic approximation. All small instances and the cost
of expanding the variable count are included in this common time bound. -/
noncomputable section
namespace SantaClaus.SATEnvelope
open Filter SATThreshold SATInputCost GroupDecision RunEnvelope

structure Growth (f : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ f n
  large : ∀ᶠ n : ℕ in atTop, 1 ≤ f n ∧ (n:ℝ) ≤ f n ^ 2

def clock {f : ℕ → ℝ} (hf : Growth f) : Scale SATInput where
  bound s := (2:ℝ)^(f (satSize s))
  one s := Real.one_le_rpow (by norm_num) (hf.nonneg _)

abbrev Big (N : ℕ) := {s : SATInput // N ≤ satSize s}

def Ready (u : SizeMode) (α : ℕ → ℝ) (f : ℕ → ℝ) :=
  ∃ (N : ℕ) (G : Machine) (K : ℕ), Poly (fun x : Big N => padded x.val)
    (fun x => Request u α G K (satYes x.val) (f (satSize x.val)))

def Packet (u : SizeMode) (α : ℕ → ℝ) {f : ℕ → ℝ} (hf : Growth f) :=
  ∃ out : SATInput → Word, (clock hf).Call satBits out ∧ ∀ s, Testable u α (satYes s) (out s)

variable {f : ℕ → ℝ} {u : SizeMode} {α : ℕ → ℝ}

-- uses: ListScale.ceiling Scale.Small.mono Scale.Small.add Scale.Small.pow Scale.self Scale.const
theorem size (hf : Growth f) : (clock hf).Small (fun s => satSize s) := by
  obtain ⟨n,h⟩ := eventually_atTop.mp hf.large
  let T := clock hf
  have hp (s : SATInput) : 0 ≤ T.bound s := zero_le_one.trans (T.one s)
  apply ((T.const n).add ((T.self.pow hp 2).pow (fun i => sq_nonneg (T.bound i)) 2)).mono
  intro s
  rcases le_total (satSize s) n with h₁|h₁
  · exact (Nat.cast_le.mpr h₁).trans (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hl,hs⟩ := h _ h₁
  have he := ListScale.ceiling hl
  apply hs.trans
  apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact pow_le_pow_left₀ (hf.nonneg _) (he.1.trans he.2) _

-- uses: SATThreshold.cost
theorem time (hf : Growth f) (N K : ℕ) :
    (clock hf).Small (fun s => (2:ℝ)^((K:ℝ)*f (satSize (normal N s)))) := by
  let L := 1 + f N + f (N+1)
  obtain ⟨D,hD⟩ := exists_nat_gt ((2:ℝ)^((K:ℝ)*L))
  refine ⟨D,K,?_⟩
  intro s
  have h := SATThreshold.cost hf.nonneg N s
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K))).trans
  rw [mul_add,Real.rpow_add (by norm_num),mul_comm (K:ℝ) (f (satSize s)),
    Real.rpow_mul_natCast (by norm_num)]
  exact mul_le_mul_of_nonneg_right hD.le (by positivity)

-- uses: size time SATThreshold.prepare SATThreshold.answer SATThreshold.large Poly.pull RunEnvelope.poly Scale.Call.size Scale.Call.trans
theorem packet (hf : Growth f) (hp : Ready u α f) : Packet u α hf := by
  obtain ⟨N,G,K,h⟩ := hp
  let x (s : SATInput) : Big N := ⟨normal N s,SATThreshold.large N s⟩
  have first := SATThreshold.prepare N (size hf)
  obtain ⟨z,hz,hs⟩ := RunEnvelope.poly first.size (h.pull x)
  have hpost : ∀ s, ∃ w, Runs G (z s) w ((2:ℝ)^((K:ℝ)*f (satSize (normal N s)))) ∧
      Testable u α (satYes s) w := by
    intro s
    obtain ⟨w,hw,ht⟩ := hs s
    refine ⟨w,hw,?_⟩
    rw [← SATThreshold.answer N s]
    exact ht
  choose w hw ht using hpost
  exact ⟨w,(first.trans hz).trans ⟨G,_,time hf N K,hw⟩,ht⟩

-- uses: RunEnvelope.poly GroupDecision.decide Scale.Call.size Scale.Call.trans Scale.Call.time
theorem decide (hf : Growth f) (hp : Packet u α hf)
    (hv : Verifier) (ha : Approx u α) : SATExp f := by
  obtain ⟨w,hw,ht⟩ := hp
  obtain ⟨ans,hr,he⟩ := RunEnvelope.poly hw.size (GroupDecision.decide hv ha ht)
  obtain ⟨M,C,d,hM⟩ := (hw.trans hr).time
  refine ⟨M,C,d,fun s => ?_⟩
  obtain ⟨b,hb,h⟩ := he s
  have run := hM s
  rw [hb] at run
  exact ⟨b,run,h⟩

end SantaClaus.SATEnvelope
