import SantaClaus.Algorithm.RoundLoop
import SantaClaus.Algorithm.ExchangeDeadline
import SantaClaus.Algorithm.Cap
import SantaClaus.Algorithm.PromiseRules

/-! Compose the capped parameter reader, padding and bounded allocation
program into one machine. The single-agent case uses the same clock. -/
noncomputable section
namespace SantaClaus.Uniform
open ExchangeTree ExchangeTree.Writer Complexity
open scoped Classical

structure Input where
  I : Inst
  b : ℕ
  positive : 1 ≤ b

def depth (x : Input) := min x.b (roundsLog x.I.n)
def capped (x : Input) := request x.I (depth x)
def exponent (x : Input) := exchangeExponent x.I.n (depth x)
def padded (x : Input) := frame (capped x) ++ List.replicate (2^exponent x) true
def weight (x : Input) := x.I.n ^ depth x * (bits x.I + 1) - 1
def rate (x : Input) : ℝ := (x.I.n : ℝ) ^ (1 / (x.b : ℝ)) + lg x.I.n ^ 3

theorem depth_ok (x : Input) : 1 ≤ depth x ∧ depth x ≤ roundsLog x.I.n := by
  have h := (roundsLog_bounds x.I.hn).2.2.2.1
  exact ⟨le_min x.positive h,min_le_right _ _⟩

theorem fields (x : Input) (w : Word) :
    exchangeN (frame (capped x) ++ w) = x.I.n ∧
    exchangeH (frame (capped x) ++ w) = depth x := by
  have h := (frame_split (capped x) w).1
  have hn : exchangeN (frame (capped x) ++ w) = x.I.n := by
    simp only [exchangeN,h]
    simp only [capped,request,encode,frameBody_pack]
    exact cappedNat_bits (Capped.dimensions x.I).2
  refine ⟨hn,?_⟩
  rw [exchangeH,hn,h,capped,request,fieldAt_pack _ _ (by simp)]
  change max 1 (cappedNat (natBits (depth x)) _) = _
  rw [cappedNat_bits (depth_ok x).2,max_eq_right (depth_ok x).1]

theorem exponent_read : N capped exponent := by
  have hl : UnaryFn (fun z => roundsLog (exchangeN z)) := by
    simp only [roundsLog_eq]
    exact (UnaryFn.const 2).clog ((UnaryFn.const 2).mul exchangeN_fp)
  have h := (hl.mul exchangeH_fp).add (UnaryFn.const 1)
  refine ⟨_,h.comp (frame_fp id_mem_FP),fun x => ?_⟩
  have he := fields x []
  simp only [List.append_nil] at he
  simp only [id_eq,he.1,he.2]
  rfl

theorem padding_bound (x : Input) :
    2 ^ exponent x ≤ 4 * (x.I.n ^ depth x)^4 := by
  by_cases hn : 2 ≤ x.I.n
  · have h := (exchange_pad_range (RoundLoop.initial x.I (depth x) hn (depth_ok x))).2
    change 2 ^ exponent x ≤ x.I.n ^ (4 * depth x) at h
    rw [Nat.mul_comm 4 (depth x),Nat.pow_mul] at h
    exact h.trans (Nat.le_mul_of_pos_left _ (by decide))
  · have hn' : x.I.n = 1 := by have := x.I.hn; omega
    have hl : roundsLog x.I.n = 1 := by rw [hn',roundsLog_eq]; decide
    have hd : depth x = 1 := le_antisymm ((depth_ok x).2.trans hl.le) (depth_ok x).1
    rw [exponent,exchangeExponent,hl,hd,hn']
    decide

theorem instance_read : W padded (fun x => encode x.I) := by
  refine ⟨_,mem_FP_comp frameBody_fp frameBody_fp,fun x => ?_⟩
  rw [Function.comp_apply,padded,(frame_split _ _).1,capped,request,frameBody_pack]

theorem many :
    let S := {x : Input // 2 ≤ x.I.n}
    let query := fun z : S => padded z.1
    N query (fun z => depth z.1) ∧
    N query (fun z => Layout.count z.1.I.n (depth z.1)) ∧
    N query (fun z => lossSC z.1.I.n (depth z.1)) := by
  intro S query
  have hn (z : S) : exchangeN (query z) = z.1.I.n := (fields z.1 _).1
  have hh (z : S) : exchangeH (query z) = depth z.1 := (fields z.1 _).2
  refine ⟨⟨_,exchangeH_fp,hh⟩,⟨_,unary_node_count exchangeN_fp exchangeH_fp
    (UnaryFn.length frameRest_fp),?_⟩,⟨_,unary_loss exchangeN_fp exchangeH_fp
      (fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)),?_⟩⟩
  · intro z
    simp only [hn,hh]
    unfold query padded
    rw [(frame_split _ _).2,List.length_replicate]
    exact min_eq_left (exchange_pad_range
      (RoundLoop.initial z.1.I (depth z.1) z.2 (depth_ok z.1))).1
  · intro z
    simp only [hn,hh]

set_option maxHeartbeats 1000000 in
theorem allocation (hm : RoundLoop.Mixed) :
    ∃ f ∈ FP, ∀ x : Input, ∃ A : Alloc x.I,
      f (padded x) = out x.I A ∧
      (opt x.I : ℝ) ≤ (2:ℝ)^40 * rate x * (score x.I A : ℝ) := by
  let S := {x : Input // 2 ≤ x.I.n}
  let T := {x : Input // ¬ 2 ≤ x.I.n}
  have hs := instance_read.pull (fun z : S => z.1) (W.self _)
  have ht := instance_read.pull (fun z : T => z.1) (W.self _)
  obtain ⟨hd,hc,hl⟩ := many
  obtain ⟨A,ha,ho⟩ := RoundLoop.solve (I := fun z : S => z.1.I)
    (j := fun z => depth z.1) hm (fun z => z.2) (fun z => depth_ok z.1) hs hd hc hl
  let a (x : Input) : Alloc x.I := if hn : 2 ≤ x.I.n then A ⟨x,hn⟩ else allToFirst x.I
  have hp : P padded (fun x => 2 ≤ x.I.n) :=
    ((TrialWords.agents instance_read).lt (N.const 2)).not.congr fun _ => not_lt
  have hw : W padded (fun x => out x.I (a x)) := by
    refine Estimate.word_cases hp ?_ ?_
    · exact ha.congr fun z => by rw [show a z.1 = A z from dite_eq_left z.2]
    · have hx : W (fun z : T => padded z.1) (fun z => out z.1.I (allToFirst z.1.I)) :=
        W.table (TrialWords.goods ht) (fun _ _ => natBits 1) (N.const 1).bits
      exact hx.congr fun z => by rw [show a z.1 = allToFirst z.1.I from dite_eq_right z.2]
  obtain ⟨f,hf,he⟩ := hw
  refine ⟨f,hf,fun x => ⟨a x,he x,?_⟩⟩
  have hnon : (0 : ℝ) ≤ score x.I (a x) := by exact_mod_cast score_nonnegative x.I (a x)
  by_cases hn : 2 ≤ x.I.n
  · have hq : opt x.I ≤ 2 * (lossSC x.I.n (depth x) : ℚ) * score x.I (a x) := by
      unfold a
      rw [dite_eq_left hn]
      exact ho ⟨x,hn⟩
    have hr : (opt x.I : ℝ) ≤ 2 * (lossSC x.I.n (depth x) : ℝ) * (score x.I (a x) : ℝ) := by
      exact_mod_cast hq
    exact hr.trans (mul_le_mul_of_nonneg_right (loss_factor hn x.positive) hnon)
  · have hn' : x.I.n = 1 := by have := x.I.hn; omega
    have hq : score x.I (a x) = opt x.I := by
      unfold a
      rw [dite_eq_right hn,one_agent_exact _ hn']
    have hr : rate x = 1 := by simp [rate,hn',lg]
    rw [← hq,hr,mul_one]
    exact le_mul_of_one_le_left hnon (by norm_num)

theorem weight_eq (x : Input) :
    (weight x + 1 : ℝ) = (x.I.n : ℝ) ^ depth x * (bits x.I + 1 : ℝ) := by
  have hp := x.I.hn
  have he : 1 ≤ x.I.n^depth x * (bits x.I+1) := Nat.succ_le_of_lt (by positivity)
  exact_mod_cast (Nat.sub_add_cancel he : weight x + 1 = _)

set_option maxHeartbeats 1000000 in
theorem prefix_run :
    ∃ (M : Machine) (C d : ℕ), ∀ x : Input, Runs M (request x.I x.b) (padded x)
      ((C : ℝ) * (weight x + 1 : ℝ)^d) := by
  obtain ⟨M,C,d,hM⟩ := depth_machine
  obtain ⟨f,hf,he⟩ := exponent_read.bits
  obtain ⟨N,D,j,hN⟩ := runs_of_fp hf
  let K := 2*C + 1 + D*(C+1)^j
  let k := d+d*j
  refine ⟨compose M (padMachine N),6*K+148,k+4,fun x => ?_⟩
  let w : ℝ := weight x + 1
  have hw : 1 ≤ w := by simp [w]
  have hn : (1 : ℝ) ≤ x.I.n := by exact_mod_cast x.I.hn
  have hb : (bits x.I + 1 : ℝ) ≤ w := by
    rw [show w = _ from weight_eq x]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
  have h₁ : Runs M (request x.I x.b) (capped x) ((C : ℝ)*w^d) :=
    (hM x.I x.b).mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hb _) (by positivity))
  have h₂ := hN (capped x)
  rw [he] at h₂
  refine (h₁.comp h₂.padEncoded).mono ?_
  have hx : (2 : ℝ)^exponent x ≤ 4*w^4 := by
    have hh : (x.I.n : ℝ)^depth x ≤ w := by
      rw [show w = _ from weight_eq x]
      exact le_mul_of_one_le_right (by positivity) (by simp)
    calc
      _ ≤ 4*((x.I.n : ℝ)^depth x)^4 := by exact_mod_cast padding_bound x
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by norm_num)
  have hc : (C : ℝ)*w^d + (capped x).length + 1 +
      D*((capped x).length + 1 : ℝ)^j ≤ (K : ℝ)*w^(k+4) :=
    (composedTimeBound C D _ _ d j h₁.length_le).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (Nat.le_add_right k 4))
        (show (0 : ℝ) ≤ K by positivity))
  have h₄ := pow_le_pow_right₀ hw (show 4 ≤ k+4 by omega)
  have h₅ := one_le_pow₀ hw (n := k+4)
  change _ ≤ ((6*K+148 : ℕ) : ℝ) * w^(k+4)
  push_cast
  linarith only [hc,hx,h₄,h₅,show (0 : ℝ) ≤ C*w^d by positivity,
    show (0 : ℝ) ≤ (capped x).length by positivity]

theorem composed (hm : RoundLoop.Mixed) :
    ∃ (M : Machine) (C d : ℕ), ∀ x : Input, approxRun M x.I (request x.I x.b)
      ((2:ℝ)^40 * rate x) ((C : ℝ) * (weight x + 1 : ℝ)^d) := by
  obtain ⟨M,C,d,hM⟩ := prefix_run
  obtain ⟨f,hf,ha⟩ := allocation hm
  obtain ⟨N,D,j,hN⟩ := runs_of_fp hf
  refine ⟨compose M N,2*C+1+D*(C+1)^j,d+d*j,fun x => ?_⟩
  obtain ⟨A,hA,ho⟩ := ha x
  have h := (hM x).comp (hN (padded x))
  rw [hA] at h
  exact ⟨A,h.mono (composedTimeBound C D _ _ d j (hM x).length_le),ho⟩

set_option maxHeartbeats 750000 in
theorem uniform (hm : RoundLoop.Mixed) : UniformGuarantee := by
  obtain ⟨M,C,d,hM⟩ := composed hm
  let K := max (2^40) (max C d)
  refine ⟨M,K,d,lt_of_lt_of_le (by decide : 0 < 2^40) (le_max_left _ _),?_⟩
  intro I b hb
  let x : Input := ⟨I,b,hb⟩
  obtain ⟨A,ha,ho⟩ := hM x
  have hC : C ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : d ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn : (1 : ℝ) ≤ I.n := by exact_mod_cast I.hn
  refine ⟨A,ha.mono ?_,ho.trans ?_⟩
  · rw [weight_eq,mul_pow,← pow_mul,mul_comm (depth x) d,← mul_assoc]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul (by exact_mod_cast hC) ?_ (by positivity) (by positivity)) (by positivity)
    exact pow_le_pow_right₀ hn (Nat.mul_le_mul hd (min_le_left _ _))
  · have hK : (2 : ℝ)^40 ≤ K := by exact_mod_cast (le_max_left (2^40) (max C d))
    have hL : 0 ≤ lg I.n := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    have hR : 0 ≤ rate x := by
      change 0 ≤ (I.n : ℝ)^(1/(b : ℝ)) + lg I.n ^ 3
      positivity
    have hs : (0 : ℝ) ≤ score I A := by exact_mod_cast score_nonnegative I A
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hR) hs

end SantaClaus.Uniform
