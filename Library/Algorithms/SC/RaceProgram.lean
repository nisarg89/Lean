import Algorithms.SC.RaceBound
import Algorithms.SC.TrialStages

/-! Compile stage tests to a single deterministic transducer for the fair-bit driver. -/
namespace SantaClaus
noncomputable section
open Complexity

def raceTail (x : Word) (s : ℕ) := pack [[true],List.replicate s true,x]
def raceRequest (x : Word) (s : ℕ) := driverAsk (2^stageWidth s) (raceTail x s)
def raceTape (s j : ℕ) := paddedBits (stageWidth s) (natBits j)

def raceResponder (F : Stage) (z : Word) : Word :=
  if z[0]?.getD false = true ∨ z[1]?.getD false = true then
    let x := fieldAt z 3
    let s := (fieldAt z 2).length
    let a := (F x s (paddedBits (stageWidth s) (fieldAt z 0))).toList
    if a.length = 0 then raceRequest x (s+1) else driverFinish a
  else raceRequest (z.drop 2) 0

def Offers (M : Machine) (A d : ℕ) (x : Word) (s : ℕ) (z : Word) : Prop :=
  ∃ n, wordComplete M z (raceRequest x s) n ∧
    requestCost z (raceTail x s) (2^stageWidth s) n + 2*drawClock (2^stageWidth s) +
      (3*stageWidth s+4) ≤ stagePrice A d x.length s

def Stops (M : Machine) (A d : ℕ) (x : Word) (s : ℕ) (z : Word) (b : Bool) : Prop :=
  ∃ n, wordComplete M z (driverFinish [b]) n ∧ finishCost z [b] n ≤ stagePrice A d x.length s

structure StageMachine (M : Machine) (F : Stage) (A d : ℕ) : Prop where
  enter : ∀ x, Offers M A d x 0 (false::false::x)
  reply : ∀ x s j, j < 2^stageWidth s →
    let z := driverReply j (raceTail x s)
    match F x s (raceTape s j) with
    | none => Offers M A d x (s+1) z
    | some b => Stops M A d x s z b

def raceSize (L s : ℕ) := 32 * (L+s+2)^8
def compiledScale (C d : ℕ) := (2*C+40)*32^(d+1)
def compiledDegree (d : ℕ) := 8*(d+1)

theorem allTrueBits (k : ℕ) : natBits (2^k - 1) = List.replicate k true := by
  unfold natBits
  induction k with
  | zero => exact Nat.zero_bits
  | succ k ih =>
    have he : 2^(k+1) - 1 = 2 * (2^k-1) + 1 := by
      rw [pow_succ]
      have h : 0 < 2^k := by positivity
      omega
    rw [he,Nat.bit1_bits,ih,List.replicate_succ]

-- uses: allTrueBits frame_fp stageUnary
theorem raceRequest_fp {x : Word → Word} {s : Word → ℕ} (hx : x ∈ FP) (hs : UnaryFn s) :
    (fun z => raceRequest (x z) (s z)) ∈ FP := by
  have hk := (stageUnary hs).2.2
  have hy := Cobham.appendFn_mem_FP (constFn_mem_FP (frame [true]))
    (Cobham.appendFn_mem_FP (frame_fp hs.mem_FP) (frame_fp hx))
  have hd := mem_FP_comp (frame_fp hk.mem_FP) reverse_mem_FP
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hy hd)
    (constFn_mem_FP [false])) fun z => ?_
  simp [raceRequest,driverAsk,allTrueBits,raceTail,pack]

-- uses: raceRequest_fp fieldAt_fp paddedBits_fp stageUnary
theorem raceResponder_fp {F : Stage} (hF : StageFP F) : raceResponder F ∈ FP := by
  have hi := (FPPred.getBit id_mem_FP (UnaryFn.const 0)).or
    (FPPred.getBit id_mem_FP (UnaryFn.const 1))
  have hx := fieldAt_fp id_mem_FP (UnaryFn.const 3)
  have hs := UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const 2))
  have hj := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have hw := paddedBits_fp (stageUnary hs).2.2 hj
  have ha := hF hx hs hw
  have hnext := raceRequest_fp hx (hs.add (UnaryFn.const 1))
  have hdone := Cobham.appendFn_mem_FP (mem_FP_comp ha reverse_mem_FP) (constFn_mem_FP [true])
  have hstart := raceRequest_fp (drop_mem_FP id_mem_FP (UnaryFn.const 2)) (UnaryFn.const 0)
  exact hi.ite_mem_FP ((FPPred.eq (UnaryFn.length ha) (UnaryFn.const 0)).ite_mem_FP
    hnext hdone) hstart

-- uses: fieldAt_pack
theorem raceResponder_reply (F : Stage) (x : Word) (s j : ℕ) :
    raceResponder F (driverReply j (raceTail x s)) =
      match F x s (raceTape s j) with
      | none => raceRequest x (s+1)
      | some b => driverFinish [b] := by
  have he : driverReply j (raceTail x s) = pack [natBits j,[true],List.replicate s true,x] := rfl
  have ht : (driverReply j (raceTail x s))[0]?.getD false = true ∨
      (driverReply j (raceTail x s))[1]?.getD false = true := by
    rw [driverReply]
    cases natBits j with
    | nil => exact .inr rfl
    | cons => exact .inl rfl
  rw [raceResponder,ite_eq_left ht,he]
  simp (disch := simp) only [fieldAt_pack,List.getElem_cons_succ,List.getElem_cons_zero,
    List.length_replicate,raceTape]
  cases F x s (paddedBits (stageWidth s) (natBits j)) <;> rfl

-- uses: stageWidth_bound
theorem raceSize_bound (x : Word) (s : ℕ) :
    (raceTail x s).length ≤ raceSize x.length s ∧ stageWidth s ≤ raceSize x.length s ∧
    (false::false::x).length + 1 ≤ raceSize x.length s ∧
    ∀ j < 2^stageWidth s,
      (driverReply j (raceTail x s)).length + 1 ≤ raceSize x.length s := by
  have hw := stageWidth_bound s
  have hu : s+2 ≤ x.length+s+2 := by omega
  have hv := Nat.pow_le_pow_left hu 8
  have hp : x.length+s+2 ≤ (x.length+s+2)^8 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < x.length+s+2) (by decide : 1 ≤ 8)
  have ht : (raceTail x s).length = 2*x.length + 2*s + 5 := by
    simp [raceTail,pack,frame]; omega
  unfold raceSize
  refine ⟨by omega,by omega,by simp only [List.length_cons]; omega,?_⟩
  intro j hj
  have hl : (natBits j).length ≤ stageWidth s := by
    rw [natBits,Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hj
  simp only [driverReply,List.length_append,frame,List.length_cons,List.length_replicate,ht]
  omega

theorem raceSize_mono (L : ℕ) : Monotone (raceSize L) := by
  intro i j hij
  unfold raceSize
  gcongr

-- uses: raceSize_bound
theorem raceRun_cost (C d : ℕ) (x z : Word) (s n : ℕ) (hz : z.length+1 ≤ raceSize x.length s)
    (hn : n ≤ C * (z.length+1)^d) :
    let u := stagePrice (compiledScale C d) (compiledDegree d) x.length s
    requestCost z (raceTail x s) (2^stageWidth s) n + 2*drawClock (2^stageWidth s) +
      (3*stageWidth s+4) ≤ u ∧ ∀ b, finishCost z [b] n ≤ u := by
  obtain ⟨ht,hw,_,_⟩ := raceSize_bound x s
  let B := raceSize x.length s
  have hp : 0 < B := by omega
  have hl : B ≤ B^(d+1) := by
    simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ d+1)
  have hh : n ≤ C*B^(d+1) :=
    hn.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hz d).trans
      (Nat.pow_le_pow_right hp (Nat.le_succ _))))
  have he : stagePrice (compiledScale C d) (compiledDegree d) x.length s =
      (2*C+40)*B^(d+1) := by
    unfold stagePrice compiledScale compiledDegree B raceSize
    rw [pow_mul, mul_pow 32, mul_assoc]
  rw [he]
  simp only [requestCost,drawClock,Nat.clog_pow _ _ Nat.one_lt_two,finishCost,
    List.length_cons,List.length_nil,add_mul (2*C) 40,mul_assoc 2 C]
  exact ⟨by omega,fun _ => by omega⟩

-- uses: raceResponder_fp raceResponder_reply runs_of_fp raceSize_bound raceSize_mono raceRun_cost
theorem compileStages {F : Stage} (hF : StageFP F) :
    ∃ (M : Machine) (A d : ℕ), StageMachine M F A d := by
  obtain ⟨M,C,d,hM⟩ := runs_of_fp (raceResponder_fp hF)
  have run (z : Word) :
      ∃ n, n ≤ C * (z.length+1)^d ∧ wordComplete M z (raceResponder F z) n := by
    obtain ⟨n,hn,he⟩ := hM z
    exact ⟨n,by exact_mod_cast hn,he⟩
  refine ⟨M,compiledScale C d,compiledDegree d,?_,?_⟩
  · intro x
    obtain ⟨n,hn,he⟩ := run (false::false::x)
    exact ⟨n,he,(raceRun_cost C d x _ 0 n (raceSize_bound x 0).2.2.1 hn).1⟩
  · intro x s j hj
    obtain ⟨n,hn,he⟩ := run (driverReply j (raceTail x s))
    have hz := (raceSize_bound x s).2.2.2 j hj
    rw [raceResponder_reply] at he
    cases hf : F x s (raceTape s j) with
    | none =>
      rw [hf] at he
      exact ⟨n,he,(raceRun_cost C d x _ (s+1) n
        (hz.trans (raceSize_mono _ (Nat.le_succ _))) hn).1⟩
    | some b =>
      rw [hf] at he
      exact ⟨n,he,(raceRun_cost C d x _ s n hz hn).2 b⟩

end
end SantaClaus
