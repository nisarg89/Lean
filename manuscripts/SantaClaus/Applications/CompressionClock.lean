import SantaClaus.Applications.CompressionBudget
import SantaClaus.Applications.CompressionStage
import Algorithms.SC.Padding

/-! A deterministic prologue computes both power estimates, selects by
the source tag, and emits enough unary padding to run a full trial. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity RunEnvelope PrimeCompression PowerControl

def src (s : Listed) := s.val.bits

def clock (K : ℕ) (r : Raw) (m : ℕ) :=
  4 * seedBits r.budget + 2^height K r m

def prologue (x : Word) :=
  let r := read (frameBody x)
  let b := 4 * seedBits r.budget + (frameRest x).length
  tapePlan b (tape r b)

def chooseAmount (K : ℕ) (x : Word) :=
  let r := read (frameBody (frameBody x))
  let m := if r.tag = 2 then (frameRest (frameBody x)).length else (frameRest x).length
  natBits (height K r m)

variable {ε : ℝ} {T : Scale Listed}

-- uses: k_fp q_fp
theorem amount_fp {x : Word → Word} (hx : x ∈ FP) :
    UnaryFn (fun z => (read (x z)).amount) := by
  exact ((k_fp hx).mul ((q_fp hx).add (UnaryFn.const 1))).add (UnaryFn.const 1)

-- uses: q_fp tag_fp bits_mem_FP
theorem chooseAmount_fp (K : ℕ) : chooseAmount K ∈ FP := by
  have hx := mem_FP_comp frameBody_fp frameBody_fp
  have hs := UnaryFn.ite (FPPred.eq (tag_fp hx) (UnaryFn.const 2))
    (UnaryFn.length (mem_FP_comp frameBody_fp frameRest_fp))
    (UnaryFn.length frameRest_fp)
  exact bits_mem_FP ((UnaryFn.const K).mul (((q_fp hx).add (UnaryFn.const 1)).add hs))

-- uses: coins_fp seed_fp stageUnary frame_fp
theorem prologue_fp : prologue ∈ FP := by
  have hb := ((UnaryFn.const 4).mul (seed_fp frameBody_fp)).add (UnaryFn.length frameRest_fp)
  have hk := (coins_fp frameBody_fp).add (stageUnary hb).2.2
  exact Cobham.appendFn_mem_FP (frame_fp hb.mem_FP)
    (Cobham.appendFn_mem_FP (frame_fp hk.mem_FP) (constFn_mem_FP []))

-- uses: amount_fp RoundedPower.complement Poly.pull RunEnvelope.poly Scale.fp Scale.Call.trans
theorem roundCall {a : ℕ} (he : 0 < ε) (ha : 1 ≤ a) (hr : PowerRounding (ε/(a+ε)))
    (hl : T.Small (fun s => (src s).length)) :
    ∃ m : Listed → ℕ, T.Call src (fun s => List.replicate (m s) true) ∧
      ∀ s, rate (read (src s)).amount a ε ≤ m s ∧
        (m s:ℝ) ≤ 4 * rate (read (src s)).amount a ε := by
  let n := fun s : Listed => (⟨(read (src s)).amount,Nat.succ_pos _⟩ : ℕ+)
  have hc : T.Call src (fun s => List.replicate (n s).val true) :=
    Scale.fp hl (amount_fp id_mem_FP).mem_FP (fun _ => rfl)
  obtain ⟨w,hw,hm⟩ := RunEnvelope.poly hc.size ((RoundedPower.complement he ha hr).pull n)
  choose m hm' hlim using hm
  have eq : w = (fun s => List.replicate (m s) true) := funext hm'
  rw [eq] at hw
  exact ⟨m,hc.trans hw,hlim⟩

-- uses: roundCall chooseAmount_fp Scale.Call.retain Scale.Call.extend Scale.Call.map Scale.Call.trans Scale.fp frame_split
theorem chooseCall (he : 0 < ε) (hr₄ : PowerRounding (ε/(4+ε))) (hr₆ : PowerRounding (ε/(6+ε)))
    (hl : T.Small (fun s => (src s).length)) (K : ℕ) :
    ∃ m : Listed → ℕ, T.Call src (fun s => natBits (height K (read (src s)) (m s))) ∧
      ∀ s, Estimate ε (read (src s)) (m s) := by
  obtain ⟨i,hi,hi'⟩ := roundCall (a:=4) he (by decide)
    (by simpa only [Nat.cast_ofNat] using hr₄) hl
  obtain ⟨j,hj,hj'⟩ := roundCall (a:=6) he (by decide)
    (by simpa only [Nat.cast_ofNat] using hr₆) hl
  let m := fun s => if (read (src s)).tag = 2 then i s else j s
  let w := fun s => frame (src s) ++ List.replicate (i s) true
  have hw : T.Call src w := hi.retain hl
  have hr : T.Call w src := Scale.fp hw.size frameBody_fp (fun _ => (frame_split _ _).1)
  refine ⟨m,(hw.extend (hr.trans hj)).map (chooseAmount_fp K) ?_,?_⟩
  · intro s
    simp only [chooseAmount,w,(frame_split _ _).1,(frame_split _ _).2,List.length_replicate,m]
  · intro s
    by_cases h : (read (src s)).tag = 2
    · simpa only [Estimate,Raw.degree,m,h,↓reduceIte] using hi' s
    · simpa only [Estimate,Raw.degree,m,h,↓reduceIte] using hj' s

-- uses: height_upper expense_lower chooseCall RunEnvelope.exp_small Runs.padEncoded Scale.Call.map prologue_fp frame_split
theorem clockCall (he : 0 < ε) (hr₄ : PowerRounding (ε/(4+ε))) (hr₆ : PowerRounding (ε/(6+ε)))
    (K : ℕ) :
    ∃ m : Listed → ℕ, (scale (expense ε) (fun s => (expense_lower ε s).1)).Call src
      (fun s => let r := read (src s)
                let b := clock K r (m s)
                tapePlan b (tape r b)) ∧
      ∀ s, Estimate ε (read (src s)) (m s) := by
  let ht := fun s => (expense_lower ε s).1
  let S := scale (expense ε) ht
  have hl : S.Small (fun s => (src s).length) :=
    S.self.mono fun s => (expense_lower ε s).2
  obtain ⟨m,⟨D,t,hs,hD⟩,hm⟩ := chooseCall he hr₄ hr₆ hl K
  let H := fun s => height K (read (src s)) (m s)
  have hn : S.Small (fun s => (2:ℝ)^H s) := by
    apply (exp_small ht (19*K)).mono
    intro s
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (height_upper (s:=s) he (hm s) K)
  have hp : S.Call src (fun s => frame (src s) ++ List.replicate (2^H s) true) := by
    refine ⟨padMachine D,_,?_,fun s => (hD s).padEncoded⟩
    have h₁ := (S.const 6).mul hs (fun _ => Nat.cast_nonneg _) (fun s => (hD s).pos.le)
    have h₂ := (S.const 3).mul hl (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    have h₃ := (S.const 32).mul hn (fun _ => Nat.cast_nonneg _) (fun _ => by positivity)
    simpa only [Nat.cast_ofNat,H] using (((h₁.add h₂).add h₃).add (S.const 20))
  refine ⟨m,hp.map prologue_fp ?_,hm⟩
  intro s
  simp only [prologue,(frame_split _ _).1,(frame_split _ _).2,List.length_replicate,clock,H]

-- uses: expense_lower expense_exact RunEnvelope.absorb Scale.Small.add Scale.Small.poly HaltsBy.mono
theorem deadline {M : RandomMachine} {t : Listed → ℝ}
    (ht : (scale (expense ε) (fun s => (expense_lower ε s).1)).Small t)
    (hp : ∀ s, 0 ≤ t s) (C d : ℕ)
    (h : ∀ s, HaltsBy M (src s) ((C:ℝ)*((src s).length+t s+1:ℝ)^d)) :
    ∃ D : ℕ, ∀ s : Listed, HaltsBy M (src s) (((src s).length+1:ℝ)^D *
      (2:ℝ)^((D:ℝ)*(1 + rate s.val.x s.val.a ε))) := by
  let S := scale (expense ε) (fun s => (expense_lower ε s).1)
  have hl : S.Small (fun s => (src s).length) :=
    S.self.mono fun s => (expense_lower ε s).2
  obtain ⟨A,e,hu⟩ := (hl.add ht).poly (fun s => add_nonneg (Nat.cast_nonneg _) (hp s)) C d
  refine ⟨A+e,fun s => (h s).mono ?_⟩
  rw [show ((src s).length+1:ℝ)^(A+e) * (2:ℝ)^((↑(A+e:ℕ):ℝ)*(1+rate s.val.x s.val.a ε)) =
    _ from (expense_exact ε s (A+e)).symm]
  exact (hu s).trans (absorb (expense_lower ε s).1 A e)

end SantaClaus.Compression
