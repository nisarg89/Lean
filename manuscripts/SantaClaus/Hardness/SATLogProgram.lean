import SantaClaus.Hardness.SATPowerChoice
import SantaClaus.Hardness.SATEnvelope
import SantaClaus.Hardness.SATLogFits

/-! Compute the two logarithmic SAT budgets, using the same real-power
oracle exactly once. The arithmetic bound on the group count certifies
that the finite cap for the binary output is sufficient. -/
noncomputable section
namespace SantaClaus.SATLogProgram
open Complexity Filter SATEnvelope SATInputCost RateCompiler PowerControl RoundedPower

def output (D J : ℕ) (w : Word) :=
  let z := frameBody w
  let n := read z
  let m := cappedNat (frameRest w) (n*J)
  let t := m/J+1
  pack [pack [natBits 0,frameBody z],natBits t,natBits (height D 3 n 1 t)]

def Computed (b : ℕ → ℕ) :=
  ∀ {z : Word → ℕ}, UnaryFn z → UnaryFn (fun w => b (z w))

variable {N D J K m : ℕ} {s : SATInput} {Q : Source → Prop} {u : SizeMode}
    {α f : ℕ → ℝ} {b : ℕ → ℕ} {p : ℝ}

def Good (α f : ℕ → ℝ) (b : ℕ → ℕ) (p : ℝ) (C D J K n : ℕ) :=
  1 ≤ n ∧ 1 ≤ b n ∧ ∀ m : ℕ,
    (b n : ℝ)^p ≤ m → (m : ℝ) ≤ 2*(b n:ℝ)^p →
    let t := m/J+1
    let H := height D 3 n 1 t
    t ≤ n ∧ (H:ℝ) ≤ K*f n ∧ Enough α C t 3 H

-- uses: roundsLog_eq
theorem bases : Computed roundsLog ∧ Computed (fun n => n/roundsLog n) := by
  have h : Computed roundsLog := by
    intro z hz
    simp_rw [roundsLog_eq]
    exact (UnaryFn.const 2).clog ((UnaryFn.const 2).mul hz)
  exact ⟨h,fun {_} hz => hz.div (h hz)⟩

-- uses: SATInputCost.read_fp RateCompiler.setup_fp frameBody_fp frameRest_fp frame_fp cappedNat_fp
theorem output_fp (D J : ℕ) : output D J ∈ FP := by
  have n := read_fp.comp frameBody_fp
  have m := cappedNat_fp frameRest_fp (n.mul (UnaryFn.const J))
  have t := (m.div (UnaryFn.const J)).add (UnaryFn.const 1)
  have hw : (fun w => pack [natBits 0,frameBody (frameBody w)]) ∈ FP :=
    Cobham.appendFn_mem_FP (constFn_mem_FP (frame (natBits 0)))
      (Cobham.appendFn_mem_FP (frame_fp (mem_FP_comp frameBody_fp frameBody_fp))
        (constFn_mem_FP []))
  exact setup_fp D 3 hw n (UnaryFn.const 1) t

-- uses: SATInputCost.read_eq frame_split cappedNat_bits
theorem output_eq (hJ : 1 ≤ J) (hm : m/J+1 ≤ satSize s) :
    output D J (frame (padded s) ++ natBits m) = setup D (.sat s) (m/J+1) := by
  have h : m ≤ satSize s * J := ((Nat.div_lt_iff_lt_mul hJ).mp hm).le
  rw [output,(frame_split _ _).1,(frame_split _ _).2,read_eq,cappedNat_bits h]
  have hw : frameBody (padded s) = satBits s := (frame_split _ _).1
  rw [hw]
  rfl

-- uses: GroupDecision.testable PowerControl.height_bounds Runs.mono
theorem trial (G : Builder Q) (hs : Q (.sat s)) (hB : G.B ≤ D)
    (hg : Good α f b p G.C D J K (satSize s))
    (hm : Rounded p (b (satSize s)) m) :
    m/J+1 ≤ satSize s ∧ RunEnvelope.Request u α G.M (G.C*K)
      (satYes s) (f (satSize s)) (setup D (.sat s) (m/J+1)) := by
  obtain ⟨ht,hh,hg'⟩ := hg.2.2 m hm.1 hm.2
  let t := m/J+1
  let H := height D 3 (satSize s) 1 t
  have hv : 1 ≤ (Source.sat s).V := le_rfl
  have ht' : 1 ≤ t := Nat.succ_pos _
  have hpos : 0 ≤ max ((Source.sat s).x/t) ((t:ℝ)^3) :=
    (show (0:ℝ) ≤ (t:ℝ)^3 by positivity).trans (le_max_right _ _)
  have hlo := (height_bounds (D := D) (a := 3) hv ht' ht).1
  have hrun := G.run _ hs t ht' ht H
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) hpos).trans hlo)
  obtain ⟨w,hw,h⟩ := GroupDecision.testable (u := u) hrun hg'
  refine ⟨ht,w,hw.mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_),h⟩
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

-- uses: trial output_eq output_fp SATInputCost.read_fp SATInputCost.read_eq RoundedPower.retain Poly.bind poly_of_fp
theorem ready (G : Builder Q) (hs : ∀ s : SATInput, Q (.sat s))
    (hb : Computed b) (hr : PowerRounding p) (h : SATLogRates.Fits α f b p)
    (u : SizeMode) : Ready u α f := by
  obtain ⟨D,J,K,_,hB,hJ,hgood⟩ := h.2.2 G.B G.C G.pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  have hg (x : Big N) : Good α f b p G.C D J K (satSize x.val) := hN _ x.property
  have h₁ := RoundedPower.retain (raw := fun x : Big N => padded x.val)
    (n := fun x => b (satSize x.val)) (hb read_fp)
    (fun x => congrArg b (read_eq x.val)) (fun x => (hg x).2.1) hr
  refine ⟨N,G.M,G.C*K,h₁.bind ?_⟩
  apply poly_of_fp (output_fp D J)
  intro y
  obtain ⟨m,hw,hm⟩ := y.property
  obtain ⟨ht,ht'⟩ := trial (u := u) G (hs _) hB (hg y.val.1) hm
  rw [hw,output_eq hJ ht]
  exact ht'

-- uses: ready SATEnvelope.decide SATEnvelope.packet
theorem solve (G : Builder Q) (hs : ∀ s : SATInput, Q (.sat s))
    (hb : Computed b) (hr : PowerRounding p) (h : SATLogRates.Fits α f b p)
    (hv : GroupDecision.Verifier) (ha : Approx u α) : SATExp f := by
  have hf : Growth f := ⟨h.1,h.2.1⟩
  exact SATEnvelope.decide hf
    (SATEnvelope.packet hf (ready G hs hb hr h u)) hv ha

end SantaClaus.SATLogProgram
