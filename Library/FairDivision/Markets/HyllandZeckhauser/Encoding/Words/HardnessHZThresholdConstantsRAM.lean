import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketCounts
import Lax109476Proofs.RamRationalScalars

/-!
# Four fixed rational registers for the FE threshold decoder

The manuscript decoder subtracts its lower price endpoint, multiplies by
`2k`, and clips against zero and one. The fixed constants are written in
canonical sign, numerator, denominator form. Their sizes depend only on
the market scale, not on the HZ answer word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars

/-- Read-only arithmetic constants required by the coordinate program. -/
def CoordinateConstants (s : ThresholdMarketScale)
    (σ : Env) : Prop :=
  Value "threshold.lower" s.lowerEndpoint σ ∧
  Value "threshold.scale" (2 * (s.k : ℚ)) σ ∧
  Value "threshold.zero" 0 σ ∧
  Value "threshold.one" 1 σ

/-- Three literal register writes for a canonical rational constant. -/
def writeRationalConstant (name : String) (q : ℚ) : Com :=
  .seq (.assign (name ++ ".s") (.lit (rationalSign q)))
    (.seq (.assign (name ++ ".n") (.lit q.num.natAbs))
      (.assign (name ++ ".d") (.lit q.den)))

/-- The canonical registers represent exactly the literal rational. -/
theorem writeRationalConstant_spec
    (B : ℕ) (name : String) (q : ℚ)
    (hB : 1 < B)
    (hn : q.num.natAbs < B)
    (hd : q.den < B)
    (hsn : name ++ ".s" ≠ name ++ ".n")
    (hsd : name ++ ".s" ≠ name ++ ".d")
    (hnd : name ++ ".n" ≠ name ++ ".d") :
    Spec B (fun _ => True)
      (writeRationalConstant name q)
      (fun σ τ =>
        Value name q τ ∧
        τ.inp = σ.inp ∧
        τ.out = σ.out)
      6 := by
  intro σ _
  have hs : rationalSign q < B :=
    (rationalSign_le_one q).trans_lt hB
  let υ := σ.setVar (name ++ ".s") (rationalSign q)
  let θ := υ.setVar (name ++ ".n") q.num.natAbs
  let τ := θ.setVar (name ++ ".d") q.den
  have h₁ : Run B
      (.assign (name ++ ".s") (.lit (rationalSign q)))
      σ υ 2 := by
    simpa [υ] using
      (Run.assign (evalB_lit (B := B) (σ := σ) hs))
  have h₂ : Run B
      (.assign (name ++ ".n") (.lit q.num.natAbs))
      υ θ 2 := by
    simpa [θ] using
      (Run.assign (evalB_lit (B := B) (σ := υ) hn))
  have h₃ : Run B
      (.assign (name ++ ".d") (.lit q.den))
      θ τ 2 := by
    simpa [τ] using
      (Run.assign (evalB_lit (B := B) (σ := θ) hd))
  have hvalue : Value name q τ := by
    have hsign : τ.vars (name ++ ".s") =
        rationalSign q := by
      simp [τ, θ, υ, Env.setVar, hsn, hsd]
    have hnum : τ.vars (name ++ ".n") =
        q.num.natAbs := by
      simp [τ, θ, Env.setVar, hnd]
    have hden : τ.vars (name ++ ".d") =
        q.den := by
      simp [τ, Env.setVar]
    refine ⟨?_, hnum, hden, ?_⟩
    · rw [hsign, hnum, hden]
      exact canonical_fractionValue q
    · rw [hsign]
      exact rationalSign_le_one q
  refine ⟨τ, ?_, hvalue, ?_, ?_⟩
  · simpa [writeRationalConstant] using h₁.seq (h₂.seq h₃)
  · rw [h₃.frame_inp (by simp [Com.reads]),
      h₂.frame_inp (by simp [Com.reads]),
      h₁.frame_inp (by simp [Com.reads])]
  · rw [h₃.out_eq (by simp [Com.NoWrite]),
      h₂.out_eq (by simp [Com.NoWrite]),
      h₁.out_eq (by simp [Com.NoWrite])]

/-- Initialize every rational constant consumed by the high-price block
decoder. -/
def initializeThresholdConstants
    (s : ThresholdMarketScale) : Com :=
  .seq (writeRationalConstant
      "threshold.lower" s.lowerEndpoint)
    (.seq (writeRationalConstant
        "threshold.scale" (2 * (s.k : ℚ)))
      (.seq (writeRationalConstant
          "threshold.zero" 0)
        (writeRationalConstant
          "threshold.one" 1)))

/-- All four register triples are populated canonically at fixed cost.
The read-only constants do not alter the input or output tape. -/
theorem initializeThresholdConstants_spec
    (s : ThresholdMarketScale) (B : ℕ)
    (hB : 1 < B)
    (hlowerN : s.lowerEndpoint.num.natAbs < B)
    (hlowerD : s.lowerEndpoint.den < B)
    (hscaleN : (2 * (s.k : ℚ)).num.natAbs < B)
    (hscaleD : (2 * (s.k : ℚ)).den < B) :
    Spec B (fun _ => True)
      (initializeThresholdConstants s)
      (fun σ τ =>
        CoordinateConstants s τ ∧
        τ.inp = σ.inp ∧
        τ.out = σ.out)
      24 := by
  intro σ _
  have hframe {N : ℕ} {c : Com} {ρ κ : Env}
      {name : String} {q : ℚ}
      (hr : Run B c ρ κ N)
      (hs : name ++ ".s" ∉ c.wvars)
      (hn : name ++ ".n" ∉ c.wvars)
      (hd : name ++ ".d" ∉ c.wvars)
      (h : Value name q ρ) : Value name q κ := by
    unfold Value at h ⊢
    simpa only [hr.frame_var (name ++ ".s") hs,
      hr.frame_var (name ++ ".n") hn,
      hr.frame_var (name ++ ".d") hd] using h
  obtain ⟨υ, h₁, hlow, hinpυ, houtυ⟩ :=
    writeRationalConstant_spec B
      "threshold.lower" s.lowerEndpoint
      hB hlowerN hlowerD
      (by decide) (by decide) (by decide)
      σ trivial
  obtain ⟨θ, h₂, hscale, hinpθ, houtθ⟩ :=
    writeRationalConstant_spec B
      "threshold.scale" (2 * (s.k : ℚ))
      hB hscaleN hscaleD
      (by decide) (by decide) (by decide)
      υ trivial
  obtain ⟨ρ, h₃, hzero, hinpρ, houtρ⟩ :=
    writeRationalConstant_spec B
      "threshold.zero" 0
      hB (by simpa using (show 0 < B by omega)) (by simpa using hB)
      (by decide) (by decide) (by decide)
      θ trivial
  obtain ⟨τ, h₄, hone, hinpτ, houtτ⟩ :=
    writeRationalConstant_spec B
      "threshold.one" 1
      hB (by simpa using hB) (by simpa using hB)
      (by decide) (by decide) (by decide)
      ρ trivial
  have hlowτ : Value "threshold.lower"
      s.lowerEndpoint τ := by
    exact hframe (h₂.seq (h₃.seq h₄))
      (by simp [writeRationalConstant, Com.wvars])
      (by simp [writeRationalConstant, Com.wvars])
      (by simp [writeRationalConstant, Com.wvars]) hlow
  have hscaleτ : Value "threshold.scale"
      (2 * (s.k : ℚ)) τ := by
    exact hframe (h₃.seq h₄)
      (by simp [writeRationalConstant, Com.wvars])
      (by simp [writeRationalConstant, Com.wvars])
      (by simp [writeRationalConstant, Com.wvars]) hscale
  have hzeroτ : Value "threshold.zero" 0 τ := by
    exact hframe h₄
      (by simp [writeRationalConstant, Com.wvars])
      (by simp [writeRationalConstant, Com.wvars])
      (by simp [writeRationalConstant, Com.wvars]) hzero
  refine ⟨τ, ?_, ⟨hlowτ, hscaleτ,
    hzeroτ, hone⟩, ?_, ?_⟩
  · simpa [initializeThresholdConstants,
      Nat.add_assoc] using
      h₁.seq (h₂.seq (h₃.seq h₄))
  · rw [hinpτ, hinpρ, hinpθ, hinpυ]
  · rw [houtτ, houtρ, houtθ, houtυ]

end ThresholdMarketScale
end FairDivision.FE.Hardness
