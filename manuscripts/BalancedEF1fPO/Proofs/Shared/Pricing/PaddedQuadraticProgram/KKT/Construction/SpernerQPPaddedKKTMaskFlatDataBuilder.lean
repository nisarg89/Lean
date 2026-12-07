import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTFlatDataBuilder
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskReadRAM
import Lax109476Proofs.RamBuildVector

/-!
# Costed LP data builder retaining the detected active-row mask

The indexed matrix/RHS selector reads `fe.mask` on its tightness branches.
The generic Lax builder accepts a caller-chosen invariant, so the FE
invariant carries both the represented query and the fixed mask array.
The builder writes only `fe.lp`, preserving the mask at every iteration.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTMaskFlatDataBuilder

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidStep
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open FairDivision.FE

def MaskedInvariant
    (q : SpernerQPPaddedKKTQuery) (σ : Env) : Prop :=
  q.Represented σ ∧ SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q σ

private theorem mask_frame {B K : ℕ} {c : Com} {σ τ : Env}
    (q : SpernerQPPaddedKKTQuery)
    (h : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q σ)
    (hr : Run B c σ τ K)
    (hf : "fe.mask" ∉ c.warrs) :
    SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ := by
  calc
    τ.arrs "fe.mask" = σ.arrs "fe.mask" := hr.frame_arr _ hf
    _ = SpernerQPPaddedKKTMaskReadRAM.bitWord
        (spernerQPDetectedTightMaskWord
          q.v q.rho q.M₀ q.w q.x q.D q.C) := h

private theorem query_frame {B K : ℕ} {c : Com} {σ τ : Env}
    (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars)
    (ha : ∀ a ∈ ["fe.v", "fe.rho", "fe.M0", "fe.lam",
        "fe.w", "fe.xi", "fe.price", "fe.positiveXi"],
      ∀ suffix ∈ [".s", ".n", ".d"], a ++ suffix ∉ c.warrs) :
    q.Represented τ :=
  q.represented_frame h hr hf ha

theorem buildMaskedFlatProgramData_spec {r s : ℕ}
    (q : SpernerQPPaddedKKTQuery) (P : Program ℚ r s)
    (B M selectorCost : ℕ) (selector : Com)
    (hB : 1 < B)
    (hNB : (flatProgramData P).length < B)
    (hMB : M < B)
    (hheight : ∀ a ∈ flatProgramData P, Height a M)
    (hselector : ∀ i : Fin (flatProgramData P).length,
      Spec B
        (fun σ => MaskedInvariant q σ ∧
          σ.vars "build.i" = i.val ∧
          σ.vars "build.count" = (flatProgramData P).length)
        selector
        (fun _ τ => MaskedInvariant q τ ∧
          FractionOutput ((flatProgramData P).get i) τ)
        selectorCost)
    (hiFrame : "build.i" ∉ selector.wvars)
    (hnFrame : "build.count" ∉ selector.wvars)
    (haFrame : ∀ suffix ∈ Lax109476Proofs.RamCopy.suffixes,
      "fe.lp" ++ suffix ∉ selector.warrs) :
    Spec B
      (fun σ => MaskedInvariant q σ ∧
        Extents "fe.lp" (flatProgramData P).length σ ∧
        σ.vars "build.count" = (flatProgramData P).length)
      (Lax109476Proofs.RamBuildVector.build "fe.lp" selector)
      (fun _ τ => MaskedInvariant q τ ∧
        Represents "fe.lp" (flatProgramData P) τ ∧
        τ.vars "build.count" = (flatProgramData P).length)
      ((selectorCost + 56) * (flatProgramData P).length + 26) := by
  let data := flatProgramData P
  let values : Fin data.length → ℚ := data.get
  have hvalues : ∀ i : Fin data.length, Height (values i) M := by
    intro i
    exact hheight (data.get i) (List.get_mem data i)
  have hstore : Lax109476Proofs.RamBisectionLoop.preserves B
      (MaskedInvariant q) (storeReduced "fe.lp") := by
    intro σ τ k hr ⟨hq, hm⟩
    constructor
    · exact query_frame q hq hr
        (by
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> decide)
        (by
          intro a ha suffix hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hs
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hs with rfl | rfl | rfl <;> decide)
    · exact mask_frame q hm hr (by decide)
  have hzero : Lax109476Proofs.RamBisectionLoop.preserves B
      (MaskedInvariant q)
        (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.lp") := by
    intro σ τ k hr ⟨hq, hm⟩
    constructor
    · exact query_frame q hq hr
        (by
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> decide)
        (by
          intro a ha suffix hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hs
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hs with rfl | rfl | rfl <;> decide)
    · exact mask_frame q hm hr (by decide)
  have hset : ∀ (field : String) (σ : Env) (t : ℕ),
      field ∈ ["build.i", "vec.i", "vec.n"] →
      MaskedInvariant q σ → MaskedInvariant q (σ.setVar field t) := by
    intro field σ t hf ⟨hq, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals constructor
    all_goals first
      | simpa [SpernerQPPaddedKKTQuery.Represented,
          Lax109476Proofs.RamRationalArrays.Represents, Env.setVar] using hq
      | simpa [SpernerQPPaddedKKTMaskReadRAM.MaskRepresented,
          Env.setVar] using hm
  have hsetBuild : ∀ σ t, MaskedInvariant q σ →
      MaskedInvariant q (σ.setVar "build.i" t) := by
    intro σ t h
    exact hset "build.i" σ t (by simp) h
  have hsetVecI : ∀ σ t, MaskedInvariant q σ →
      MaskedInvariant q (σ.setVar "vec.i" t) := by
    intro σ t h
    exact hset "vec.i" σ t (by simp) h
  have hsetVecN : ∀ σ t, MaskedInvariant q σ →
      MaskedInvariant q (σ.setVar "vec.n" t) := by
    intro σ t h
    exact hset "vec.n" σ t (by simp) h
  have hbuild := Lax109476Proofs.RamBuildVector.build_spec
    B M data.length selectorCost "fe.lp" values selector
    (MaskedInvariant q) hB hNB hMB hvalues hselector
    hiFrame hnFrame haFrame hstore hzero
    hsetBuild hsetVecI hsetVecN
  simpa only [data, values, List.ofFn_get] using hbuild

end FairDivision.FE.SpernerQPPaddedKKTMaskFlatDataBuilder
