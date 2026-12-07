import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import Lax109476Proofs.RamBuildVector

/-!
# Costed flat LP-data builder from one indexed selector

The pinned `RamBuildVector` loop fills the matrix, right-hand-side, and
objective entries in the same flat order consumed by the existing LP tape
writer.  This FE wrapper discharges preservation of all represented query
fields and leaves only a fixed costed selector for one padded-KKT datum.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTFlatDataBuilder

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidStep
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open FairDivision.FE

private theorem preserveQuery {B k : ℕ}
    {c : Com} {σ τ : Env}
    (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Run B c σ τ k)
    (hfields : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars)
    (harrays : ∀ a ∈ ["fe.v", "fe.rho", "fe.M0", "fe.lam",
        "fe.w", "fe.xi", "fe.price", "fe.positiveXi"],
      ∀ s ∈ [".s", ".n", ".d"], a ++ s ∉ c.warrs) :
    q.Represented τ :=
  q.represented_frame h hr hfields harrays

theorem buildFlatProgramData_spec {r s : ℕ}
    (q : SpernerQPPaddedKKTQuery) (P : Program ℚ r s)
    (B M selectorCost : ℕ) (selector : Com)
    (hB : 1 < B)
    (hNB : (flatProgramData P).length < B)
    (hMB : M < B)
    (hheight : ∀ a ∈ flatProgramData P, Height a M)
    (hselector : ∀ i : Fin (flatProgramData P).length,
      Spec B
        (fun σ => q.Represented σ ∧
          σ.vars "build.i" = i.val ∧
          σ.vars "build.count" = (flatProgramData P).length)
        selector
        (fun _ τ => q.Represented τ ∧
          FractionOutput ((flatProgramData P).get i) τ)
        selectorCost)
    (hiFrame : "build.i" ∉ selector.wvars)
    (hnFrame : "build.count" ∉ selector.wvars)
    (haFrame : ∀ suffix ∈ Lax109476Proofs.RamCopy.suffixes,
      "fe.lp" ++ suffix ∉ selector.warrs) :
    Spec B
      (fun σ => q.Represented σ ∧
        Extents "fe.lp" (flatProgramData P).length σ ∧
        σ.vars "build.count" = (flatProgramData P).length)
      (Lax109476Proofs.RamBuildVector.build "fe.lp" selector)
      (fun _ τ => q.Represented τ ∧
        Represents "fe.lp" (flatProgramData P) τ ∧
        τ.vars "build.count" = (flatProgramData P).length)
      ((selectorCost + 56) * (flatProgramData P).length + 26) := by
  let data := flatProgramData P
  let v : Fin data.length → ℚ := data.get
  have hv : ∀ i : Fin data.length, Height (v i) M := by
    intro i
    exact hheight (data.get i) (List.get_mem data i)
  have hstore : Lax109476Proofs.RamBisectionLoop.preserves B
      q.Represented (storeReduced "fe.lp") := by
    intro σ τ k hr hq
    exact preserveQuery q hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hs
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hs with rfl | rfl | rfl <;> decide)
  have hzero : Lax109476Proofs.RamBisectionLoop.preserves B
      q.Represented
        (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.lp") := by
    intro σ τ k hr hq
    exact preserveQuery q hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hs
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hs with rfl | rfl | rfl <;> decide)
  have hsetBuild : ∀ σ t, q.Represented σ →
      q.Represented (σ.setVar "build.i" t) := by
    intro σ t hq
    simpa [SpernerQPPaddedKKTQuery.Represented,
      Lax109476Proofs.RamRationalArrays.Represents, Env.setVar] using hq
  have hsetVecI : ∀ σ t, q.Represented σ →
      q.Represented (σ.setVar "vec.i" t) := by
    intro σ t hq
    simpa [SpernerQPPaddedKKTQuery.Represented,
      Lax109476Proofs.RamRationalArrays.Represents, Env.setVar] using hq
  have hsetVecN : ∀ σ t, q.Represented σ →
      q.Represented (σ.setVar "vec.n" t) := by
    intro σ t hq
    simpa [SpernerQPPaddedKKTQuery.Represented,
      Lax109476Proofs.RamRationalArrays.Represents, Env.setVar] using hq
  have hsel : ∀ i : Fin data.length,
      Spec B
        (fun σ => q.Represented σ ∧
          σ.vars "build.i" = i.val ∧
          σ.vars "build.count" = data.length)
        selector
        (fun _ τ => q.Represented τ ∧
          FractionOutput (v i) τ)
        selectorCost := by
    intro i
    exact hselector i
  have hbuild := Lax109476Proofs.RamBuildVector.build_spec
    B M data.length selectorCost "fe.lp" v selector
    q.Represented hB hNB hMB hv hsel
    hiFrame hnFrame haFrame hstore hzero
    hsetBuild hsetVecI hsetVecN
  simpa only [data, v, List.ofFn_get] using hbuild

end FairDivision.FE.SpernerQPPaddedKKTFlatDataBuilder
