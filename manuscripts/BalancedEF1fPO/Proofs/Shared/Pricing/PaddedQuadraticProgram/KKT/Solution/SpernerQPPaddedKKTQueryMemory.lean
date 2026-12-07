import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryReaderRAM
import Lax109476Proofs.RamRationalArrays
import Lax109476Proofs.RamEllipsoidStep
import Lax109476Proofs.RamReadBody

/-!
# FE recovery query represented in IMP+ state

The reader and the LP-entry builder share one concrete memory contract:
row-major valuation triples, three singleton rational triples, four query
vectors, and the dimension/cap registers.  Keeping this contract separate
from the parsing proof avoids restating its field order in every entry loop.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixStorage

def SpernerQPPaddedKKTQuery.InputExtents
    (q : SpernerQPPaddedKKTQuery) (σ : Env) : Prop :=
  Lax109476Proofs.RamEllipsoidStep.Extents "fe.v" (q.n * q.m) σ ∧
  Lax109476Proofs.RamEllipsoidStep.Extents "fe.rho" 1 σ ∧
  Lax109476Proofs.RamEllipsoidStep.Extents "fe.M0" 1 σ ∧
  Lax109476Proofs.RamEllipsoidStep.Extents "fe.lam" 1 σ ∧
  Lax109476Proofs.RamEllipsoidStep.Extents "fe.w" q.n σ ∧
  Lax109476Proofs.RamEllipsoidStep.Extents "fe.xi" q.n σ ∧
  Lax109476Proofs.RamEllipsoidStep.Extents "fe.price" q.m σ ∧
  Lax109476Proofs.RamEllipsoidStep.Extents "fe.positiveXi" q.n σ

def SpernerQPPaddedKKTQuery.Represented
    (q : SpernerQPPaddedKKTQuery) (σ : Env) : Prop :=
  σ.vars "fe.n" = q.n ∧ σ.vars "fe.m" = q.m ∧
  σ.vars "fe.D" = q.D ∧ σ.vars "fe.C" = q.C ∧
  Represents "fe.v" (flatten q.v) σ ∧
  Represents "fe.rho" [q.rho] σ ∧
  Represents "fe.M0" [q.M₀] σ ∧
  Represents "fe.lam" [q.lam] σ ∧
  Represents "fe.w" (List.ofFn q.w) σ ∧
  Represents "fe.xi" (List.ofFn q.x.xi) σ ∧
  Represents "fe.price" (List.ofFn q.x.price) σ ∧
  Represents "fe.positiveXi" (List.ofFn q.x.positiveXi) σ

theorem SpernerQPPaddedKKTQuery.represented_frame
    {B K : ℕ} {c : Com} {σ τ : Env}
    (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Lax808846Proofs.Reasoning.Run B c σ τ K)
    (hfields : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars)
    (harrays : ∀ a ∈ ["fe.v", "fe.rho", "fe.M0", "fe.lam",
        "fe.w", "fe.xi", "fe.price", "fe.positiveXi"],
      ∀ s ∈ [".s", ".n", ".d"], a ++ s ∉ c.warrs) :
    q.Represented τ := by
  rcases h with ⟨hn, hm, hD, hC, hv, hρ, hM₀, hlam,
    hw, hxi, hprice, hpositive⟩
  refine ⟨(hr.frame_var "fe.n" (hfields "fe.n" (by simp))).trans hn,
    (hr.frame_var "fe.m" (hfields "fe.m" (by simp))).trans hm,
    (hr.frame_var "fe.D" (hfields "fe.D" (by simp))).trans hD,
    (hr.frame_var "fe.C" (hfields "fe.C" (by simp))).trans hC,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact Lax109476Proofs.RamReadBody.represents_frame
        "fe.v" (flatten q.v) hv hr (harrays "fe.v" (by simp))
    | exact Lax109476Proofs.RamReadBody.represents_frame
        "fe.rho" [q.rho] hρ hr (harrays "fe.rho" (by simp))
    | exact Lax109476Proofs.RamReadBody.represents_frame
        "fe.M0" [q.M₀] hM₀ hr (harrays "fe.M0" (by simp))
    | exact Lax109476Proofs.RamReadBody.represents_frame
        "fe.lam" [q.lam] hlam hr (harrays "fe.lam" (by simp))
    | exact Lax109476Proofs.RamReadBody.represents_frame
        "fe.w" (List.ofFn q.w) hw hr (harrays "fe.w" (by simp))
    | exact Lax109476Proofs.RamReadBody.represents_frame
        "fe.xi" (List.ofFn q.x.xi) hxi hr (harrays "fe.xi" (by simp))
    | exact Lax109476Proofs.RamReadBody.represents_frame
        "fe.price" (List.ofFn q.x.price) hprice hr
        (harrays "fe.price" (by simp))
    | exact Lax109476Proofs.RamReadBody.represents_frame
        "fe.positiveXi" (List.ofFn q.x.positiveXi) hpositive hr
        (harrays "fe.positiveXi" (by simp))

end FairDivision.FE
