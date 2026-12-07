import Lax109476Proofs.RamRationalScalars

/-!
# Frame preservation for one stored exact rational

A command which does not write the three scalar registers of a stored
rational preserves its reduced-value predicate. This small shared lemma is
used by the FE label arithmetic chain.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.RamStoredRationalFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars

/-- Frame preservation of a named rational scalar under an IMP+ run. -/
theorem value_frame {B K : ℕ} {c : Com}
    {σ τ : Env} {name : String} {q : ℚ}
    (hr : Run B c σ τ K)
    (hs : name ++ ".s" ∉ c.wvars)
    (hn : name ++ ".n" ∉ c.wvars)
    (hd : name ++ ".d" ∉ c.wvars)
    (h : Value name q σ) : Value name q τ := by
  unfold Value at h ⊢
  simpa only [hr.frame_var (name ++ ".s") hs,
    hr.frame_var (name ++ ".n") hn,
    hr.frame_var (name ++ ".d") hd] using h

end FairDivision.Optimization.RamStoredRationalFrame
