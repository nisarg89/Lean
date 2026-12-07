import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Copy one local market descriptor into a global block

The six buyer and five listed-good groups are produced in local scratch
arrays. The market has one fixed global array for each descriptor field.
This step reads the local word at the block cursor and stores it at the
global prefix plus that cursor. The scratch array may have unused physical
capacity after the logical local block.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketSegmentCopyStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

/-- One word transfer from a local scratch array into a global field. -/
def copySegmentStep (src dst : String) : Com :=
  .seq
    (.store dst
      (.add (.var "segment.base") (.var "segment.i"))
      (.get src (.var "segment.i")))
    (.assign "segment.i"
      (.add (.var "segment.i") (.lit 1)))

/-- The local scratch array has the required words in its logical prefix.
Its physical length may be a uniform maximum capacity. -/
def SourcePrefix (src : String) («local» : List ℕ)
    (σ : Env) : Prop :=
  ∀ j (hj : j < «local».length),
    (σ.arrs src)[j]? = some «local»[j]

/-- The local block is exactly the slice of the global target beginning
at `base`. -/
def TargetSegment (target «local» : List ℕ)
    (base : ℕ) : Prop :=
  base + «local».length ≤ target.length ∧
  ∀ j (hj : j < «local».length)
    (hglobal : base + j < target.length),
    target[base + j] = «local»[j]

theorem copySegmentStep_run
    (src dst : String) (hneq : src ≠ dst)
    (target «local» : List ℕ) (base : ℕ)
    (hsegment : TargetSegment target «local» base)
    (i : Fin «local».length) (B : ℕ)
    (hNB : target.length < B)
    (hword : ∀ w ∈ «local», w < B)
    (σ : Env)
    (hi : σ.vars "segment.i" = i.val)
    (hbase : σ.vars "segment.base" = base)
    (hsource : SourcePrefix src «local» σ)
    (hprefix : PrefixFilled target
      (σ.arrs dst) (base + i.val)) :
    ∃ τ, Run B (copySegmentStep src dst) σ τ 10 ∧
      PrefixFilled target (τ.arrs dst)
        (base + (i.val + 1)) ∧
      τ.vars "segment.i" = i.val + 1 ∧
      τ.vars "segment.base" = base ∧
      SourcePrefix src «local» τ ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hlocalBound : i.val < B := by
    have hle := hsegment.1
    omega
  have hglobal : base + i.val < target.length := by
    have hle := hsegment.1
    omega
  have hglobalB : base + i.val < B := hglobal.trans hNB
  have hwordB : «local»[i.val] < B :=
    hword _ (List.getElem_mem i.isLt)
  have hidx : (Expr.var "segment.i").evalB B σ =
      some i.val := by
    simpa only [hi] using
      (evalB_var (B := B) (σ := σ)
        (x := "segment.i")
        (by simpa only [hi] using hlocalBound))
  have hbaseEval :
      (Expr.var "segment.base").evalB B σ =
        some base := by
    have hb : base < B := by omega
    simpa only [hbase] using
      (evalB_var (B := B) (σ := σ)
        (x := "segment.base")
        (by simpa only [hbase] using hb))
  have hglobalEval :
      (Expr.add (.var "segment.base")
        (.var "segment.i")).evalB B σ =
        some (base + i.val) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hbaseEval hidx hglobalB)
  have hvalue :
      (Expr.get src (.var "segment.i")).evalB B σ =
        some «local»[i.val] :=
    evalB_get hidx (hsource i.val i.isLt) hwordB
  have hdst : base + i.val < (σ.arrs dst).length := by
    rw [hprefix.1]
    exact hglobal
  let υ := σ.setArr dst (base + i.val) «local»[i.val]
  have hrStore : Run B
      (.store dst
        (.add (.var "segment.base") (.var "segment.i"))
        (.get src (.var "segment.i"))) σ υ 6 := by
    simpa [υ, Expr.size] using
      (Run.store hglobalEval hvalue hdst)
  have htarget : target[base + i.val] = «local»[i.val] :=
    hsegment.2 i.val i.isLt hglobal
  have hprefixυ : PrefixFilled target
      (υ.arrs dst) (base + i.val + 1) := by
    simpa [υ, Env.setArr, htarget] using
      (PrefixFilled.step target (σ.arrs dst)
        (base + i.val) hprefix hglobal)
  have hiυ : υ.vars "segment.i" = i.val := by
    simpa [υ] using hi
  have hnextB : i.val + 1 < B := by
    have hle := hsegment.1
    omega
  have hnext :
      (Expr.add (.var "segment.i") (.lit 1)).evalB B υ =
        some (i.val + 1) := by
    have hleft : (Expr.var "segment.i").evalB B υ =
        some i.val := by
      simpa only [hiυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "segment.i")
          (by simpa only [hiυ] using hlocalBound))
    have hright : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hleft hright hnextB)
  let τ := υ.setVar "segment.i" (i.val + 1)
  have hrInc : Run B
      (.assign "segment.i"
        (.add (.var "segment.i") (.lit 1))) υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnext)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [copySegmentStep, Nat.add_assoc] using
      hrStore.seq hrInc
  · simpa [τ, Nat.add_assoc] using hprefixυ
  · simp [τ, Env.setVar]
  · rw [hrInc.frame_var "segment.base" (by decide)]
    rw [hrStore.frame_var "segment.base" (by simp [Com.wvars])]
    exact hbase
  · intro j hj
    rw [hrInc.frame_arr src (by simp [Com.warrs])]
    rw [hrStore.frame_arr src (by
      simp [Com.warrs,hneq])]
    exact hsource j hj
  · exact (hrInc.frame_inp (by decide)).trans
      (hrStore.frame_inp (by simp [Com.reads]))
  · exact (hrInc.out_eq (by decide)).trans
      (hrStore.out_eq (by simp [Com.NoWrite]))

end MarketSegmentCopyStepRAM
end FairDivision.FE.Hardness
