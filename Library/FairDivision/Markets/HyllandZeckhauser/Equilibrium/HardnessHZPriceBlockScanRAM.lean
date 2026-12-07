import ArithmeticPrograms.Rational.RamRationalArrayToScalar
import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceMinRAM
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceBlockFold
import Lax109476Proofs.RamRationalArrays

/-!
# Fixed costed RAM scan of a contiguous high-price block

This is the concrete 32-step loop used after the HZ answer parser has stored
its rational prices in Lax's three-array representation. It seeds the left
accumulator from the first price, probes `base + i` for `i = 0,...,31`, and
keeps the exact minimum. The duplicate first probe permits a uniform loop
invariant. Neither the allocation matrix nor unrelated price entries are
read by this command.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.FE.Hardness
namespace HZPriceBlockScanRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds

/-- Loading one contiguous price, comparing it with the current minimum,
and advancing the loop cursor. -/
def scanStep (a : String) : Com :=
  .seq (.assign "vec.i"
    (.add (.var "scan.base") (.var "scan.i")))
    (.seq (loadRight a)
      (.seq HZPriceMinRAM.minimumStep
        (.assign "scan.i"
          (.add (.var "scan.i") (.lit 1)))))

/-- The accumulator after `i` probes of the fixed block. -/
def blockPrefixMinimum (prices : List ℚ)
    (base i : ℕ) : ℚ :=
  pricePrefixMinimum
    (fun j => prices.getD (base + j) 0)
    (prices.getD base 0) i

/-- Semantic and physical state retained by one loop iteration. -/
def ScanInvariant (a : String) (prices : List ℚ)
    (base blockSize : ℕ) (σ : Env) : Prop :=
  Represents a prices σ ∧
  σ.vars "scan.base" = base ∧
  σ.vars "scan.limit" = blockSize ∧
  σ.vars "scan.i" ≤ blockSize ∧
  Value "left"
    (blockPrefixMinimum prices base (σ.vars "scan.i")) σ

/-- Uniform height bound for the running minimum. -/
theorem blockPrefixMinimum_height
    (prices : List ℚ) (base M : ℕ)
    (hbase : base < prices.length)
    (hp : ∀ q ∈ prices, Height q M) :
    ∀ k, base + k ≤ prices.length →
      Height (blockPrefixMinimum prices base k) M := by
  intro k
  induction k with
  | zero =>
      intro _
      change Height (prices.getD base 0) M
      rw [List.getD_eq_getElem _ _ hbase]
      exact hp prices[base] (List.getElem_mem hbase)
  | succ k ih =>
      intro hk
      have hprev : base + k ≤ prices.length := by omega
      have hidx : base + k < prices.length := by omega
      have hacc := ih hprev
      have hq : Height (prices.getD (base + k) 0) M := by
        rw [List.getD_eq_getElem _ _ hidx]
        exact hp prices[base + k] (List.getElem_mem hidx)
      rw [blockPrefixMinimum, pricePrefixMinimum_succ]
      change Height (min (blockPrefixMinimum prices base k)
        (prices.getD (base + k) 0)) M
      by_cases hle : blockPrefixMinimum prices base k ≤
          prices.getD (base + k) 0
      · rw [min_eq_left hle]
        exact hacc
      · rw [min_eq_right (le_of_not_ge hle)]
        exact hq

/-- One price-block step preserves the represented array and applies one
exact rational minimum. Its fixed instruction bound is independent of the
market dimension. -/
theorem scanStep_spec
    (B M : ℕ) (a : String) (prices : List ℚ)
    (base blockSize : ℕ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hN : prices.length < B)
    (hblock : base + blockSize ≤ prices.length)
    (hp : ∀ q ∈ prices, Height q M) :
    Spec B
      (fun σ => ScanInvariant a prices base blockSize σ ∧
        σ.vars "scan.i" < blockSize)
      (scanStep a)
      (fun σ τ =>
        ScanInvariant a prices base blockSize τ ∧
        τ.vars "scan.i" = σ.vars "scan.i" + 1)
      77 := by
  intro σ ⟨⟨hrep, hbase, hlimit, hle, hleft⟩, hlt⟩
  let i := σ.vars "scan.i"
  let j := base + i
  have hj : j < prices.length := by
    dsimp [i, j]
    omega
  have hjB : j < B := hj.trans hN
  have hbaseB : base < B := by omega
  have hiB : i < B := by dsimp [i]; omega
  have honeB : 1 < B := by nlinarith
  have hbaseEval : (Expr.var "scan.base").evalB B σ = some base := by
    simpa only [hbase] using
      (evalB_var (B := B) (σ := σ) (x := "scan.base")
        (by simpa only [hbase] using hbaseB))
  have hiEval : (Expr.var "scan.i").evalB B σ = some i :=
    evalB_var hiB
  have hsum :
      (Expr.add (.var "scan.base") (.var "scan.i")).evalB B σ =
        some j := by
    simpa only [Bop.apply_add, j] using
      (evalB_bin (op := .add) hbaseEval hiEval
        (by simpa only [Bop.apply_add, j] using hjB))
  let υ := σ.setVar "vec.i" j
  have hset : Run B
      (.assign "vec.i"
        (.add (.var "scan.base") (.var "scan.i")))
      σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign hsum
  have hrepυ : Represents a prices υ := by
    simpa [υ, Represents] using hrep
  have hvecυ : υ.vars "vec.i" = j := by simp [υ]
  have hleftυ : Value "left"
      (blockPrefixMinimum prices base i) υ := by
    simpa [Value, υ, i] using hleft
  have hq : Height prices[j] M :=
    hp prices[j] (List.getElem_mem hj)
  obtain ⟨θ, hload, hright, _, harr, hls, hln, hld⟩ :=
    loadRight_frame_spec B a prices j hj honeB hjB
      (hq.1.trans_lt (by nlinarith : M < B))
      (hq.2.trans_lt (by nlinarith : M < B))
      υ ⟨hrepυ, hvecυ⟩
  have hleftθ : Value "left"
      (blockPrefixMinimum prices base i) θ := by
    change Lax109476Proofs.RamRational.fractionValue
      (θ.vars "left.s") (θ.vars "left.n") (θ.vars "left.d") =
        blockPrefixMinimum prices base i ∧
      θ.vars "left.n" = (blockPrefixMinimum prices base i).num.natAbs ∧
      θ.vars "left.d" = (blockPrefixMinimum prices base i).den ∧
      θ.vars "left.s" ≤ 1
    change Lax109476Proofs.RamRational.fractionValue
      (υ.vars "left.s") (υ.vars "left.n") (υ.vars "left.d") =
        blockPrefixMinimum prices base i ∧
      υ.vars "left.n" = (blockPrefixMinimum prices base i).num.natAbs ∧
      υ.vars "left.d" = (blockPrefixMinimum prices base i).den ∧
      υ.vars "left.s" ≤ 1 at hleftυ
    simpa only [hls, hln, hld] using hleftυ
  have hrightθ : Value "right" prices[j] θ :=
    value_right_of_output prices[j] θ hright
  have haccHeight :
      Height (blockPrefixMinimum prices base i) M := by
    exact blockPrefixMinimum_height prices base M
      (by omega) hp i (by dsimp [i]; omega)
  obtain ⟨ξ, hmin, hminLeft, _⟩ :=
    HZPriceMinRAM.minimumStep_spec B M
      (blockPrefixMinimum prices base i) prices[j]
      hB haccHeight hq θ ⟨hleftθ, hrightθ⟩
  have hscanξ : ξ.vars "scan.i" = i := by
    rw [hmin.frame_var "scan.i" (by decide),
      hload.frame_var "scan.i" (by simp [loadRight, Com.wvars])]
    simp [υ, i]
  have hnextB : i + 1 < B := by omega
  have hiEvalξ : (Expr.var "scan.i").evalB B ξ = some i := by
    simpa only [hscanξ] using
      (evalB_var (B := B) (σ := ξ) (x := "scan.i")
        (by simpa only [hscanξ] using hiB))
  have hincExpr :
      (Expr.add (.var "scan.i") (.lit 1)).evalB B ξ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEvalξ (evalB_lit honeB)
        (by simpa only [Bop.apply_add] using hnextB))
  let τ := ξ.setVar "scan.i" (i + 1)
  have hinc : Run B
      (.assign "scan.i"
        (.add (.var "scan.i") (.lit 1))) ξ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hincExpr
  have hrun : Run B (scanStep a) σ τ 77 := by
    simpa only [scanStep] using
      hset.seq (hload.seq (hmin.seq hinc))
  have hrepτ : Represents a prices τ := by
    have harras : τ.arrs = σ.arrs :=
      hrun.frame_arrs_eqOn (by simp [scanStep, loadRight, HZPriceMinRAM.minimumStep,
        Lax109476Proofs.RamComparison.compareFraction,
        Lax109476Proofs.RamScalarCopy.copy, Com.warrs])
    simpa [Represents, harras] using hrep
  have hbaseτ : τ.vars "scan.base" = base := by
    rw [hrun.frame_var "scan.base" (by simp [scanStep, loadRight, HZPriceMinRAM.minimumStep,
        Lax109476Proofs.RamComparison.compareFraction,
        Lax109476Proofs.RamScalarCopy.copy, Com.wvars])]
    exact hbase
  have hlimitτ : τ.vars "scan.limit" = blockSize := by
    rw [hrun.frame_var "scan.limit" (by simp [scanStep, loadRight, HZPriceMinRAM.minimumStep,
        Lax109476Proofs.RamComparison.compareFraction,
        Lax109476Proofs.RamScalarCopy.copy, Com.wvars])]
    exact hlimit
  have hleftτ : Value "left"
      (blockPrefixMinimum prices base (i + 1)) τ := by
    have hminτ : Value "left"
        (min (blockPrefixMinimum prices base i) prices[j]) τ := by
      unfold Value at hminLeft ⊢
      simpa [τ] using hminLeft
    have hget : prices.getD (base + i) 0 = prices[j] := by
      change prices.getD j 0 = prices[j]
      exact List.getD_eq_getElem _ _ hj
    rw [blockPrefixMinimum, pricePrefixMinimum_succ]
    change Value "left" (min (blockPrefixMinimum prices base i)
      (prices.getD (base + i) 0)) τ
    rw [hget]
    exact hminτ
  refine ⟨τ, hrun, ?_, by simp [τ, i]⟩
  refine ⟨hrepτ, hbaseτ, hlimitτ, ?_, ?_⟩
  · simpa [τ] using Nat.succ_le_of_lt hlt
  · simpa [τ] using hleftτ

/-- Seed the accumulator from the first price and run the complete fixed
block scan. The output is the exact sequential minimum. -/
def scanBlock (a : String) : Com :=
  .seq (.assign "vec.i" (.var "scan.base"))
    (.seq (loadLeft a)
      (.seq (.assign "scan.i" (.lit 0))
        (.while (.lt (.var "scan.i") (.var "scan.limit"))
          (scanStep a))))

/-- Instruction-cost theorem for the complete block traversal. The bound
is `81 * blockSize + 17`; the FE specialization has `blockSize = 32`. -/
theorem scanBlock_spec
    (B M : ℕ) (a : String) (prices : List ℚ)
    (base blockSize : ℕ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hN : prices.length < B)
    (hbase : base < prices.length)
    (hblock : base + blockSize ≤ prices.length)
    (hp : ∀ q ∈ prices, Height q M) :
    Spec B
      (fun σ => Represents a prices σ ∧
        σ.vars "scan.base" = base ∧
        σ.vars "scan.limit" = blockSize)
      (scanBlock a)
      (fun _ τ =>
        Represents a prices τ ∧
        Value "left"
          (blockPrefixMinimum prices base blockSize) τ ∧
        τ.vars "scan.i" = blockSize)
      (81 * blockSize + 17) := by
  have honeB : 1 < B := by nlinarith
  have hbaseB : base < B := hbase.trans hN
  let I := ScanInvariant a prices base blockSize
  have hstep := scanStep_spec B M a prices base blockSize
    hB hN hblock hp
  have hloop := Spec.forRangeZero "scan.i" "scan.limit"
    I blockSize 77
    (by omega : blockSize < B)
    (fun _ h => h.2.2.2.1)
    (fun _ h => h.2.2.1)
    hstep
  intro σ ⟨hrep, hσbase, hσlimit⟩
  let υ := σ.setVar "vec.i" base
  have hset : Run B (.assign "vec.i" (.var "scan.base"))
      σ υ 2 := by
    simpa [υ, hσbase, Expr.size] using
      (Run.assign
        (evalB_var (B := B) (σ := σ)
          (x := "scan.base") (by simpa [hσbase] using hbaseB)))
  have hrepυ : Represents a prices υ := by
    simpa [υ, Represents] using hrep
  have hvecυ : υ.vars "vec.i" = base := by simp [υ]
  have hq : Height prices[base] M :=
    hp prices[base] (List.getElem_mem hbase)
  obtain ⟨θ, hload, hleftOutput⟩ :=
    loadLeft_spec B a prices base hbase honeB hbaseB
      (hq.1.trans_lt (by nlinarith : M < B))
      (hq.2.trans_lt (by nlinarith : M < B))
      υ ⟨hrepυ, hvecυ⟩
  have hrepθ : Represents a prices θ := by
    have harr : θ.arrs = υ.arrs :=
      hload.frame_arrs_eqOn (by simp [loadLeft, Com.warrs])
    simpa [Represents, harr, υ] using hrep
  have hbaseθ : θ.vars "scan.base" = base := by
    rw [hload.frame_var "scan.base" (by simp [loadLeft, Com.wvars])]
    simpa [υ] using hσbase
  have hlimitθ : θ.vars "scan.limit" = blockSize := by
    rw [hload.frame_var "scan.limit" (by simp [loadLeft, Com.wvars])]
    simpa [υ] using hσlimit
  have hleftθ : Value "left" prices[base] θ :=
    value_left_of_output prices[base] θ hleftOutput
  have hpre : I (θ.setVar "scan.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [Represents] using hrepθ
    · simpa using hbaseθ
    · simpa using hlimitθ
    · simp
    · change Value "left" (blockPrefixMinimum prices base 0)
        (θ.setVar "scan.i" 0)
      rw [blockPrefixMinimum, pricePrefixMinimum_zero,
        List.getD_eq_getElem _ _ hbase]
      simpa [Value, Env.setVar] using hleftθ
  obtain ⟨τ, hrLoop, hfinal, hidx⟩ := hloop θ hpre
  have hrun : Run B (scanBlock a) σ τ
      (81 * blockSize + 17) := by
    have hr := hset.seq (hload.seq hrLoop)
    simpa only [scanBlock] using
      hr.mono (K' := 81 * blockSize + 17) (by omega)
  exact ⟨τ, hrun, hfinal.1,
    by simpa only [hidx] using hfinal.2.2.2.2, hidx⟩

end HZPriceBlockScanRAM
end FairDivision.FE.Hardness
