import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Words.SpernerNaturalTwoPowerRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerRegisterBitLength
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotIntegerMeshBudget
import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.KKT.SpernerGramDenominatorRAM
import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.Construction.SpernerQPCallerPolynomialExprBounds
import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.Construction.SpernerQPCallerExprFitValue
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Physical instance-only common-label mesh computation

This fixed source reads the four ordinary integer fields already produced
by scaling and the V/Pareto-gap scans. It measures their binary lengths,
computes the constructive LP row and column counts, forms the polynomial
integer-coefficient exponent, then reuses the existing factorial, power and
bit-length routines for the Gram gap and power-of-two mesh. The source has
no vertex, active set, slot assignment or oracle input.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace FairDivision.FE.SpernerRecordedSlotMeshRAM

open FairDivision.FE SpernerRecordedSlotIntegerMeshBudget SpernerGramDenominatorRAM
open SpernerQPCallerPolynomialExprRAM SpernerQPCallerPolynomialExprRAM.NatExpr
open SpernerQPCallerControlRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamBitLength Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalSizeBounds

private def nE : NatExpr := .reg "param.n"
private def mE : NatExpr := .reg "param.m"
private def add (a b : NatExpr) : NatExpr := .add a b
private def mul (a b : NatExpr) : NatExpr := .mul a b
private def sq (a : NatExpr) : NatExpr := mul a a

/-- Only the quotient uses division; all later expressions are polynomial. -/
def dataExpr : NatExpr :=
  add (.lit 16) (add (.reg "mesh.nbits") (add (.reg "mesh.mbits")
    (add (.reg "mesh.Vbits") (.reg "mesh.Dbits"))))
def slotExpr : NatExpr := mul nE (mul (.lit 2) (add (.reg "param.r") (.lit 1)))
def edgeExpr : NatExpr := mul mE (.reg "mesh.slots")
def slotRowExpr : NatExpr := add mE (add mE (add (.reg "mesh.slots")
  (add nE (add nE (.reg "mesh.edges")))))
def qpRowExpr : NatExpr := add (add (mul nE mE) (mul (.lit 5) nE)) (mul (.lit 2) mE)
def qpColExpr : NatExpr := add nE (add mE nE)
def queryRowExpr : NatExpr := add (mul (.lit 4) (.reg "mesh.qprows"))
  (add (mul (.lit 2) (.reg "mesh.qpcols"))
    (add mE (add (.reg "mesh.slotrows") (add (.reg "mesh.edges") (.lit 1)))))
def rowExpr : NatExpr := add (.lit 1)
  (add (mul nE (add (.reg "mesh.queryrows") (add (sq nE) nE)))
    (add (sq nE) (add nE (add nE (mul nE (sq nE))))))
def freeExpr : NatExpr := add (.lit 1) (mul nE
  (add nE (add (.reg "mesh.qpcols")
    (add (.reg "mesh.qprows") (.reg "mesh.slotrows")))))
def entriesExpr : NatExpr := mul (.reg "gap.rows")
  (add (add (.reg "mesh.free") (.reg "mesh.free"))
    (add (.reg "gap.rows") (.lit 1)))
def coefficientExpr : NatExpr := add (.lit 5)
  (mul (mul (mul (mul (.lit 1024) (add nE (.lit 1))) (add mE (.lit 1)))
    (add (mul nE mE) (.lit 66))) (.reg "mesh.data"))
def exponentExpr : NatExpr := add (.lit 2)
  (mul (add (.reg "mesh.entries") (.lit 1)) (.reg "mesh.coefficientBits"))

def arithmetic : Com :=
  .seq (measure "param.n" "mesh.nbits")
  (.seq (measure "param.m" "mesh.mbits")
  (.seq (measure "param.V" "mesh.Vbits")
  (.seq (measure "param.D" "mesh.Dbits")
  (.seq (.assign "param.r" (.div (.var "param.m") (.var "param.n")))
  (.seq (NatExpr.assign "mesh.data" dataExpr)
  (.seq (NatExpr.assign "mesh.slots" slotExpr)
  (.seq (NatExpr.assign "mesh.edges" edgeExpr)
  (.seq (NatExpr.assign "mesh.slotrows" slotRowExpr)
  (.seq (NatExpr.assign "mesh.qprows" qpRowExpr)
  (.seq (NatExpr.assign "mesh.qpcols" qpColExpr)
  (.seq (NatExpr.assign "mesh.queryrows" queryRowExpr)
  (.seq (NatExpr.assign "gap.rows" rowExpr)
  (.seq (NatExpr.assign "mesh.free" freeExpr)
  (.seq (NatExpr.assign "mesh.entries" entriesExpr)
  (.seq (NatExpr.assign "mesh.coefficientBits" coefficientExpr)
    (NatExpr.assign "mesh.exponent" exponentExpr))))))))))))))))

def expressionCost : ℕ :=
  [dataExpr, slotExpr, edgeExpr, slotRowExpr, qpRowExpr, qpColExpr,
    queryRowExpr, rowExpr, freeExpr, entriesExpr, coefficientExpr, exponentExpr].foldl
      (fun total e => total + (1 + e.code.size)) 0

def arithmeticCost (n m V D : ℕ) : ℕ :=
  12 * (n.size + m.size + V.size + D.size) + 44 + expressionCost

def A (n m V D : ℕ) : ℕ := n + m + V + D + 1024

def sourceBound (n m V D : ℕ) : ℕ :=
  A n m V D ^ 32768 +
    gramBase (SpernerRecordedSlotCommonLP.rows n m) (bound n m V D) +
      meshBase n (gap n m V D) + 64

/-- All ordinary polynomial intermediates fit the same modest power of A.
The exponential coefficient and Gram values are handled in separate leaves. -/
theorem intermediate_bounds (n m V D : ℕ) :
    let K := A n m V D ^ 64
    n ≤ K ∧ m ≤ K ∧ V ≤ K ∧ D ≤ K ∧ m / n ≤ K ∧
    dataSize n m V D ≤ K ∧
    SpernerRecordedSlotLPCode.slotCount n m ≤ K ∧
    SpernerRecordedSlotLPCode.edgeCount n m ≤ K ∧
    SpernerRecordedSlotLPCode.rowCount n m ≤ K ∧
    spernerQPRowCount n m ≤ K ∧ spernerQPVarCount n m ≤ K ∧
    SpernerRecordedSlotCommonLP.queryRowCount n m ≤ K ∧
    SpernerRecordedSlotCommonLP.rows n m ≤ K ∧
    SpernerRecordedSlotCommonLP.freeColumns n m ≤ K ∧
    SpernerRecordedSlotCommonLP.augmentedEntries n m ≤ K ∧
    coefficientBits n m V D ≤ K ∧ exponent n m V D ≤ K := by
  let a := A n m V D
  have ha : 1024 ≤ a := by unfold a A; omega
  have hn : n ≤ a := by unfold a A; omega
  have hm : m ≤ a := by unfold a A; omega
  have hV : V ≤ a := by unfold a A; omega
  have hD : D ≤ a := by unfold a A; omega
  have hr := (Nat.div_le_self m n).trans hm
  have hdata : dataSize n m V D ≤ a := by
    have hnS := size_le_self n
    have hmS := size_le_self m
    have hVS := size_le_self V
    have hDS := size_le_self D
    unfold dataSize a A
    omega
  obtain ⟨hrows, hfree⟩ := SpernerRecordedSlotCommonLP.code_counts_le n m
  have hslots : SpernerRecordedSlotLPCode.slotCount n m ≤ 4 * a ^ 2 := by
    unfold SpernerRecordedSlotLPCode.slotCount
    nlinarith
  have hedges : SpernerRecordedSlotLPCode.edgeCount n m ≤ 4 * a ^ 3 := by
    unfold SpernerRecordedSlotLPCode.edgeCount
    nlinarith
  have hslotrows : SpernerRecordedSlotLPCode.rowCount n m ≤ 16 * a ^ 3 := by
    unfold SpernerRecordedSlotLPCode.rowCount
    nlinarith
  have hqp : spernerQPRowCount n m ≤ 8 * a ^ 2 := by
    unfold spernerQPRowCount
    nlinarith
  have hqc : spernerQPVarCount n m ≤ 3 * a := by unfold spernerQPVarCount; omega
  have hqr : SpernerRecordedSlotCommonLP.queryRowCount n m ≤ 128 * a ^ 3 := by
    unfold SpernerRecordedSlotCommonLP.queryRowCount
    nlinarith
  have larger (x y : ℕ) (h : x ≤ y) : a ^ x ≤ a ^ y := Nat.pow_le_pow_right (by omega) h
  have atLeast (k t : ℕ) (h : k ≤ 1024 ^ t) : k ≤ a ^ t := h.trans (Nat.pow_le_pow_left ha t)
  have hrow : SpernerRecordedSlotCommonLP.rows n m ≤ a ^ 8 := by
    rw [SpernerRecordedSlotCommonLP.rows, SpernerRecordedSlotCommonLP.card_rows]
    have hb : 256 * (n + 1) ^ 3 * (m + 1) ^ 2 ≤ a ^ 8 := by
      calc
        _ ≤ 256 * (2 * a) ^ 3 * (2 * a) ^ 2 := by gcongr <;> omega
        _ = 8192 * a ^ 5 := by ring
        _ ≤ a ^ 3 * a ^ 5 := Nat.mul_le_mul_right _ (atLeast 8192 3 (by decide))
        _ = a ^ 8 := by ring
    exact hrows.trans hb
  have hcol : SpernerRecordedSlotCommonLP.freeColumns n m ≤ a ^ 7 := by
    rw [SpernerRecordedSlotCommonLP.freeColumns, SpernerRecordedSlotCommonLP.card_freeColumns]
    have hb : 64 * (n + 1) ^ 2 * (m + 1) ^ 2 ≤ a ^ 7 := by
      calc
        _ ≤ 64 * (2 * a) ^ 2 * (2 * a) ^ 2 := by gcongr <;> omega
        _ = 1024 * a ^ 4 := by ring
        _ ≤ a ^ 3 * a ^ 4 := Nat.mul_le_mul_right _ (atLeast 1024 3 (by decide))
        _ = a ^ 7 := by ring
    exact hfree.trans hb
  have hentries : SpernerRecordedSlotCommonLP.augmentedEntries n m ≤ a ^ 18 := by
    unfold SpernerRecordedSlotCommonLP.augmentedEntries SpernerRecordedSlotCommonLP.columns
    have h7 := hcol.trans (larger 7 8 (by decide))
    have hpos : 1 ≤ a ^ 8 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ a ^ 8 * (4 * a ^ 8) := Nat.mul_le_mul hrow (by omega)
      _ = 4 * a ^ 16 := by ring
      _ ≤ a ^ 2 * a ^ 16 := Nat.mul_le_mul_right _ (atLeast 4 2 (by decide))
      _ = _ := by ring
  have hcoefficient : coefficientBits n m V D ≤ a ^ 9 := by
    unfold coefficientBits
    have hnm : n * m + 66 ≤ 2 * a ^ 2 := by nlinarith
    calc
      _ ≤ 5 + 1024 * (2 * a) * (2 * a) * (2 * a ^ 2) * a := by gcongr <;> omega
      _ = 5 + 8192 * a ^ 5 := by ring
      _ ≤ 8197 * a ^ 5 := by have hp : 1 ≤ a ^ 5 := Nat.one_le_pow _ _ (by omega); omega
      _ ≤ a ^ 4 * a ^ 5 := Nat.mul_le_mul_right _ (atLeast 8197 4 (by decide))
      _ = _ := by ring
  have hexponent : exponent n m V D ≤ a ^ 29 := by
    have hp : 1 ≤ a ^ 18 := Nat.one_le_pow _ _ (by omega)
    have h27 : 1 ≤ a ^ 27 := Nat.one_le_pow _ _ (by omega)
    unfold exponent
    calc
      _ ≤ 2 + (2 * a ^ 18) * a ^ 9 := Nat.add_le_add_left (Nat.mul_le_mul (by omega) hcoefficient) _
      _ = 2 + 2 * a ^ 27 := by ring
      _ ≤ 4 * a ^ 27 := by omega
      _ ≤ a ^ 2 * a ^ 27 := Nat.mul_le_mul_right _ (atLeast 4 2 (by decide))
      _ = _ := by ring
  have hpow (k : ℕ) (hk : k ≤ 64) : a ^ k ≤ a ^ 64 :=
    Nat.pow_le_pow_right (by omega) hk
  have base : a ≤ a ^ 64 := Nat.le_self_pow (by decide) _
  have multiple (k j : ℕ) (hk : k ≤ a) (hj : j + 1 ≤ 64) : k * a ^ j ≤ a ^ 64 := by
    calc
      _ ≤ a * a ^ j := Nat.mul_le_mul_right _ hk
      _ = a ^ (j + 1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ _ := hpow _ hj
  dsimp only
  change n ≤ a ^ 64 ∧ _
  exact ⟨hn.trans base, hm.trans base,hV.trans base,hD.trans base,hr.trans base,hdata.trans base,
    hslots.trans (multiple 4 2 (by omega) (by decide)), hedges.trans (multiple 4 3 (by omega) (by decide)),
    hslotrows.trans (multiple 16 3 (by omega) (by decide)), hqp.trans (multiple 8 2 (by omega) (by decide)),
    hqc.trans (by simpa using multiple 3 1 (by omega) (by decide)), hqr.trans (multiple 128 3 (by omega) (by decide)),
    hrow.trans (hpow 8 (by decide)), hcol.trans (hpow 7 (by decide)),
    hentries.trans (hpow 18 (by decide)), hcoefficient.trans (hpow 9 (by decide)),
    hexponent.trans (hpow 29 (by decide))⟩

private theorem expression_fits (n m V D : ℕ) (σ : Env) (e : NatExpr)
    (hregs : e.RegsLe (A n m V D ^ 64) σ)
    (hlits : e.LiteralsLe (A n m V D ^ 64)) (hsize : e.code.size ≤ 256) :
    e.Fits (sourceBound n m V D) σ := by
  let a := A n m V D
  have ha : 1024 ≤ a := by unfold a A; omega
  apply Fits_of_syntacticUpper_lt _ (a ^ 64) σ e hregs
  have h2 : 2 ≤ a ^ 64 := (show 2 ≤ a by omega).trans (Nat.le_self_pow (by decide) _)
  have h := syntacticUpper_le_pow_codeSize (a ^ 64) e h2 hlits
  have hstep : a ^ 64 + 2 ≤ a ^ 65 := by
    calc
      _ ≤ a ^ 64 * 2 := by omega
      _ ≤ a ^ 64 * a := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (pow_succ a 64).symm
  have hp : (a ^ 64 + 2) ^ e.code.size ≤ a ^ (65 * 256) := by
    calc
      _ ≤ (a ^ 65) ^ e.code.size := Nat.pow_le_pow_left hstep _
      _ = a ^ (65 * e.code.size) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hsize)
  have hlast : a ^ (65 * 256) < a ^ 32768 := Nat.pow_lt_pow_right (by omega) (by decide)
  have hresource : a ^ 32768 ≤ sourceBound n m V D := by
    dsimp only [a,sourceBound]
    omega
  exact h.trans_lt (hp.trans_lt (hlast.trans_le hresource))

/-- The exact fixed polynomial arithmetic from the measured four fields. -/
theorem arithmetic_spec (n m V D : ℕ) :
    Spec (sourceBound n m V D)
      (fun σ => σ.vars "param.n" = n ∧ σ.vars "param.m" = m ∧
        σ.vars "param.V" = V ∧ σ.vars "param.D" = D)
      arithmetic
      (fun σ τ => τ.vars "gap.rows" = SpernerRecordedSlotCommonLP.rows n m ∧
        τ.vars "mesh.free" = SpernerRecordedSlotCommonLP.freeColumns n m ∧
        τ.vars "mesh.exponent" = exponent n m V D ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (arithmeticCost n m V D) := by
  have hb := intermediate_bounds n m V D
  have hsmall : ∀ x ≤ A n m V D ^ 64, x < sourceBound n m V D := by
    intro x hx
    apply hx.trans_lt
    have hA : 1 < A n m V D := by unfold A; omega
    exact (Nat.pow_lt_pow_right hA (by decide : 64 < 32768)).trans_le
      (by unfold sourceBound; omega)
  have hbase : 2 < sourceBound n m V D := by unfold sourceBound gramBase; omega
  have hnB := hsmall n hb.1
  have hmB := hsmall m hb.2.1
  have hVB := hsmall V hb.2.2.1
  have hDB := hsmall D hb.2.2.2.1
  let B := sourceBound n m V D
  let K := A n m V D ^ 64
  have litBound : 1024 ≤ K := by
    exact (show 1024 ≤ A n m V D by unfold A; omega).trans (Nat.le_self_pow (by decide) _)
  have hns := (size_le_self n).trans hb.1
  have hms := (size_le_self m).trans hb.2.1
  have hVs := (size_le_self V).trans hb.2.2.1
  have hDs := (size_le_self D).trans hb.2.2.2.1
  have execute (dst : String) (e : NatExpr) (σ : Env) (v : ℕ)
      (regs : e.RegsLe K σ) (lits : e.LiteralsLe K) (size : e.code.size ≤ 256)
      (value : e.value σ = v) : Run B (NatExpr.assign dst e) σ (σ.setVar dst v) (1 + e.code.size) := by
    rw [← value]
    exact Run.assign (evalB_of_fits _ _ _ (expression_fits n m V D σ e regs lits size))
  intro σ ⟨hn,hm,hV,hD⟩
  obtain ⟨u₁,rn,nb,_,_,_⟩ := measure_spec "param.n" "mesh.nbits" B n hbase hnB σ hn
  obtain ⟨u₂,rm,mb,_,_,_⟩ := measure_spec "param.m" "mesh.mbits" B m hbase hmB u₁
    ((rn.frame_var _ (by decide)).trans hm)
  obtain ⟨u₃,rv,vb,_,_,_⟩ := measure_spec "param.V" "mesh.Vbits" B V hbase hVB u₂
    (((rn.seq rm).frame_var _ (by decide)).trans hV)
  obtain ⟨u₄,rd,db,_,_,_⟩ := measure_spec "param.D" "mesh.Dbits" B D hbase hDB u₃
    (((rn.seq (rm.seq rv)).frame_var _ (by decide)).trans hD)
  have n₄ : u₄.vars "param.n" = n := ((rn.seq (rm.seq (rv.seq rd))).frame_var _ (by decide)).trans hn
  have m₄ : u₄.vars "param.m" = m := ((rn.seq (rm.seq (rv.seq rd))).frame_var _ (by decide)).trans hm
  have nb₄ : u₄.vars "mesh.nbits" = n.size := ((rm.seq (rv.seq rd)).frame_var _ (by decide)).trans nb
  have mb₄ : u₄.vars "mesh.mbits" = m.size := ((rv.seq rd).frame_var _ (by decide)).trans mb
  have vb₄ : u₄.vars "mesh.Vbits" = V.size := (rd.frame_var _ (by decide)).trans vb
  have nread : (Expr.var "param.n").evalB B u₄ = some n := by
    simpa [n₄] using evalB_var (B := B) (σ := u₄) (x := "param.n") (by simpa [n₄] using hnB)
  have mread : (Expr.var "param.m").evalB B u₄ = some m := by
    simpa [m₄] using evalB_var (B := B) (σ := u₄) (x := "param.m") (by simpa [m₄] using hmB)
  let z₀ := u₄.setVar "param.r" (m / n)
  have divFits : m / n < B := hsmall _ hb.2.2.2.2.1
  have divRun : Run B (.assign "param.r" (.div (.var "param.m") (.var "param.n"))) u₄ z₀ 4 :=
    Run.assign (evalB_bin (op := .div) mread nread divFits)
  have cap : n ≤ K ∧ m ≤ K ∧ V ≤ K ∧ D ≤ K ∧ m / n ≤ K ∧ dataSize n m V D ≤ K ∧
      SpernerRecordedSlotLPCode.slotCount n m ≤ K ∧ SpernerRecordedSlotLPCode.edgeCount n m ≤ K ∧
      SpernerRecordedSlotLPCode.rowCount n m ≤ K ∧ spernerQPRowCount n m ≤ K ∧
      spernerQPVarCount n m ≤ K ∧ SpernerRecordedSlotCommonLP.queryRowCount n m ≤ K ∧
      SpernerRecordedSlotCommonLP.rows n m ≤ K ∧ SpernerRecordedSlotCommonLP.freeColumns n m ≤ K ∧
      SpernerRecordedSlotCommonLP.augmentedEntries n m ≤ K ∧ coefficientBits n m V D ≤ K ∧
      exponent n m V D ≤ K := hb
  obtain ⟨cn,cm,_,_,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,_⟩ := cap
  have ns : n.size ≤ K := hns
  have ms : m.size ≤ K := hms
  have vs : V.size ≤ K := hVs
  have ds : D.size ≤ K := hDs
  let z₁ := z₀.setVar "mesh.data" (dataSize n m V D)
  have r₁ : Run B (NatExpr.assign "mesh.data" dataExpr) z₀ z₁ (1 + dataExpr.code.size) := by
    apply execute
    · simp [dataExpr, RegsLe, nE, mE, add, mul, sq, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [dataExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [dataExpr, value, nE, mE, add, mul, sq, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,dataSize] <;> ring
  let z₂ := z₁.setVar "mesh.slots" (SpernerRecordedSlotLPCode.slotCount n m)
  have r₂ : Run B (NatExpr.assign "mesh.slots" slotExpr) z₁ z₂ (1 + slotExpr.code.size) := by
    apply execute
    · simp [slotExpr, RegsLe, nE, mE, add, mul, sq, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [slotExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [slotExpr, value, nE, mE, add, mul, sq, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,SpernerRecordedSlotLPCode.slotCount] <;> ring
  let z₃ := z₂.setVar "mesh.edges" (SpernerRecordedSlotLPCode.edgeCount n m)
  have r₃ : Run B (NatExpr.assign "mesh.edges" edgeExpr) z₂ z₃ (1 + edgeExpr.code.size) := by
    apply execute
    · simp [edgeExpr, RegsLe, nE, mE, add, mul, sq, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [edgeExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [edgeExpr, value, nE, mE, add, mul, sq, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,SpernerRecordedSlotLPCode.edgeCount] <;> ring
  let z₄ := z₃.setVar "mesh.slotrows" (SpernerRecordedSlotLPCode.rowCount n m)
  have r₄ : Run B (NatExpr.assign "mesh.slotrows" slotRowExpr) z₃ z₄ (1 + slotRowExpr.code.size) := by
    apply execute
    · simp [slotRowExpr, RegsLe, nE, mE, add, mul, sq, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [slotRowExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [slotRowExpr, value, nE, mE, add, mul, sq, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,SpernerRecordedSlotLPCode.rowCount] <;> ring
  let z₅ := z₄.setVar "mesh.qprows" (spernerQPRowCount n m)
  have r₅ : Run B (NatExpr.assign "mesh.qprows" qpRowExpr) z₄ z₅ (1 + qpRowExpr.code.size) := by
    apply execute
    · simp [qpRowExpr, RegsLe, nE, mE, add, mul, sq, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [qpRowExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [qpRowExpr, value, nE, mE, add, mul, sq, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,spernerQPRowCount] <;> ring
  let z₆ := z₅.setVar "mesh.qpcols" (spernerQPVarCount n m)
  have r₆ : Run B (NatExpr.assign "mesh.qpcols" qpColExpr) z₅ z₆ (1 + qpColExpr.code.size) := by
    apply execute
    · simp [qpColExpr, RegsLe, nE, mE, add, mul, sq, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [qpColExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [qpColExpr, value, nE, mE, add, mul, sq, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,spernerQPVarCount] <;> ring
  let z₇ := z₆.setVar "mesh.queryrows" (SpernerRecordedSlotCommonLP.queryRowCount n m)
  have r₇ : Run B (NatExpr.assign "mesh.queryrows" queryRowExpr) z₆ z₇ (1 + queryRowExpr.code.size) := by
    apply execute
    · simp [queryRowExpr, RegsLe, nE, mE, add, mul, sq, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [queryRowExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [queryRowExpr, value, nE, mE, add, mul, sq, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,SpernerRecordedSlotCommonLP.queryRowCount] <;> ring
  let z₈ := z₇.setVar "gap.rows" (SpernerRecordedSlotCommonLP.rows n m)
  have r₈ : Run B (NatExpr.assign "gap.rows" rowExpr) z₇ z₈ (1 + rowExpr.code.size) := by
    apply execute
    · simp [rowExpr, RegsLe, nE, mE, add, mul, sq, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [rowExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [rowExpr, value, nE, mE, add, mul, sq, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,SpernerRecordedSlotCommonLP.rows,SpernerRecordedSlotCommonLP.card_rows,SpernerRecordedSlotCommonLP.rowCount,SpernerRecordedSlotCommonLP.commonRowCount] <;> ring
  let z₉ := z₈.setVar "mesh.free" (SpernerRecordedSlotCommonLP.freeColumns n m)
  have queryCard : Fintype.card (SpernerRecordedSlotCommonLP.QueryVar n m) =
      SpernerRecordedSlotCommonLP.queryVarCount n m := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (SpernerRecordedSlotCommonLP.queryVarCode n m)
  have r₉ : Run B (NatExpr.assign "mesh.free" freeExpr) z₈ z₉ (1 + freeExpr.code.size) := by
    apply execute
    · simp [freeExpr, RegsLe, nE, mE, add, mul, sq, z₈, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [freeExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [freeExpr, value, nE, mE, add, mul, sq, z₈, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,SpernerRecordedSlotCommonLP.freeColumns,SpernerRecordedSlotCommonLP.card_freeColumns,SpernerRecordedSlotCommonLP.freeColumnCount,SpernerRecordedSlotCommonLP.queryVarCount,queryCard] <;> ring
  let z₁₀ := z₉.setVar "mesh.entries" (SpernerRecordedSlotCommonLP.augmentedEntries n m)
  have r₁₀ : Run B (NatExpr.assign "mesh.entries" entriesExpr) z₉ z₁₀ (1 + entriesExpr.code.size) := by
    apply execute
    · simp [entriesExpr, RegsLe, nE, mE, add, mul, sq, z₉, z₈, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds] <;>
      simpa [SpernerRecordedSlotCommonLP.freeColumns] using cf
    · simp [entriesExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [entriesExpr, value, nE, mE, add, mul, sq, z₉, z₈, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,SpernerRecordedSlotCommonLP.augmentedEntries,SpernerRecordedSlotCommonLP.columns] <;> ring <;> simp
  let z₁₁ := z₁₀.setVar "mesh.coefficientBits" (coefficientBits n m V D)
  have r₁₁ : Run B (NatExpr.assign "mesh.coefficientBits" coefficientExpr) z₁₀ z₁₁ (1 + coefficientExpr.code.size) := by
    apply execute
    · simp [coefficientExpr, RegsLe, nE, mE, add, mul, sq, z₁₀, z₉, z₈, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [coefficientExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [coefficientExpr, value, nE, mE, add, mul, sq, z₁₀, z₉, z₈, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,coefficientBits] <;> ring
  let z₁₂ := z₁₁.setVar "mesh.exponent" (exponent n m V D)
  have r₁₂ : Run B (NatExpr.assign "mesh.exponent" exponentExpr) z₁₁ z₁₂ (1 + exponentExpr.code.size) := by
    apply execute
    · simp [exponentExpr, RegsLe, nE, mE, add, mul, sq, z₁₁, z₁₀, z₉, z₈, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,cn,cm,cr,cd,cs,ce,csr,cqr,cqc,cq,crows,cf,ca,cc,ns,ms,vs,ds]
    · simp [exponentExpr, LiteralsLe, nE, mE, add, mul, sq] <;> omega
    · decide
    · simp [exponentExpr, value, nE, mE, add, mul, sq, z₁₁, z₁₀, z₉, z₈, z₇, z₆, z₅, z₄, z₃, z₂, z₁, z₀,
        Env.setVar,n₄,m₄,nb₄,mb₄,vb₄,db,exponent] <;> ring
  have computed := rn.seq (rm.seq (rv.seq (rd.seq (divRun.seq (r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq (r₈.seq (r₉.seq (r₁₀.seq (r₁₁.seq (r₁₂))))))))))))))))
  refine ⟨z₁₂,computed.mono ?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [arithmeticCost,expressionCost,List.foldl_cons,List.foldl_nil,Nat.zero_add]
    omega
  · simp [z₁₂,z₁₁,z₁₀,z₉,z₈,Env.setVar]
  · simp [z₁₂,z₁₁,z₁₀,z₉,Env.setVar]
  · simp [z₁₂,Env.setVar]
  · exact computed.frame_arrs_eqOn (by decide)
  · exact computed.frame_inp (by decide)
  · exact computed.out_eq (by decide)

/-- The numerical mesh program leaves all arrays, input and output intact. -/
def program : Com :=
  .seq arithmetic (.seq (.assign "qp.Dbits" (.var "mesh.exponent"))
    (.seq makeD (.seq (.assign "gap.coeff" (.var "fe.D"))
      (.seq makeGram (.seq (.assign "mesh.agents" (.var "param.n")) makeMesh)))))

def runCost (n m V D : ℕ) : ℕ :=
  arithmeticCost n m V D + 10 + (24 * SpernerRecordedSlotCommonLP.rows n m + 34) +
    (12 * (4 * n * gap n m V D).size + 20)

theorem program_spec (n m V D : ℕ) :
    Spec (sourceBound n m V D)
      (fun σ => σ.vars "param.n" = n ∧ σ.vars "param.m" = m ∧
        σ.vars "param.V" = V ∧ σ.vars "param.D" = D)
      program
      (fun σ τ => τ.vars "mesh.q" = mesh n m V D ∧
        τ.vars "gap.D" = gap n m V D ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (runCost n m V D) := by
  have harith := spec_with_fields ["param.n", "param.m", "param.V", "param.D"]
    (arithmetic_spec n m V D)
    (by intro x hx; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (by rfl)
  have hgram : gramBase (SpernerRecordedSlotCommonLP.rows n m) (bound n m V D) < sourceBound n m V D := by
    unfold sourceBound; omega
  have hmesh : meshBase n (gap n m V D) < sourceBound n m V D := by unfold sourceBound; omega
  have hcoeff : bound n m V D < sourceBound n m V D := by dsimp only [gramBase] at hgram; omega
  have hE : exponent n m V D < sourceBound n m V D := by
    have h := intermediate_bounds n m V D
    have hlast : exponent n m V D ≤ A n m V D ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hlast.trans_lt ((Nat.pow_lt_pow_right (by unfold A; omega) (by decide : 64 < 32768)).trans_le
      (by unfold sourceBound; omega))
  have hn : n < sourceBound n m V D := by
    have h := (intermediate_bounds n m V D).1
    exact h.trans_lt ((Nat.pow_lt_pow_right (by unfold A; omega) (by decide : 64 < 32768)).trans_le
      (by unfold sourceBound; omega))
  have hD := spec_with_fields ["param.n","gap.rows"]
    (makeD_spec (sourceBound n m V D) (exponent n m V D)
      (by unfold sourceBound gramBase; omega) hE hcoeff)
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide) (by rfl)
  have hG := spec_with_fields ["param.n"] (makeGram_spec _ _ _ hgram)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide) (by rfl)
  have hM := makeMesh_spec n (gap n m V D) _ hmesh
  intro σ hσ
  unfold program runCost
  run_vcg [harith, hD, hG, hM]
  all_goals simp_all [FieldsAgree, runCost, mesh, gap, bound, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm]
  all_goals omega

end FairDivision.FE.SpernerRecordedSlotMeshRAM
