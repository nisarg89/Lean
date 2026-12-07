import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCoordinateFormula
import Lax109476Proofs.RamFrame
import Lax808846Proofs.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# Actual natural-array Kuhn coordinate evaluator

After the forward permutation is checked and inverted once, this fixed
command uses two inverse lookups and comparisons to compute one cell-vertex
coordinate and its nonnegativity flag. The generic execution theorem also
covers invalid raw bases; the separate cell theorem proves that accepted
geometric cells always set the flag and emit the exact coordinate.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnCoordinateRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open SpernerKuhnCoordinateFormula
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Raw inverse-array interpretation used by the two finite comparisons. -/
def prefixFlag (inverse : List ℕ) (k i : ℕ) : ℕ :=
  if i < inverse.length then if inverse[i]! < k then 1 else 0 else 0

def positiveFlag (inverse : List ℕ) (k i : ℕ) : ℕ := prefixFlag inverse k i

def negativeFlag (inverse : List ℕ) (k i : ℕ) : ℕ :=
  if 0 < i then prefixFlag inverse k (i - 1) else 0

def program : Com :=
  .seq (.assign "kuhn.positive" (.lit 0))
  (.seq (.assign "kuhn.negative" (.lit 0))
  (.seq (.ite (.lt (.var "kuhn.coordinate") (.var "kuhn.dimension"))
    (.ite (.lt (.get "kuhn.inverse" (.var "kuhn.coordinate")) (.var "kuhn.vertex"))
      (.assign "kuhn.positive" (.lit 1)) .skip) .skip)
  (.seq (.ite (.lt (.lit 0) (.var "kuhn.coordinate"))
    (.seq (.assign "kuhn.previous" (.sub (.var "kuhn.coordinate") (.lit 1)))
      (.ite (.lt (.get "kuhn.inverse" (.var "kuhn.previous")) (.var "kuhn.vertex"))
        (.assign "kuhn.negative" (.lit 1)) .skip)) .skip)
  (.seq (.assign "kuhn.top" (.add (.get "kuhn.base" (.var "kuhn.coordinate"))
      (.var "kuhn.positive")))
  (.seq (.assign "kuhn.value" (.sub (.var "kuhn.top") (.var "kuhn.negative")))
    (.ite (.lt (.var "kuhn.top") (.var "kuhn.negative"))
      (.assign "kuhn.nonnegative" (.lit 0)) (.assign "kuhn.nonnegative" (.lit 1))))))))

/-- One literal flag-setting conditional, with its finite branch trace
kept separate from the surrounding coordinate arithmetic. -/
private theorem markFlag_exec (B k v : ℕ) (e : Expr) (name : String) (σ : Env)
    (hOne : 1 < B) (he : e.evalB B σ = some v)
    (hk : (Expr.var "kuhn.vertex").evalB B σ = some k)
    (hZero : σ.vars name = 0) :
    ∃ τ, Run B (.ite (.lt e (.var "kuhn.vertex"))
        (.assign name (.lit 1)) .skip) σ τ
      (1 + (Cond.lt e (.var "kuhn.vertex")).size + 2) ∧
      τ.vars name = if v < k then 1 else 0 := by
  have hTest := evalB_condLt he hk
  by_cases hv : v < k
  · refine ⟨σ.setVar name 1,
      Run.ite_true (by simpa only [decide_eq_true hv] using hTest)
        (Run.assign (x := name) (evalB_lit hOne)), ?_⟩
    simp [Env.setVar,hv]
  · refine ⟨σ, (Run.ite_false (by simpa only [decide_eq_false hv] using hTest)
      Run.skip).mono (by omega), ?_⟩
    simpa only [if_neg hv] using hZero

/-- Every branch fits bounded natural arithmetic; no assumed cell-validity
or inverse correctness is used in this execution theorem. -/
theorem program_spec (base inverse : List ℕ) (d k i H B : ℕ)
    (hbase : base.length = d + 1) (hinverse : inverse.length = d)
    (hk : k ≤ d) (hi : i ≤ d)
    (hvalues : ∀ x ∈ base, x ≤ H) (hperm : ∀ x ∈ inverse, x < d)
    (hB : d + H + 8 < B) :
    Spec B (fun σ => σ.arrs "kuhn.base" = base ∧ σ.arrs "kuhn.inverse" = inverse ∧
      σ.vars "kuhn.dimension" = d ∧ σ.vars "kuhn.vertex" = k ∧ σ.vars "kuhn.coordinate" = i)
      program
      (fun σ τ => τ.vars "kuhn.value" =
          base[i]! + positiveFlag inverse k i - negativeFlag inverse k i ∧
        τ.vars "kuhn.nonnegative" =
          (if negativeFlag inverse k i ≤ base[i]! + positiveFlag inverse k i then 1 else 0) ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      100 := by
  have hiBase : i < base.length := by omega
  have hbaseWord : base[i]! ≤ H := by
    rw [getElem!_pos base i hiBase]
    exact hvalues _ (List.getElem_mem hiBase)
  have hinvWord (j : ℕ) (hj : j < d) : inverse[j]! < d := by
    have hj' : j < inverse.length := by omega
    rw [getElem!_pos inverse j hj']
    exact hperm _ (List.getElem_mem hj')
  have hp : positiveFlag inverse k i ≤ 1 := by
    unfold positiveFlag prefixFlag
    split_ifs <;> omega
  have hn : negativeFlag inverse k i ≤ 1 := by
    unfold negativeFlag prefixFlag
    split_ifs <;> omega
  have readValue (σ : Env) (name : String) (v : ℕ)
      (hv : σ.vars name = v) (hvb : v < B) :
      (Expr.var name).evalB B σ = some v := by
    simpa only [hv] using
      (evalB_var (B := B) (σ := σ) (x := name) (by rw [hv]; exact hvb))
  have readArray (σ : Env) (name : String) (xs : List ℕ) (j : ℕ) (e : Expr)
      (hArray : σ.arrs name = xs) (hj : j < xs.length)
      (he : e.evalB B σ = some j) (hWord : xs[j]! < B) :
      (Expr.get name e).evalB B σ = some xs[j]! := by
    apply evalB_get he
    · rw [hArray]
      simpa only [getElem!_pos xs j hj] using List.getElem?_eq_getElem hj
    · exact hWord
  intro σ ⟨hBase,hInverse,hDim,hVertex,hCoord⟩
  let σ0 := σ.setVar "kuhn.positive" 0
  let σ1 := σ0.setVar "kuhn.negative" 0
  have r0 : Run B (.assign "kuhn.positive" (.lit 0)) σ σ0 2 :=
    Run.assign (evalB_lit (by omega))
  have r1 : Run B (.assign "kuhn.negative" (.lit 0)) σ0 σ1 2 :=
    Run.assign (evalB_lit (by omega))
  let posCmd : Com := .ite (.lt (.var "kuhn.coordinate") (.var "kuhn.dimension"))
    (.ite (.lt (.get "kuhn.inverse" (.var "kuhn.coordinate")) (.var "kuhn.vertex"))
      (.assign "kuhn.positive" (.lit 1)) .skip) .skip
  have hPositive : ∃ ρ, Run B posCmd σ1 ρ 12 ∧
      ρ.vars "kuhn.positive" = positiveFlag inverse k i := by
    have eI := readValue σ1 "kuhn.coordinate" i
      (by simp [σ1,σ0,Env.setVar,hCoord]) (by omega)
    have eD := readValue σ1 "kuhn.dimension" d
      (by simp [σ1,σ0,Env.setVar,hDim]) (by omega)
    have hTest := evalB_condLt eI eD
    by_cases hid : i < d
    · have eInverse := readArray σ1 "kuhn.inverse" inverse i (.var "kuhn.coordinate")
        (by simpa only [σ1,σ0,Env.setVar] using hInverse)
        (by omega) eI (by have h := hinvWord i hid; omega)
      have eK := readValue σ1 "kuhn.vertex" k
        (by simp [σ1,σ0,Env.setVar,hVertex]) (by omega)
      obtain ⟨ρ,hr,hFlag⟩ := markFlag_exec B k inverse[i]!
        (.get "kuhn.inverse" (.var "kuhn.coordinate")) "kuhn.positive" σ1
        (by omega) eInverse eK (by simp [σ1,σ0,Env.setVar])
      refine ⟨ρ,?_,?_⟩
      · exact (Run.ite_true (by simpa only [decide_eq_true hid] using hTest) hr).mono
          (by decide)
      · simpa only [positiveFlag,prefixFlag,hinverse,if_pos hid] using hFlag
    · refine ⟨σ1,?_,?_⟩
      · exact (Run.ite_false (by simpa only [decide_eq_false hid] using hTest)
          Run.skip).mono (by decide)
      · simp [σ1,σ0,Env.setVar,positiveFlag,prefixFlag,hinverse,hid]
  obtain ⟨ρ,rPos,hPos⟩ := hPositive
  have hArrP : ρ.arrs = σ.arrs := by
    simpa only [σ1,σ0,Env.setVar] using rPos.frame_arrs_eqOn (by decide)
  have hCoordP : ρ.vars "kuhn.coordinate" = i :=
    (rPos.frame_var _ (by decide)).trans (by simp [σ1,σ0,Env.setVar,hCoord])
  have hVertexP : ρ.vars "kuhn.vertex" = k :=
    (rPos.frame_var _ (by decide)).trans (by simp [σ1,σ0,Env.setVar,hVertex])
  have hNegP : ρ.vars "kuhn.negative" = 0 :=
    (rPos.frame_var _ (by decide)).trans (by simp [σ1,σ0,Env.setVar])
  let negCmd : Com := .ite (.lt (.lit 0) (.var "kuhn.coordinate"))
    (.seq (.assign "kuhn.previous" (.sub (.var "kuhn.coordinate") (.lit 1)))
      (.ite (.lt (.get "kuhn.inverse" (.var "kuhn.previous")) (.var "kuhn.vertex"))
        (.assign "kuhn.negative" (.lit 1)) .skip)) .skip
  have hNegative : ∃ υ, Run B negCmd ρ υ 20 ∧
      υ.vars "kuhn.negative" = negativeFlag inverse k i := by
    have eI := readValue ρ "kuhn.coordinate" i hCoordP (by omega)
    have hTest := evalB_condLt (evalB_lit (by omega : 0 < B)) eI
    by_cases hip : 0 < i
    · have hPrevious : i-1 < d := by omega
      let δ := ρ.setVar "kuhn.previous" (i-1)
      have ePrevious : (Expr.sub (.var "kuhn.coordinate") (.lit 1)).evalB B ρ = some (i-1) :=
        evalB_bin (op := .sub) eI (evalB_lit (by omega)) (by simp only [Bop.apply_sub]; omega)
      have rPrevious : Run B (.assign "kuhn.previous"
          (.sub (.var "kuhn.coordinate") (.lit 1))) ρ δ 4 := Run.assign ePrevious
      have eIndex := readValue δ "kuhn.previous" (i-1) (by simp [δ,Env.setVar]) (by omega)
      have eInverse := readArray δ "kuhn.inverse" inverse (i-1) (.var "kuhn.previous")
        (by simpa only [δ,Env.setVar,hArrP] using hInverse)
        (by omega) eIndex (by have h := hinvWord (i-1) hPrevious; omega)
      have eK := readValue δ "kuhn.vertex" k
        (by simp [δ,Env.setVar,hVertexP]) (by omega)
      obtain ⟨υ,hr,hFlag⟩ := markFlag_exec B k inverse[i-1]!
        (.get "kuhn.inverse" (.var "kuhn.previous")) "kuhn.negative" δ
        (by omega) eInverse eK (by simp [δ,Env.setVar,hNegP])
      refine ⟨υ,?_,?_⟩
      · exact (Run.ite_true (by simpa only [decide_eq_true hip] using hTest)
          (rPrevious.seq hr)).mono (by decide)
      · simpa only [negativeFlag,prefixFlag,hinverse,if_pos hip,if_pos hPrevious] using hFlag
    · refine ⟨ρ,?_,?_⟩
      · exact (Run.ite_false (by simpa only [decide_eq_false hip] using hTest)
          Run.skip).mono (by decide)
      · simpa only [negativeFlag,if_neg hip] using hNegP
  obtain ⟨υ,rNeg,hNeg⟩ := hNegative
  have hArrN : υ.arrs = σ.arrs := (rNeg.frame_arrs_eqOn (by decide)).trans hArrP
  have hCoordN : υ.vars "kuhn.coordinate" = i :=
    (rNeg.frame_var _ (by decide)).trans hCoordP
  have hPosN : υ.vars "kuhn.positive" = positiveFlag inverse k i :=
    (rNeg.frame_var _ (by decide)).trans hPos
  let top := base[i]! + positiveFlag inverse k i
  let value := top - negativeFlag inverse k i
  have hTopB : top < B := by dsimp [top]; omega
  have hValueB : value < B := by dsimp [value]; omega
  have eI := readValue υ "kuhn.coordinate" i hCoordN (by omega)
  have eBase := readArray υ "kuhn.base" base i (.var "kuhn.coordinate")
    (by rw [hArrN]; exact hBase) hiBase eI (by omega)
  have ePositive := readValue υ "kuhn.positive" (positiveFlag inverse k i) hPosN (by omega)
  have eTop : (Expr.add (.get "kuhn.base" (.var "kuhn.coordinate"))
      (.var "kuhn.positive")).evalB B υ = some top :=
    evalB_bin (op := .add) eBase ePositive hTopB
  let τ0 := υ.setVar "kuhn.top" top
  have rTop : Run B (.assign "kuhn.top" (.add (.get "kuhn.base" (.var "kuhn.coordinate"))
      (.var "kuhn.positive"))) υ τ0 5 := Run.assign eTop
  have eTopVar := readValue τ0 "kuhn.top" top (by simp [τ0,Env.setVar]) hTopB
  have eNegative := readValue τ0 "kuhn.negative" (negativeFlag inverse k i)
    (by simp [τ0,Env.setVar,hNeg]) (by omega)
  have eValue : (Expr.sub (.var "kuhn.top") (.var "kuhn.negative")).evalB B τ0 = some value :=
    evalB_bin (op := .sub) eTopVar eNegative hValueB
  let τ1 := τ0.setVar "kuhn.value" value
  have rValue : Run B (.assign "kuhn.value"
      (.sub (.var "kuhn.top") (.var "kuhn.negative"))) τ0 τ1 4 := Run.assign eValue
  let finalCmd : Com := .ite (.lt (.var "kuhn.top") (.var "kuhn.negative"))
    (.assign "kuhn.nonnegative" (.lit 0)) (.assign "kuhn.nonnegative" (.lit 1))
  have hFinal : ∃ τ, Run B finalCmd τ1 τ 6 ∧
      τ.vars "kuhn.nonnegative" = if negativeFlag inverse k i ≤ top then 1 else 0 := by
    have eT := readValue τ1 "kuhn.top" top (by simp [τ1,Env.setVar,τ0]) hTopB
    have eN := readValue τ1 "kuhn.negative" (negativeFlag inverse k i)
      (by simp [τ1,τ0,Env.setVar,hNeg]) (by omega)
    have hTest := evalB_condLt eT eN
    by_cases hlt : top < negativeFlag inverse k i
    · refine ⟨τ1.setVar "kuhn.nonnegative" 0,
        Run.ite_true (by simpa only [decide_eq_true hlt] using hTest)
          (Run.assign (x := "kuhn.nonnegative") (evalB_lit (by omega))), ?_⟩
      simp [Env.setVar,show ¬negativeFlag inverse k i ≤ top by omega]
    · refine ⟨τ1.setVar "kuhn.nonnegative" 1,
        Run.ite_false (by simpa only [decide_eq_false hlt] using hTest)
          (Run.assign (x := "kuhn.nonnegative") (evalB_lit (by omega))), ?_⟩
      simp [Env.setVar,show negativeFlag inverse k i ≤ top by omega]
  obtain ⟨τ,rFinal,hNonnegative⟩ := hFinal
  have hRun : Run B program σ τ 100 := by
    exact (r0.seq (r1.seq (rPos.seq (rNeg.seq (rTop.seq (rValue.seq rFinal)))))).mono (by decide)
  refine ⟨τ,hRun,?_,hNonnegative,hRun.frame_arrs_eqOn (by decide),
    hRun.frame_inp (by decide),hRun.out_eq (by decide)⟩
  exact (rFinal.frame_var "kuhn.value" (by decide)).trans (by simp [τ1,Env.setVar,value,top])

/-- The evaluator reads the same inverse-permutation prefix flags as the
exact simple-root cell formula. -/
theorem prefixFlag_inverse {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (i : ℕ) :
    prefixFlag (List.ofFn (fun j => (σ.symm j).val)) k.val i =
      SpernerKuhnCoordinateFormula.prefixFlag σ k i := by
  unfold prefixFlag SpernerKuhnCoordinateFormula.prefixFlag
  simp only [List.length_ofFn]
  split_ifs with hi hk
  all_goals simp_all [getElem!_pos, List.getElem_ofFn]

theorem cell_program_spec {d q : ℕ} (c : Cell d q) (k i : Fin (d + 1))
    (B : ℕ) (hB : d + q + 8 < B) :
    Spec B (fun σ => σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.inverse" = List.ofFn (fun j => (c.perm.symm j).val) ∧
      σ.vars "kuhn.dimension" = d ∧ σ.vars "kuhn.vertex" = k.val ∧
      σ.vars "kuhn.coordinate" = i.val)
      program
      (fun σ τ => τ.vars "kuhn.value" = (c.vertex k).1 i ∧
        τ.vars "kuhn.nonnegative" = 1 ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out) 100 := by
  have h := program_spec (List.ofFn c.base)
    (List.ofFn (fun j => (c.perm.symm j).val)) d k.val i.val q B
    (by simp) (by simp) (by omega) (by omega)
    (by intro x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact kuhnCell_base_le c j)
    (by intro x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact (c.perm.symm j).isLt) hB
  intro σ hσ
  obtain ⟨τ, hr, hvalue, hvalid, harr, hin, hout⟩ := h σ hσ
  have hp : positiveFlag (List.ofFn (fun j => (c.perm.symm j).val)) k.val i.val =
      SpernerKuhnCoordinateFormula.positiveFlag c.perm k i := prefixFlag_inverse c.perm k i.val
  have hn : negativeFlag (List.ofFn (fun j => (c.perm.symm j).val)) k.val i.val =
      SpernerKuhnCoordinateFormula.negativeFlag c.perm k i := by
    unfold negativeFlag SpernerKuhnCoordinateFormula.negativeFlag
    split_ifs
    · exact prefixFlag_inverse c.perm k _
    · rfl
  have hbaseIndex : i.val < (List.ofFn c.base).length := by
    simpa only [List.length_ofFn] using i.isLt
  have hbaseRead : (List.ofFn c.base)[i.val]! = c.base i := by
    rw [getElem!_pos (List.ofFn c.base) i.val hbaseIndex]
    simp only [List.getElem_ofFn]
  rw [hp,hn,hbaseRead] at hvalue hvalid
  refine ⟨τ, hr, hvalue.trans (vertex_eq_natural c k i).symm, ?_, harr, hin, hout⟩
  simpa only [if_pos (negativeFlag_le_base_add c k i)] using hvalid

end FairDivision.FE.SpernerKuhnCoordinateRAM
