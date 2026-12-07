import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchInstance
import ArithmeticPrograms.LinearProgramming.UniformLaxSolverFP

/-! Emit the ordinary rational LP for the branch selected at a grid vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace FairDivision.FE.MixedManna.DivisibleMembership.BranchWords

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open RationalWordOpsFP UniformLaxProgramFP SquareWords SquareUpdateWords
open Lax109476.RationalEncoding

abbrev degree (N : ℕ) : ℕ := stateDimension N
abbrev vars (N : ℕ) : ℕ := degree N + N * N
abbrev baseRows (N : ℕ) : ℕ := degree N * 2 + (N * N) * 3
abbrev allRows (N : ℕ) : ℕ := baseRows N + (degree N + degree N)

noncomputable def indicator (p : Prop) : Word := by
  classical
  exact if p then rat 1 else rat 0

def kind (N k : ℕ) : ℕ :=
  if k < N * N then 0 else if k < N * N + N then 1
  else if k < N * N + N + N then 2 else 3

def actor (N k : ℕ) : ℕ :=
  if k < N * N then k / N else if k < N * N + N then k - N * N
  else if k < N * N + N + N then k - (N * N + N) else k - (N * N + N + N)

def item (N k : ℕ) : ℕ := k % N

def rowIndex (N i : ℕ) : ℕ := N * N + i
def colIndex (N g : ℕ) : ℕ := N * N + N + g
def weightIndex (N i : ℕ) : ℕ := N * N + N + N + i
def envyIndex (N i j : ℕ) : ℕ := degree N + (N * i + j)

noncomputable def neg (a : Word) : Word := run .sub (rat 0) a

noncomputable def low (s : Word) (k : ℕ) : Word :=
  if kind (size s) k = 3 then floorWord s else rat 0

noncomputable def high (s : Word) (k : ℕ) : Word :=
  if kind (size s) k = 0 then rat 2 else if kind (size s) k = 3 then rat 1
  else run .mul (rat 2) (priceLimitWord s)

noncomputable def clipRaw (s : Word) (k : ℕ) : Word :=
  let N := size s
  let i := actor N k
  if kind N k = 0 then allocationRaw (query s i (item N k))
  else if kind N k = 1 then run .add (priceRaw false (child s i)) (priceLimitWord s)
  else if kind N k = 2 then run .add (priceRaw true (child s i)) (priceLimitWord s)
  else weightRaw (child s i)

noncomputable def aCoeff (source : Word → Word) (k c : Word → ℕ) (t : Word) : Word :=
  let s := source t
  let N := size s
  let j := k t
  let a := actor N j
  let g := item N j
  let l := c t
  let same := indicator (j = l)
  if kind N j = 0 then
    run .sub
      (run .sub (run .add same (run .mul (valuationAt source (fun t => actor (size (source t)) (k t))
        (fun t => item (size (source t)) (k t)) t) (indicator (l = weightIndex N a))))
        (indicator (l = rowIndex N a))) (indicator (l = colIndex N g))
  else if kind N j = 1 then run .add same (indicator (l < N * N ∧ l / N = a))
  else if kind N j = 2 then run .add same (indicator (l < N * N ∧ l % N = a))
  else run .sub (run .add same (indicator (degree N ≤ l ∧ (l - degree N) / N = a)))
    (indicator (degree N ≤ l ∧ (l - degree N) % N = a))

noncomputable def eCoeff (source : Word → Word) (i j c : Word → ℕ) (t : Word) : Word :=
  let N := size (source t)
  let l := c t
  if l < N * N then run .mul (valuationAt source i (fun t => c t % size (source t)) t)
    (run .sub (indicator (l / N = j t)) (indicator (l / N = i t)))
  else rat 0

noncomputable def aConstant (s : Word) (k : ℕ) : Word :=
  if kind (size s) k = 0 then run .mul (rat 2) (priceLimitWord s)
  else if kind (size s) k = 3 then rat 0 else rat (-1)

abbrev PacketWord := Word

noncomputable def clipSide (s : Word) (j : ℕ) : ClipBranch := by
  classical
  let z := clipRaw s j
  exact if ¬ RationalWordOrderFP.le (low s j) z then .lower
    else if ¬ RationalWordOrderFP.le z (high s j) then .upper else .interior

noncomputable def clipTerm (s : Word) (j r : ℕ) (v lo hi : Word) : Word :=
  match clipSide s j with
  | .lower => if r = 0 then run .sub v lo else rat 0
  | .interior => if r = 0 then run .sub lo v else run .sub v hi
  | .upper => if r = 0 then run .sub hi v else rat 0

noncomputable def clipValue (s : Word) (j : ℕ) (v lo hi : Word) : Word :=
  match clipSide s j with
  | .lower => lo
  | .interior => v
  | .upper => hi

noncomputable def envyTerm (s : Word) (i j r : ℕ) (envy a : Word) : Word := by
  classical
  let positive := RationalWordOrderFP.nonneg (rawEnvy (query s i j))
  let sign := if positive then neg envy else envy
  let E := run .sub a (if positive then envy else rat 0)
  exact if r = 0 then sign else if r = 1 then E else neg E

def coefficientSource (t : Word) : Word := pairFst (pairFst t)
def coefficientRow (t : Word) : ℕ := idx (pairFst t)
def coefficientCol (t : Word) : ℕ := idx t

def clipRowCoordinate (t : Word) : ℕ := coefficientRow t / 2
def envyRowEdge (t : Word) : ℕ :=
  (coefficientRow t - degree (size (coefficientSource t)) * 2) / 3
def envyRowAgent (t : Word) : ℕ := envyRowEdge t / size (coefficientSource t)
def envyRowTarget (t : Word) : ℕ := envyRowEdge t % size (coefficientSource t)
def residualCoordinate (t : Word) : ℕ :=
  (coefficientRow t - baseRows (size (coefficientSource t))) % degree (size (coefficientSource t))

noncomputable def affineCoefficient (t : Word) : Word :=
  let s := coefficientSource t
  let N := size s
  let l := coefficientCol t
  let r := coefficientRow t
  if r < degree N * 2 then
    clipTerm s (clipRowCoordinate t) (r % 2)
      (aCoeff coefficientSource clipRowCoordinate coefficientCol t) (rat 0) (rat 0)
  else if r < baseRows N then
    let i := envyRowAgent t
    let j := envyRowTarget t
    envyTerm s i j ((r - degree N * 2) % 3)
      (eCoeff coefficientSource envyRowAgent envyRowTarget coefficientCol t)
      (indicator (l = envyIndex N i j))
  else
    let k := residualCoordinate t
    let a := run .sub (indicator (l = k))
      (clipValue s k (aCoeff coefficientSource residualCoordinate coefficientCol t) (rat 0) (rat 0))
    if r < baseRows N + degree N then a else neg a

noncomputable def matrixWord (t : Word) : Word :=
  let N := size (coefficientSource t)
  if coefficientCol t = vars N then (if coefficientRow t < baseRows N then rat 0 else rat (-1))
  else affineCoefficient t

noncomputable def rhsWord (t : Word) : Word :=
  let s := pairFst t
  let N := size s
  let r := idx t
  if r < degree N * 2 then
    let k := r / 2
    neg (clipTerm s k (r % 2) (aConstant s k) (low s k) (high s k))
  else if r < baseRows N then rat 0
  else
    let k := (r - baseRows N) % degree N
    let y := clipValue s k (aConstant s k) (low s k) (high s k)
    if r < baseRows N + degree N then y else neg y

noncomputable def objectiveWord (t : Word) : Word :=
  if idx t = vars (size (pairFst t)) then rat (-1) else rat 0

noncomputable def programWord : Word → Word :=
  table (fun s => allRows (size s)) (fun s => vars (size s) + 1) matrixWord rhsWord objectiveWord

private theorem degree_unary {N : Word → ℕ} (hN : UnaryFn N) :
    UnaryFn (fun z => degree (N z)) :=
  (hN.mul hN).add (hN.add (hN.add hN))

private theorem vars_unary {N : Word → ℕ} (hN : UnaryFn N) :
    UnaryFn (fun z => vars (N z)) := (degree_unary hN).add (hN.mul hN)

private theorem baseRows_unary {N : Word → ℕ} (hN : UnaryFn N) :
    UnaryFn (fun z => baseRows (N z)) :=
  ((degree_unary hN).mul (UnaryFn.const 2)).add ((hN.mul hN).mul (UnaryFn.const 3))

private theorem allRows_unary {N : Word → ℕ} (hN : UnaryFn N) :
    UnaryFn (fun z => allRows (N z)) :=
  (baseRows_unary hN).add ((degree_unary hN).add (degree_unary hN))

private theorem kind_unary {N k : Word → ℕ} (hN : UnaryFn N) (hk : UnaryFn k) :
    UnaryFn (fun z => kind (N z) (k z)) := by
  have cells := hN.mul hN
  have rows := cells.add hN
  have cols := rows.add hN
  exact UnaryFn.ite (FPPred.lt hk cells) (UnaryFn.const 0)
    (UnaryFn.ite (FPPred.lt hk rows) (UnaryFn.const 1)
      (UnaryFn.ite (FPPred.lt hk cols) (UnaryFn.const 2) (UnaryFn.const 3)))

private theorem actor_unary {N k : Word → ℕ} (hN : UnaryFn N) (hk : UnaryFn k) :
    UnaryFn (fun z => actor (N z) (k z)) := by
  have cells := hN.mul hN
  have rows := cells.add hN
  have cols := rows.add hN
  exact UnaryFn.ite (FPPred.lt hk cells) (hk.div hN)
    (UnaryFn.ite (FPPred.lt hk rows) (hk.sub cells)
      (UnaryFn.ite (FPPred.lt hk cols) (hk.sub rows) (hk.sub cols)))

private theorem indicator_fp {p : Word → Prop} (hp : FPPred p) :
    (fun z => indicator (p z)) ∈ FP := by
  classical
  exact hp.ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)

private theorem neg_fp {v : Word → Word} (hv : v ∈ FP) : (fun t => neg (v t)) ∈ FP :=
  run_mem_FP .sub (constFn_mem_FP _) hv

private theorem clipRaw_fp {source : Word → Word} {k : Word → ℕ} (hs : source ∈ FP)
    (hk : UnaryFn k) : (fun t => clipRaw (source t) (k t)) ∈ FP := by
  have N := size_unary.comp hs
  have i := actor_unary N hk
  have g := hk.mod N
  have tag := kind_unary N hk
  have hquery := mem_FP_pair (mem_FP_pair hs i.mem_FP) g.mem_FP
  have hI := mem_FP_pair hs i.mem_FP
  have hP := mem_FP_comp (g := priceLimitWord) hs fields_fp.2.1
  exact (FPPred.eq tag (UnaryFn.const 0)).ite_mem_FP (mem_FP_comp (g := allocationRaw) hquery raw_update_fp.1)
    ((FPPred.eq tag (UnaryFn.const 1)).ite_mem_FP
      (run_mem_FP .add (mem_FP_comp (g := priceRaw false) hI (raw_update_fp.2.1 false)) hP)
      ((FPPred.eq tag (UnaryFn.const 2)).ite_mem_FP
        (run_mem_FP .add (mem_FP_comp (g := priceRaw true) hI (raw_update_fp.2.1 true)) hP)
        (mem_FP_comp (g := weightRaw) hI raw_update_fp.2.2)))

private theorem low_fp {source : Word → Word} {k : Word → ℕ} (hs : source ∈ FP)
    (hk : UnaryFn k) : (fun t => low (source t) (k t)) ∈ FP :=
  (FPPred.eq (kind_unary (size_unary.comp hs) hk) (UnaryFn.const 3)).ite_mem_FP
    (mem_FP_comp (g := floorWord) hs fields_fp.1) (constFn_mem_FP _)

private theorem high_fp {source : Word → Word} {k : Word → ℕ} (hs : source ∈ FP)
    (hk : UnaryFn k) : (fun t => high (source t) (k t)) ∈ FP := by
  have hK := kind_unary (size_unary.comp hs) hk
  exact (FPPred.eq hK (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP _)
    ((FPPred.eq hK (UnaryFn.const 3)).ite_mem_FP (constFn_mem_FP _)
      (run_mem_FP .mul (constFn_mem_FP _) (mem_FP_comp (g := priceLimitWord) hs fields_fp.2.1)))

private theorem aCoeff_fp {source : Word → Word} {k c : Word → ℕ} (hs : source ∈ FP)
    (hk : UnaryFn k) (hc : UnaryFn c) : aCoeff source k c ∈ FP := by
  have N := size_unary.comp hs
  have i := actor_unary N hk
  have g := hk.mod N
  have tag := kind_unary N hk
  have eq := indicator_fp (FPPred.eq hk hc)
  have cells := N.mul N
  have rows := cells.add N
  have cols := rows.add N
  have hR := indicator_fp (FPPred.eq hc (cells.add i))
  have hC := indicator_fp (FPPred.eq hc (rows.add g))
  have hW := indicator_fp (FPPred.eq hc (cols.add i))
  have hAlloc := run_mem_FP .sub
    (run_mem_FP .sub (run_mem_FP .add eq (run_mem_FP .mul (valuationAt_fp hs i g) hW)) hR) hC
  have cAlloc := FPPred.lt hc cells
  have hRow := run_mem_FP .add eq (indicator_fp (cAlloc.and (FPPred.eq (hc.div N) i)))
  have hCol := run_mem_FP .add eq (indicator_fp (cAlloc.and (FPPred.eq (hc.mod N) i)))
  have d := degree_unary N
  have cEnvy := FPPred.le d hc
  have e := hc.sub d
  have hWeight := run_mem_FP .sub
    (run_mem_FP .add eq (indicator_fp (cEnvy.and (FPPred.eq (e.div N) i))))
    (indicator_fp (cEnvy.and (FPPred.eq (e.mod N) i)))
  exact (FPPred.eq tag (UnaryFn.const 0)).ite_mem_FP hAlloc
    ((FPPred.eq tag (UnaryFn.const 1)).ite_mem_FP hRow
      ((FPPred.eq tag (UnaryFn.const 2)).ite_mem_FP hCol hWeight))

private theorem eCoeff_fp {source : Word → Word} {i j c : Word → ℕ} (hs : source ∈ FP)
    (hi : UnaryFn i) (hj : UnaryFn j) (hc : UnaryFn c) : eCoeff source i j c ∈ FP := by
  have N := size_unary.comp hs
  exact (FPPred.lt hc (N.mul N)).ite_mem_FP
    (run_mem_FP .mul (valuationAt_fp hs hi (hc.mod N)) (run_mem_FP .sub
      (indicator_fp (FPPred.eq (hc.div N) hj)) (indicator_fp (FPPred.eq (hc.div N) hi))))
    (constFn_mem_FP _)

private theorem aConstant_fp {source : Word → Word} {k : Word → ℕ} (hs : source ∈ FP)
    (hk : UnaryFn k) : (fun t => aConstant (source t) (k t)) ∈ FP := by
  have tag := kind_unary (size_unary.comp hs) hk
  exact (FPPred.eq tag (UnaryFn.const 0)).ite_mem_FP
    (run_mem_FP .mul (constFn_mem_FP _) (mem_FP_comp (g := priceLimitWord) hs fields_fp.2.1))
    ((FPPred.eq tag (UnaryFn.const 3)).ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _))

private theorem clipTerm_fp {source : Word → Word} {j r : Word → ℕ} (hs : source ∈ FP)
    (hj : UnaryFn j) (hr : UnaryFn r) {v lo hi : Word → Word}
    (hv : v ∈ FP) (hl : lo ∈ FP) (hh : hi ∈ FP) :
    (fun t => clipTerm (source t) (j t) (r t) (v t) (lo t) (hi t)) ∈ FP := by
  classical
  have raw := clipRaw_fp hs hj
  have under := (RationalWordOrderFP.le_pred (low_fp hs hj) raw).not
  have above := (RationalWordOrderFP.le_pred raw (high_fp hs hj)).not
  have first := FPPred.eq hr (UnaryFn.const 0)
  have zero : (fun _ : Word => rat 0) ∈ FP := constFn_mem_FP _
  have h := under.ite_mem_FP (first.ite_mem_FP (run_mem_FP .sub hv hl) zero)
    (above.ite_mem_FP (first.ite_mem_FP (run_mem_FP .sub hh hv) zero)
      (first.ite_mem_FP (run_mem_FP .sub hl hv) (run_mem_FP .sub hv hh)))
  have heq : (fun t => clipTerm (source t) (j t) (r t) (v t) (lo t) (hi t)) =
      (fun t => if ¬ RationalWordOrderFP.le (low (source t) (j t)) (clipRaw (source t) (j t))
        then if r t = 0 then run .sub (v t) (lo t) else rat 0
        else if ¬ RationalWordOrderFP.le (clipRaw (source t) (j t)) (high (source t) (j t))
        then if r t = 0 then run .sub (hi t) (v t) else rat 0
        else if r t = 0 then run .sub (lo t) (v t) else run .sub (v t) (hi t)) := by
    funext t
    simp only [clipTerm, clipSide]
    split_ifs <;> rfl
  rw [heq]
  exact h

private theorem clipValue_fp {source : Word → Word} {j : Word → ℕ} (hs : source ∈ FP)
    (hj : UnaryFn j) {v lo hi : Word → Word}
    (hv : v ∈ FP) (hl : lo ∈ FP) (hh : hi ∈ FP) :
    (fun t => clipValue (source t) (j t) (v t) (lo t) (hi t)) ∈ FP := by
  classical
  have raw := clipRaw_fp hs hj
  have under := (RationalWordOrderFP.le_pred (low_fp hs hj) raw).not
  have above := (RationalWordOrderFP.le_pred raw (high_fp hs hj)).not
  have h := under.ite_mem_FP hl (above.ite_mem_FP hh hv)
  have heq : (fun t => clipValue (source t) (j t) (v t) (lo t) (hi t)) =
      (fun t => if ¬ RationalWordOrderFP.le (low (source t) (j t)) (clipRaw (source t) (j t))
        then lo t
        else if ¬ RationalWordOrderFP.le (clipRaw (source t) (j t)) (high (source t) (j t))
        then hi t else v t) := by
    funext t
    simp only [clipValue, clipSide]
    split_ifs <;> rfl
  rw [heq]
  exact h

private theorem envyTerm_fp {source : Word → Word} {i j r : Word → ℕ} (hs : source ∈ FP)
    (hi : UnaryFn i) (hj : UnaryFn j) (hr : UnaryFn r)
    {e a : Word → Word} (he : e ∈ FP) (ha : a ∈ FP) :
    (fun t => envyTerm (source t) (i t) (j t) (r t) (e t) (a t)) ∈ FP := by
  classical
  have q := mem_FP_pair (mem_FP_pair hs hi.mem_FP) hj.mem_FP
  have hpos := RationalWordOrderFP.nonneg_pred.comp (mem_FP_comp q rawEnvy_fp)
  have E := run_mem_FP .sub ha (hpos.ite_mem_FP he (constFn_mem_FP (rat 0)))
  exact (FPPred.eq hr (UnaryFn.const 0)).ite_mem_FP (hpos.ite_mem_FP (neg_fp he) he)
    ((FPPred.eq hr (UnaryFn.const 1)).ite_mem_FP E (neg_fp E))

theorem programWord_fp : programWord ∈ FP := by
  classical
  have fst := Cobham.fstBlock_mem_FP
  have ff : coefficientSource ∈ FP := mem_FP_comp fst fst
  have row : UnaryFn coefficientRow := UnaryFn.index.comp fst
  have col : UnaryFn coefficientCol := UnaryFn.index
  have N := size_unary.comp ff
  have d := degree_unary N
  have pairs := N.mul N
  have base := baseRows_unary N
  have nvar := vars_unary N
  have twoD := d.mul (UnaryFn.const 2)
  have id2 : UnaryFn clipRowCoordinate := row.div (UnaryFn.const 2)
  have off := row.sub twoD
  have edge : UnaryFn envyRowEdge := (row.sub twoD).div (UnaryFn.const 3)
  have i : UnaryFn envyRowAgent := edge.div N
  have j : UnaryFn envyRowTarget := edge.mod N
  have k : UnaryFn residualCoordinate := (row.sub base).mod d
  have e := d.add ((N.mul i).add j)
  have zero : (fun _ : Word => rat 0) ∈ FP := constFn_mem_FP _
  have clip := clipTerm_fp ff id2 (row.mod (UnaryFn.const 2))
    (aCoeff_fp ff id2 col) zero zero
  have envy := envyTerm_fp ff i j (off.mod (UnaryFn.const 3)) (eCoeff_fp ff i j col)
    (indicator_fp (FPPred.eq col e))
  have w := run_mem_FP .sub (indicator_fp (FPPred.eq col k))
    (clipValue_fp ff k (aCoeff_fp ff k col) zero zero)
  have resid := (FPPred.lt row (base.add d)).ite_mem_FP w (neg_fp w)
  have lin : affineCoefficient ∈ FP :=
    (FPPred.lt row twoD).ite_mem_FP clip ((FPPred.lt row base).ite_mem_FP envy resid)
  have matrix : matrixWord ∈ FP := (FPPred.eq col nvar).ite_mem_FP
    ((FPPred.lt row base).ite_mem_FP zero (constFn_mem_FP _)) lin
  have n' := size_unary.comp fst
  have d' := degree_unary n'
  have base' := baseRows_unary n'
  have ix : UnaryFn idx := UnaryFn.index
  have j' := ix.div (UnaryFn.const 2)
  have k' := (ix.sub base').mod d'
  have rhsClip := neg_fp (clipTerm_fp fst j' (ix.mod (UnaryFn.const 2))
    (aConstant_fp fst j') (low_fp fst j') (high_fp fst j'))
  have rhsResidual := clipValue_fp fst k' (aConstant_fp fst k') (low_fp fst k') (high_fp fst k')
  have rhs : rhsWord ∈ FP :=
    (FPPred.lt ix (d'.mul (UnaryFn.const 2))).ite_mem_FP rhsClip
      ((FPPred.lt ix base').ite_mem_FP zero
        ((FPPred.lt ix (base'.add d')).ite_mem_FP rhsResidual (neg_fp rhsResidual)))
  have objective : objectiveWord ∈ FP := (FPPred.eq ix (vars_unary n')).ite_mem_FP (constFn_mem_FP _) zero
  exact table_fp (allRows_unary size_unary) ((vars_unary size_unary).add (UnaryFn.const 1))
    matrix rhs objective


end FairDivision.FE.MixedManna.DivisibleMembership.BranchWords
