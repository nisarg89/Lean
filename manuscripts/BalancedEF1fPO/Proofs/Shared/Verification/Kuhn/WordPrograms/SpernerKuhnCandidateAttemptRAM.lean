import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnRawCandidateOrder
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnNestedStateRawRAM
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnNestedStateWriteRAM
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnMiddleFacetRAM
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.Combinatorics.SpernerKuhnZeroFacetRAM
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnLastFacetRAM
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.OrientedPaths.SpernerKuhnFaceLiftRAM
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.OrientedPaths.SpernerKuhnFaceDropRAM
import ArithmeticPrograms.RAM.RamArrayExtentInvariant
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Mathlib.Tactic

/-! One actual local-candidate attempt. The input contains only the grid
parameters, a raw slot, and the public state word. The fixed command parses
that word, executes the selected geometric move, and serializes the actual
resulting arrays. Rejected parses and rejected moves output the single zero
flag. Larger and smaller face moves use the separate neighbor array bank. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace FairDivision.FE.SpernerKuhnCandidateAttemptRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame
open SpernerKuhnCellFieldReadRAM SpernerKuhnNestedWordListLayout
open SpernerKuhnArrayBankRenameRAM

/-- Slot zero is the external source, followed by all facets, lift, drop. -/
def cellTarget {n q : ℕ} (j : Fin n) (c : Cell (j.val + 1) q) (slot : ℕ) :
    Option (KuhnRecursiveState n q) :=
  if slot = 0 then some none
  else if h : slot - 1 < j.val + 2 then
    (kuhnFacetNeighbor? c ⟨slot - 1,h⟩).map (fun c' => some ⟨j,c'⟩)
  else if slot = j.val + 3 then kuhnUpwardCandidate? j c
  else if slot = j.val + 4 then kuhnDownwardCandidate? j c
  else none

def target {n q : ℕ} (s : KuhnRecursiveState n q) (slot : ℕ) :
    Option (KuhnRecursiveState n q) :=
  match s with
  | none => if slot = 0 then
      if hn : 0 < n then if hq : 0 < q then
        some (some ⟨⟨0,hn⟩,kuhnOneSourceCell q hq⟩) else none else none
      else none
  | some ⟨j,c⟩ => cellTarget j c slot

theorem target_eq_raw {n q : ℕ} (s : KuhnRecursiveState n q) (slot : ℕ) :
    target s slot = ((kuhnRawLocalCandidates s)[slot]?).join := by
  cases s with
  | none =>
      cases slot <;> simp [target,kuhnRawLocalCandidates]
  | some s =>
      rcases s with ⟨j,c⟩
      cases slot with
      | zero => simp [target,cellTarget,kuhnRawLocalCandidates]
      | succ k =>
          by_cases hk : k < j.val + 2
          · simp [target,cellTarget,kuhnRawLocalCandidates,List.getElem?_append,hk]
          · by_cases hu : k = j.val + 2
            · subst k; simp [target,cellTarget,kuhnRawLocalCandidates,List.getElem?_append]
            · by_cases hd : k = j.val + 3
              · subst k; simp [target,cellTarget,kuhnRawLocalCandidates,List.getElem?_append]
              · have hge : j.val + 4 ≤ k := by omega
                have out : ¬ k + 1 < (kuhnRawLocalCandidates (some ⟨j,c⟩)).length := by
                  rw [kuhnRawLocalCandidates_length]
                  dsimp only
                  omega
                rw [getElem?_neg (kuhnRawLocalCandidates (some ⟨j,c⟩)) (k+1) out]
                simp [target,cellTarget,hk,hu,hd]

structure Case where
  dimension : ℕ
  scale : ℕ
  word : EOLWord (kuhnNestedWordBits dimension scale)
  slot : ℕ

def parsed (a : Case) : Option (KuhnRecursiveState a.dimension a.scale) :=
  kuhnRecursiveStateFromList? a.dimension a.scale (eolWordToList a.word)

def result (a : Case) : Option (KuhnRecursiveState a.dimension a.scale) :=
  (parsed a).bind (fun s => target s a.slot)

def inputWords (a : Case) : List ℕ :=
  [a.dimension,a.scale,a.slot] ++ bitWords (eolWordToList a.word)

def outputWords (a : Case) : List ℕ :=
  match result a with
  | none => [0]
  | some s => 1 :: bitWords (kuhnRecursiveStateToList s)

/-- Scratch extents describe fresh zero RAM. Their values are never read
by the machine and do not supply it with a decoded cell or candidate. -/
def scratchDimension (a : Case) : ℕ :=
  let d := SpernerKuhnNestedStateRawRAM.dimension a.word
  if d = 0 then 1
  else if a.slot = d + 2 then d + 1
  else if a.slot = d + 3 then d - 1 else d

def extent (a : Case) (name : String) : ℕ :=
  let d := SpernerKuhnNestedStateRawRAM.dimension a.word
  if name = "kuhn.base" then d + 1
  else if name = "kuhn.perm" ∨ name = "kuhn.inverse" then d
  else if name = "neighbor.base" then scratchDimension a + 1
  else if name = "neighbor.perm" ∨ name = "neighbor.inverse" then scratchDimension a
  else 0

def reject : Com := .write (.lit 0)

def refresh : Com :=
  .seq SpernerKuhnNestedStateReadRAM.widths
    (SpernerRecordedSlotMeshRAM.measure "kuhn.dimension" "kuhn.dbits")

def emitCell (neighbor : Bool) : Com :=
  .ite (.eq (.var "kuhn.cellValid") (.lit 1))
    (.seq refresh (.seq (.write (.lit 1))
      (if neighbor then candidate SpernerKuhnNestedStateWriteRAM.cell
       else SpernerKuhnNestedStateWriteRAM.cell))) reject

def emitSource : Com :=
  .seq SpernerKuhnNestedStateReadRAM.widths
    (.seq (.write (.lit 1)) SpernerKuhnNestedStateWriteRAM.source)

def facet : Com :=
  .seq (.assign "facet.index" (.sub (.var "candidate.slot") (.lit 1)))
    (.seq (.ite (.eq (.var "facet.index") (.lit 0)) SpernerKuhnZeroFacetRAM.program
      (.ite (.eq (.var "facet.index") (.var "kuhn.dimension"))
        SpernerKuhnLastFacetRAM.program SpernerKuhnMiddleFacetRAM.program))
      (emitCell false))

def upward : Com :=
  .ite (.lt (.add (.var "state.face") (.lit 1)) (.var "kuhn.topDimension"))
    (.seq SpernerKuhnFaceLiftRAM.program (emitCell true)) reject

def downward : Com :=
  .ite (.lt (.lit 0) (.var "state.face"))
    (.seq SpernerKuhnFaceDropRAM.program (emitCell true)) reject

def fromCell : Com :=
  .ite (.eq (.var "candidate.slot") (.lit 0)) emitSource
    (.ite (.lt (.var "candidate.slot") (.add (.var "kuhn.dimension") (.lit 2))) facet
      (.ite (.eq (.var "candidate.slot") (.add (.var "kuhn.dimension") (.lit 2))) upward
        (.ite (.eq (.var "candidate.slot") (.add (.var "kuhn.dimension") (.lit 3)))
          downward reject)))

/-- The unique one-dimensional source cell is computed from q, not baked
into the machine as a cell-specific output literal. -/
def sourceCell : Com :=
  .seq (.store "neighbor.base" (.lit 0) (.sub (.var "kuhn.q") (.lit 1)))
    (.seq (.store "neighbor.base" (.lit 1) (.lit 1))
      (.seq (.store "neighbor.perm" (.lit 0) (.lit 0))
        (.seq (.assign "state.face" (.lit 0))
          (.seq (.assign "kuhn.dimension" (.lit 1))
            (.seq (.assign "kuhn.cellValid" (.lit 1)) (emitCell true))))))

def fromSource : Com :=
  .ite (.eq (.var "candidate.slot") (.lit 0))
    (.ite (.lt (.lit 0) (.var "kuhn.topDimension"))
      (.ite (.lt (.lit 0) (.var "kuhn.q")) sourceCell reject) reject) reject

def choose : Com :=
  .ite (.eq (.var "state.isSource") (.lit 1)) fromSource fromCell

def program : Com :=
  .seq (.read "candidate.inputLength")
    (.seq (.read "kuhn.topDimension") (.seq (.read "kuhn.q")
      (.seq (.read "candidate.slot")
        (.seq SpernerKuhnNestedStateReadRAM.program
          (.ite (.eq (.var "state.valid") (.lit 1)) choose reject)))))

def budget (n q slot : ℕ) : ℕ :=
  8 * SpernerKuhnNestedStateReadRAM.wordBound n q + slot + 4096

def cost (n q : ℕ) : ℕ :=
  SpernerKuhnNestedStateRawRAM.runCost n q +
    20000 * (n + 1) ^ 2 + 1000 * ((n + 1) * (q.size + n.size + 1)) +
    1000 * kuhnNestedWordBits n q + 4096

private theorem unreachable (B : ℕ) (c : Com) :
    Spec B (fun _ => False) c (fun _ _ => False) 0 := by
  intro _ contradiction
  exact contradiction.elim

private theorem failedEmission (B : ℕ) (neighbor : Bool) (hB : 2 < B) :
    Spec B (fun σ => σ.vars "kuhn.cellValid" = 0) (emitCell neighbor)
      (fun σ τ => τ.out = σ.out ++ [0]) 6 := by
  have no := unreachable B (.seq refresh (.seq (.write (.lit 1))
    (if neighbor then candidate SpernerKuhnNestedStateWriteRAM.cell
     else SpernerKuhnNestedStateWriteRAM.cell)))
  intro σ hσ
  unfold emitCell reject
  run_vcg [no]
  all_goals simp_all [bitWord]
  all_goals omega

private theorem baseBounds {n q slot B : ℕ} (hB : budget n q slot < B) :
    n + 4 < B ∧ q < B ∧ 2 ^ (n.size + 1) < B := by
  have hp : SpernerKuhnNestedStateReadRAM.wordBound n q < B := by unfold budget at hB; omega
  obtain ⟨a,b,c,_,_⟩ := SpernerKuhnNestedStateReadRAM.register_bounds hp
  exact ⟨a,b,c⟩

private def CellReady {n q : ℕ} (j : Fin n) (c : Cell (j.val + 1) q)
    (neighbor : Bool) (σ : Env) : Prop :=
  σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
    σ.vars "state.face" = j.val ∧ σ.vars "kuhn.dimension" = j.val + 1 ∧
    σ.arrs (if neighbor then "neighbor.base" else "kuhn.base") = List.ofFn c.base ∧
    σ.arrs (if neighbor then "neighbor.perm" else "kuhn.perm") =
      List.ofFn (fun i => (c.perm i).val)

/-- The final serialization recomputes every required field width. -/
theorem emitCell_spec {n q : ℕ} (j : Fin n) (c : Cell (j.val + 1) q)
    (neighbor : Bool) (B : ℕ) (hB : budget n q 0 < B) :
    Spec B (fun σ => CellReady j c neighbor σ ∧ σ.vars "kuhn.cellValid" = 1)
      (emitCell neighbor)
      (fun σ τ => τ.out = σ.out ++ (1 :: bitWords
        (kuhnRecursiveStateToList (some ⟨j,c⟩))))
      (1000 * ((n + 1) * (q.size + n.size + 1)) +
        1000 * kuhnNestedWordBits n q + 1024) := by
  have hp : SpernerKuhnNestedStateReadRAM.wordBound n q < B := by unfold budget at hB; omega
  have hw := spec_with_write_frame ["state.face","kuhn.dimension","kuhn.cellValid"]
    (SpernerKuhnNestedStateReadRAM.widths_spec n q B hp)
    (by intro x hx; simp only [List.mem_cons,List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide)
  obtain ⟨hnB, hqB, hpowB⟩ := baseBounds hB
  have boundDim : j.val + 1 ≤ n := by omega
  have sizeDim := Nat.size_le_size boundDim
  have mySize : q.size + n.size + 1 ≤ (n + 1) * (q.size + n.size + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have massBase : (22 * q.size + 17) * (j.val + 2) ≤ 39 * ((n + 1) * (q.size + n.size + 1)) := by
    calc
      _ ≤ (39 * (q.size + n.size + 1)) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have massPerm : (22 * (j.val + 1).size + 17) * (j.val + 1) ≤ 39 * ((n + 1) * (q.size + n.size + 1)) := by
    calc
      _ ≤ (39 * (q.size + n.size + 1)) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have pad : SpernerKuhnNestedCellPayloadRAM.paddingLength n q (j.val + 1) ≤ kuhnNestedWordBits n q := by
    unfold SpernerKuhnNestedCellPayloadRAM.paddingLength kuhnNestedWordBits
    omega
  let charge := 1 + (Cond.eq (Expr.var "kuhn.cellValid") (Expr.lit 1)).size +
      (12 * q.size + 12 * n.size + 20 + (12 * (j.val + 1).size + 10) +
        (1 + (Expr.lit 1).size +
          (22 * n.size + (22 * q.size + 17) * (j.val + 2) +
            (22 * (j.val + 1).size + 17) * (j.val + 1) +
            22 * SpernerKuhnNestedCellPayloadRAM.paddingLength n q (j.val + 1) + 100)))
  have hclock : charge ≤
      1000 * ((n + 1) * (q.size + n.size + 1)) + 1000 * kuhnNestedWordBits n q + 1024 := by
    simp only [charge, Cond.size, Expr.size, Nat.mul_assoc]
    omega
  have hd := spec_with_fields ["state.face","kuhn.topDimension","kuhn.qbits","kuhn.nbits","kuhn.dimension"]
    (SpernerRecordedSlotMeshRAM.measure_spec "kuhn.dimension" "kuhn.dbits"
      B (j.val + 1) (by omega) (by omega)) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hc := SpernerKuhnNestedStateWriteRAM.cell_spec j c B hp
  cases neighbor
  · intro σ hσ
    suffices exactRun : ∃ τ, Run B (emitCell false) σ τ charge ∧
        τ.out = σ.out ++ (1 :: bitWords (kuhnRecursiveStateToList (some ⟨j,c⟩))) by
      obtain ⟨τ,hr,heq⟩ := exactRun
      exact ⟨τ,hr.mono hclock,heq⟩
    unfold emitCell refresh charge
    run_vcg [hw,hd,hc]
    all_goals simp_all [CellReady,FieldsAgree,List.append_assoc]
    all_goals unfold budget SpernerKuhnNestedStateReadRAM.wordBound at hB
    all_goals nlinarith
  · have hcc := candidate_spec hc
    have bankBase : bank.symm "kuhn.base" = "neighbor.base" := by decide
    have bankPerm : bank.symm "kuhn.perm" = "neighbor.perm" := by decide
    intro σ hσ
    suffices exactRun : ∃ τ, Run B (emitCell true) σ τ charge ∧
        τ.out = σ.out ++ (1 :: bitWords (kuhnRecursiveStateToList (some ⟨j,c⟩))) by
      obtain ⟨τ,hr,heq⟩ := exactRun
      exact ⟨τ,hr.mono hclock,heq⟩
    unfold emitCell refresh charge
    run_vcg [hw,hd,hcc]
    all_goals simp_all [CellReady,FieldsAgree,environment,bankBase,bankPerm,List.append_assoc]
    all_goals unfold budget SpernerKuhnNestedStateReadRAM.wordBound at hB
    all_goals nlinarith

private theorem facet_spec {n q : ℕ} (j : Fin n) (c : Cell (j.val + 1) q)
    (slot B : ℕ) (hB : budget n q slot < B) (hslot : 0 < slot)
    (hm : slot - 1 < j.val + 2)
    (vBound : j.val + 1 + (j.val + 2) * (2 ^ q.size + 1) + 2 ^ (j.val + 1).size + q + 128 < B)
    (lastBound : 2 * (j.val + 1) + q + 2 ^ q.size + 2 ^ (j.val + 1).size + 128 < B) :
    Spec B (fun σ => CellReady j c false σ ∧ σ.vars "candidate.slot" = slot ∧
      (σ.arrs "kuhn.inverse").length = j.val + 1 ∧
      σ.arrs "neighbor.base" = List.replicate (j.val + 2) 0 ∧
      σ.arrs "neighbor.perm" = List.replicate (j.val + 1) 0)
      facet
      (fun σ τ => τ.out = σ.out ++ match kuhnFacetNeighbor? c ⟨slot - 1,hm⟩ with
        | none => [0]
        | some t => 1 :: bitWords (kuhnRecursiveStateToList (some ⟨j,t⟩))) (cost n q - 16) := by
  let m : Fin (j.val + 2) := ⟨slot - 1,hm⟩
  let charge := 1000 * ((n + 1) * (q.size + n.size + 1)) + 1000 * kuhnNestedWordBits n q + 1024
  let moveClock := 500 * (j.val + 2)^2 + 150 * (j.val + 2) + 216
  have nLt := j.isLt
  have square : (j.val + 2)^2 ≤ (n + 1)^2 := Nat.pow_le_pow_left (by omega) _
  have dimSquare : j.val + 2 ≤ (n + 1)^2 :=
    (show j.val + 2 ≤ n + 1 by omega).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨hnB,hqB,_⟩ := baseBounds hB
  have slots : slot < B := by unfold budget at hB; omega
  have hclean : budget n q 0 < B := by unfold budget at *; omega
  intro σ ⟨⟨hn,hq,hface,hd,hbase,hperm⟩,hs,hi,hnb,hnp⟩
  let ρ := σ.setVar "facet.index" m.val
  have rslot : (Expr.var "candidate.slot").evalB B σ = some slot := by
    simpa [hs] using evalB_var (B := B) (σ := σ) (x := "candidate.slot") (by simpa [hs] using slots)
  have indexRun : Run B (.assign "facet.index" (.sub (.var "candidate.slot") (.lit 1))) σ ρ 4 :=
    Run.assign (evalB_bin (op := .sub) rslot (evalB_lit (by omega)) (by
      change slot - 1 < B
      omega))
  have rix : (Expr.var "facet.index").evalB B ρ = some m.val := by
    simpa [ρ,Env.setVar] using evalB_var (B := B) (σ := ρ) (x := "facet.index") (by
      simp [ρ,Env.setVar,m]; omega)
  have rdim : (Expr.var "kuhn.dimension").evalB B ρ = some (j.val + 1) := by
    simpa [ρ,Env.setVar,hd] using evalB_var (B := B) (σ := ρ) (x := "kuhn.dimension") (by
      simp [ρ,Env.setVar,hd]; omega)
  let move : Com := .ite (.eq (.var "facet.index") (.lit 0)) SpernerKuhnZeroFacetRAM.program
    (.ite (.eq (.var "facet.index") (.var "kuhn.dimension")) SpernerKuhnLastFacetRAM.program
      SpernerKuhnMiddleFacetRAM.program)
  have zeroTest := evalB_condEq rix (evalB_lit (by omega : 0 < B))
  have lastTest := evalB_condEq rix rdim
  have ready {t : Cell (j.val + 1) q} {u : Env} (r : Run B move ρ u moveClock)
      (hq' : u.vars "kuhn.q" = q) (hn' : u.vars "kuhn.topDimension" = n)
      (hf' : u.vars "state.face" = j.val) (hd' : u.vars "kuhn.dimension" = j.val + 1)
      (hb : u.arrs "kuhn.base" = List.ofFn t.base) (hp : u.arrs "kuhn.perm" = List.ofFn (fun i => (t.perm i).val))
      (hv : u.vars "kuhn.cellValid" = 1) (ho : u.out = σ.out) (chosen : kuhnFacetNeighbor? c m = some t) :
      ∃ τ, Run B facet σ τ (cost n q - 16) ∧
        τ.out = σ.out ++ (match kuhnFacetNeighbor? c m with
          | none => [0] | some t => 1 :: bitWords (kuhnRecursiveStateToList (some ⟨j,t⟩))) := by
    obtain ⟨τ,write,reply⟩ := emitCell_spec j t false B hclean u ⟨⟨hn',hq',hf',hd',hb,hp⟩,hv⟩
    refine ⟨τ,(indexRun.seq (r.seq write)).mono ?_,?_⟩
    · dsimp only [moveClock]; unfold cost; omega
    · simpa only [chosen,ho] using reply
  have rejected {u : Env} (r : Run B move ρ u moveClock)
      (hv : u.vars "kuhn.cellValid" = 0) (ho : u.out = σ.out)
      (chosen : kuhnFacetNeighbor? c m = none) :
      ∃ τ, Run B facet σ τ (cost n q - 16) ∧
        τ.out = σ.out ++ (match kuhnFacetNeighbor? c m with
          | none => [0] | some t => 1 :: bitWords (kuhnRecursiveStateToList (some ⟨j,t⟩))) := by
    obtain ⟨τ,write,reply⟩ := failedEmission B false (by omega) u hv
    refine ⟨τ,(indexRun.seq (r.seq write)).mono ?_,?_⟩
    · dsimp only [moveClock]; unfold cost; omega
    · simpa only [chosen,ho] using reply
  by_cases first : m.val = 0
  · have mzero : m = 0 := Fin.ext first
    have facet_eq : kuhnFacetNeighbor? c m = kuhnZeroFacetNeighbor? c := by
      rw [kuhnFacetNeighbor?,if_pos mzero]
    obtain ⟨u,r,hv,hb,hp,hd',_,ho⟩ := SpernerKuhnZeroFacetRAM.program_spec c B vBound ρ
      ⟨hd,hq,hbase,hperm,hi,hnb,hnp⟩
    have rr : Run B move ρ u moveClock := by
      apply (Run.ite_true (b := .eq (.var "facet.index") (.lit 0)) (d := _)
        (by simpa [first] using zeroTest) r).mono
      simp only [moveClock,Cond.size,Expr.size,Nat.add_assoc,Nat.reduceAdd]
      omega
    cases eq : kuhnZeroFacetNeighbor? c with
    | none => exact rejected rr (by simpa [eq] using hv) ho (facet_eq.trans eq)
    | some t =>
      have hf := kuhnCellFields_of_accepted (SpernerKuhnZeroFacetRAM.fields c) t
        (by simpa [SpernerKuhnZeroFacetRAM.fields_decode] using eq)
      refine ready rr ((r.frame_var _ (by decide)).trans hq)
        ((r.frame_var _ (by decide)).trans hn) ((r.frame_var _ (by decide)).trans hface) hd' ?_ ?_
        (by simpa [eq] using hv) ho (facet_eq.trans eq)
      · rw [← hf] at hb
        simpa [baseValues,kuhnCellFields] using hb
      · rw [← hf] at hp
        simpa [permValues,kuhnCellFields] using hp
  · have mnone : m ≠ 0 := fun h => first (congrArg Fin.val h)
    have nz : (Cond.eq (.var "facet.index") (.lit 0)).evalB B ρ = some false := by
      simpa [first] using zeroTest
    by_cases last : m.val = j.val + 1
    · have mend : m = Fin.last (j.val + 1) := Fin.ext last
      have facet_eq : kuhnFacetNeighbor? c m = kuhnLastFacetNeighbor? c := by
        rw [kuhnFacetNeighbor?,if_neg mnone,if_pos mend]
      obtain ⟨u,r,hv,hd',_,ho,fields⟩ := SpernerKuhnLastFacetRAM.program_spec c B lastBound ρ
        ⟨hd,hbase,hperm,hnb,hnp⟩
      have rr : Run B move ρ u moveClock := by
        apply (Run.ite_false nz (Run.ite_true (by simpa [last] using lastTest) r)).mono
        simp only [moveClock,Cond.size,Expr.size,Nat.add_assoc,Nat.reduceAdd]
        omega
      by_cases legal : DownValid c
      · have eq : kuhnLastFacetNeighbor? c = some (predCell c legal) := by simp [kuhnLastFacetNeighbor?,legal]
        obtain ⟨hb,hp⟩ := fields legal
        exact ready rr ((r.frame_var _ (by decide)).trans hq)
          ((r.frame_var _ (by decide)).trans hn) ((r.frame_var _ (by decide)).trans hface)
          hd' hb hp (by simpa [eq] using hv) ho (facet_eq.trans eq)
      · have eq : kuhnLastFacetNeighbor? c = none := by simp [kuhnLastFacetNeighbor?,legal]
        exact rejected rr (by simpa [eq] using hv) ho (facet_eq.trans eq)
    · have mnotlast : m ≠ Fin.last (j.val + 1) := fun h => last (congrArg Fin.val h)
      have facet_eq : kuhnFacetNeighbor? c m = kuhnMiddleFacetNeighbor? c m := by
        rw [kuhnFacetNeighbor?,if_neg mnone,if_neg mnotlast]
      have hpos : 0 < m.val := by omega
      have hmid : m.val < j.val + 1 := by have := m.isLt; omega
      obtain ⟨u,r,hv,hb,hp,hd',_,_,ho⟩ := SpernerKuhnMiddleFacetRAM.program_spec c m hpos hmid B
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using
          (show j.val + 1 + (j.val + 2) * (2 ^ q.size + 1) + 2 ^ (j.val + 1).size + q + 64 < B by omega))
        ρ ⟨hd,hq,by simp [ρ,Env.setVar],hbase,hperm,hi⟩
      have rr : Run B move ρ u moveClock := by
        apply (Run.ite_false nz (Run.ite_false (by simpa [last] using lastTest) r)).mono
        simp only [moveClock,Cond.size,Expr.size,Nat.add_assoc,Nat.reduceAdd]
        omega
      cases eq : kuhnMiddleFacetNeighbor? c m with
      | none => exact rejected rr (by simpa [eq] using hv) ho (facet_eq.trans eq)
      | some t =>
        have hf := kuhnCellFields_of_accepted (SpernerKuhnMiddleFacetRAM.fields c m hpos hmid) t
          (by simpa [SpernerKuhnMiddleFacetRAM.fields_decode] using eq)
        have oldBase : baseValues (SpernerKuhnMiddleFacetRAM.fields c m hpos hmid) = List.ofFn c.base := by
          simp only [baseValues,SpernerKuhnMiddleFacetRAM.fields,kuhnCellFields,BitVec.toNat_ofNatLT]
        refine ready rr ((r.frame_var _ (by decide)).trans hq)
          ((r.frame_var _ (by decide)).trans hn) ((r.frame_var _ (by decide)).trans hface) hd' ?_ ?_
          (by simpa [eq] using hv) ho (facet_eq.trans eq)
        · rw [← oldBase, ← hf] at hb
          simpa [baseValues,kuhnCellFields] using hb
        · rw [← hf] at hp
          simpa [permValues,kuhnCellFields] using hp

private theorem castCell_arrays {d e q : ℕ} (h : d = e) (c : Cell d q) :
    let t : Cell e q := cast (congrArg (fun k => Cell k q) h) c
    List.ofFn t.base = List.ofFn c.base ∧
      List.ofFn (fun i => (t.perm i).val) = List.ofFn (fun i => (c.perm i).val) := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem fromCell_spec {n q : ℕ} (j : Fin n) (c : Cell (j.val + 1) q)
    (slot B : ℕ) (hB : budget n q slot < B)
    (scratch : ℕ)
    (hscratch : scratch = if slot = j.val + 3 then j.val + 2
      else if slot = j.val + 4 then j.val else j.val + 1) :
    Spec B (fun σ => CellReady j c false σ ∧ σ.vars "candidate.slot" = slot ∧
      (σ.arrs "kuhn.inverse").length = j.val + 1 ∧
      σ.arrs "neighbor.base" = List.replicate (scratch + 1) 0 ∧
      σ.arrs "neighbor.perm" = List.replicate scratch 0)
      fromCell
      (fun σ τ => τ.out = σ.out ++ match cellTarget j c slot with
        | none => [0]
        | some s => 1 :: bitWords (kuhnRecursiveStateToList s))
      (cost n q) := by
  have hn := j.isLt
  have hp : SpernerKuhnNestedStateReadRAM.wordBound n q < B := by unfold budget at hB; omega
  obtain ⟨hnB,hqB,_⟩ := baseBounds hB
  obtain ⟨_, _, _, _, resource⟩ := SpernerKuhnNestedStateReadRAM.register_bounds hp
  have slots : slot < B := by unfold budget at hB; omega
  have clean : budget n q 0 < B := by unfold budget at *; omega
  have dimension : j.val + 1 ≤ n := by omega
  have powDim : 2 ^ (j.val + 1).size ≤ 2 ^ (n.size + 1) :=
    Nat.pow_le_pow_right (by decide) (by
      have := Nat.size_le_size dimension
      omega)
  have cap : (j.val + 2) * (2 ^ q.size + 1) ≤ (n + 1) * (2 ^ q.size + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have expand : n + 2 ^ q.size ≤ (n + 1) * (2 ^ q.size + 1) := by
    have h : n ≤ n * (2 ^ q.size + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
    calc
      _ ≤ n * (2 ^ q.size + 1) + (2 ^ q.size + 1) := Nat.add_le_add h (Nat.le_succ _)
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have vBound : j.val + 1 + (j.val + 2) * (2 ^ q.size + 1) + 2 ^ (j.val + 1).size + q + 128 < B := by omega
  have lastBound : 2 * (j.val + 1) + q + 2 ^ q.size + 2 ^ (j.val + 1).size + 128 < B := by omega
  have liftFits : 2 * j.val + q + 64 < B := by
    have hstep : 2 * j.val + q ≤ 2 * (j.val + 1) + q :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
    have hnext : 2 * (j.val + 1) + q ≤ 2 * (j.val + 1) + q + 2 ^ q.size + 2 ^ (j.val + 1).size :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact (Nat.add_lt_add_of_le_of_lt (hstep.trans hnext) (by decide : 64 < 128)).trans lastBound
  have sizeCap : (n + 1).size ≤ (n + 1)^2 :=
    (Lax109476Proofs.RationalSizeBounds.size_le_self _).trans (Nat.le_self_pow (by decide) _)
  have dimCap : n + 1 ≤ (n + 1)^2 := Nat.le_self_pow (by decide) _
  have qCap : q.size + n.size + 1 ≤ (n + 1) * (q.size + n.size + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  let charge := 1000 * ((n + 1) * (q.size + n.size + 1)) + 1000 * kuhnNestedWordBits n q + 1024
  intro σ ⟨ready,slotWord,inverseWord,nearBase,nearPerm⟩
  obtain ⟨nWord,qWord,faceWord,dimWord,baseWord,permWord⟩ := ready
  have evalRegister (x : String) (v : ℕ) (h : σ.vars x = v) (fit : v < B) :
      (Expr.var x).evalB B σ = some v := by
    simpa [h] using evalB_var (B := B) (σ := σ) (x := x) (by simpa [h] using fit)
  have xs := evalRegister "candidate.slot" slot slotWord slots
  have xd := evalRegister "kuhn.dimension" (j.val + 1) dimWord (by omega)
  have xf := evalRegister "state.face" j.val faceWord (by omega)
  have xn := evalRegister "kuhn.topDimension" n nWord (by omega)
  have dim2 := evalB_bin (op := .add) xd (evalB_lit (by omega : 2 < B)) (by change j.val + 1 + 2 < B; omega)
  have dim3 := evalB_bin (op := .add) xd (evalB_lit (by omega : 3 < B)) (by change j.val + 1 + 3 < B; omega)
  have f1 := evalB_bin (op := .add) xf (evalB_lit (by omega : 1 < B)) (by change j.val + 1 < B; omega)
  have testZero := evalB_condEq xs (evalB_lit (by omega : 0 < B))
  have testFacet := evalB_condLt xs dim2
  have testUp := evalB_condEq xs dim2
  have testDown := evalB_condEq xs dim3
  have testLift := evalB_condLt f1 xn
  have testDrop := evalB_condLt (evalB_lit (by omega : 0 < B)) xf
  have rejectRun := Run.write (σ := σ) (evalB_lit (B := B) (n := 0) (by omega))
  by_cases zero : slot = 0
  · obtain ⟨u,rw,qw,dw,nWidth,_,_,_,out⟩ := SpernerKuhnNestedStateReadRAM.widths_spec n q B hp σ ⟨nWord,qWord⟩
    have mark := Run.write (σ := u) (evalB_lit (B := B) (n := 1) (by omega))
    let v := { u with out := u.out ++ [1] }
    obtain ⟨τ,rwrite,reply,_,_⟩ := SpernerKuhnNestedStateWriteRAM.source_spec n q B hp v
      ⟨nWidth, dw,qw⟩
    have r : Run B fromCell σ τ _ :=
      Run.ite_true (by simpa [zero] using testZero) (rw.seq (mark.seq rwrite))
    refine ⟨τ,r.mono ?_,?_⟩
    · unfold cost
      simp only [Cond.size,Expr.size]
      omega
    · simpa [cellTarget,zero,v,out,List.append_assoc] using reply
  · have nz : (Cond.eq (.var "candidate.slot") (.lit 0)).evalB B σ = some false := by
      simpa [zero] using testZero
    by_cases face : slot - 1 < j.val + 2
    · have side : slot < j.val + 1 + 2 := by omega
      have exactScratch : scratch = j.val + 1 := by rw [hscratch]; split_ifs <;> omega
      obtain ⟨τ,r,reply⟩ := facet_spec j c slot B hB (by omega) face vBound lastBound σ
        ⟨⟨nWord,qWord,faceWord,dimWord,baseWord,permWord⟩,slotWord,inverseWord,
          by simpa [exactScratch] using nearBase,by simpa [exactScratch] using nearPerm⟩
      have run : Run B fromCell σ τ _ :=
        Run.ite_false nz (Run.ite_true (by simpa [side] using testFacet) r)
      refine ⟨τ,run.mono ?_,?_⟩
      · have positive : 16 ≤ cost n q := by unfold cost; omega
        simp only [Cond.size,Expr.size]
        omega
      · cases h : kuhnFacetNeighbor? c ⟨slot - 1,face⟩ <;> simpa [cellTarget,zero,face,h] using reply
    · have side : ¬ slot < j.val + 1 + 2 := by omega
      have nf : (Cond.lt (.var "candidate.slot") (.add (.var "kuhn.dimension") (.lit 2))).evalB B σ = some false := by
        simpa [side] using testFacet
      by_cases up : slot = j.val + 3
      · have yu : (Cond.eq (.var "candidate.slot") (.add (.var "kuhn.dimension") (.lit 2))).evalB B σ = some true := by
          simpa [up,Nat.add_assoc] using testUp
        by_cases room : j.val + 1 < n
        · have exactScratch : scratch = j.val + 2 := by simp [hscratch,up]
          obtain ⟨u,r,hvalid,hd,_,hf,hb,hp,_,_,_,ho⟩ :=
            SpernerKuhnFaceLiftRAM.program_spec c B j.val (by omega) σ
              ⟨dimWord,faceWord,baseWord,permWord,by simpa [exactScratch] using nearBase,
                by simpa [exactScratch] using nearPerm⟩
          let k : Fin n := ⟨j.val + 1,room⟩
          obtain ⟨τ,write,reply⟩ := emitCell_spec k (kuhnFaceLiftCell c) true B clean u
            ⟨⟨(r.frame_var _ (by decide)).trans nWord,(r.frame_var _ (by decide)).trans qWord,hf,hd,hb,hp⟩,hvalid⟩
          have run : Run B fromCell σ τ _ := Run.ite_false nz (Run.ite_false nf
            (Run.ite_true yu (Run.ite_true (by simpa [room] using testLift) (r.seq write))))
          refine ⟨τ,run.mono ?_,?_⟩
          · have hsize := (Nat.size_le_size (show j.val + 2 ≤ n + 1 by omega)).trans sizeCap
            simp only [Cond.size,Expr.size]; unfold cost; omega
          · simpa [cellTarget,zero,face,up,kuhnUpwardCandidate?,room,kuhnFaceLiftCellComputable_eq,k,ho] using reply
        · have run : Run B fromCell σ _ _ := Run.ite_false nz (Run.ite_false nf
            (Run.ite_true yu (Run.ite_false (by simpa [room] using testLift) rejectRun)))
          exact ⟨_,run.mono (by simp only [Cond.size,Expr.size]; unfold cost; omega),
            by simp [cellTarget,zero,face,up,kuhnUpwardCandidate?,room]⟩
      · have nu : (Cond.eq (.var "candidate.slot") (.add (.var "kuhn.dimension") (.lit 2))).evalB B σ = some false := by
          simpa [up,Nat.add_assoc] using testUp
        by_cases down : slot = j.val + 4
        · have yd : (Cond.eq (.var "candidate.slot") (.add (.var "kuhn.dimension") (.lit 3))).evalB B σ = some true := by
            simpa [down,Nat.add_assoc] using testDown
          by_cases room : 0 < j.val
          · let k := j.val - 1
            let low : Fin n := ⟨k,by omega⟩
            have e₁ : j.val = k + 1 := by omega
            have e₂ : j.val + 1 = k + 2 := by omega
            let upper : Cell (k + 2) q := cast (congrArg (fun t => Cell t q) e₂) c
            have hcast := castCell_arrays e₂ c
            have exactScratch : scratch = j.val := by simp [hscratch,up,down]
            have move_eq : cellTarget j c slot =
                (kuhnFaceDrop? upper).map (fun t => some ⟨low,t⟩) := by
              simp only [cellTarget,if_neg zero,dif_neg face,if_neg up,if_pos down,
                kuhnDownwardCandidate?,dif_pos room]
              rfl
            obtain ⟨u,r,hvalid,_,ho,fields⟩ :=
              SpernerKuhnFaceDropRAM.program_spec upper B (by omega) σ
                ⟨dimWord.trans e₂,faceWord.trans e₁,baseWord.trans hcast.1.symm,
                  permWord.trans hcast.2.symm,by simpa [exactScratch,e₁,Nat.add_assoc] using nearBase,
                  by simpa [exactScratch,e₁] using nearPerm⟩
            have hsize := (Nat.size_le_size (show k + 1 ≤ n + 1 by omega)).trans sizeCap
            have go {τ : Env} {K : ℕ} (write : Run B (emitCell true) u τ K) (clock : K ≤ charge) :
                Run B fromCell σ τ (cost n q) := by
              have run : Run B fromCell σ τ _ := Run.ite_false nz (Run.ite_false nf
                (Run.ite_false nu (Run.ite_true yd (Run.ite_true (by simpa [room] using testDrop) (r.seq write)))))
              apply run.mono
              simp only [Cond.size,Expr.size]
              dsimp only [charge] at clock
              unfold cost
              omega
            by_cases valid : SpernerKuhnFaceDropGuard.Guard upper
            · have eq := SpernerKuhnFaceDropGuard.option_of_guard upper valid
              obtain ⟨hf,hd,_,hb,hp⟩ := fields valid
              obtain ⟨τ,write,reply⟩ := emitCell_spec low (SpernerKuhnFaceDropGuard.lower upper valid) true B clean u
                ⟨⟨(r.frame_var _ (by decide)).trans nWord,(r.frame_var _ (by decide)).trans qWord,hf,hd,hb,hp⟩,
                  by simpa [eq] using hvalid⟩
              exact ⟨τ,go write (by rfl),by simpa [move_eq,eq,ho] using reply⟩
            · have eq : kuhnFaceDrop? upper = none := by
                cases h : kuhnFaceDrop? upper with
                | none => rfl
                | some t => exact False.elim (valid ((SpernerKuhnFaceDropGuard.option_success_iff upper).mp (by simp [h])))
              obtain ⟨τ,write,reply⟩ := failedEmission B true (by omega) u (by simpa [eq] using hvalid)
              exact ⟨τ,go write (by dsimp [charge]; omega),by simpa [move_eq,eq,ho] using reply⟩
          · have run : Run B fromCell σ _ _ := Run.ite_false nz (Run.ite_false nf
              (Run.ite_false nu (Run.ite_true yd (Run.ite_false (by simpa [room] using testDrop) rejectRun))))
            exact ⟨_,run.mono (by simp only [Cond.size,Expr.size]; unfold cost; omega),
              by simp [cellTarget,zero,face,up,down,kuhnDownwardCandidate?,room]⟩
        · have nd : (Cond.eq (.var "candidate.slot") (.add (.var "kuhn.dimension") (.lit 3))).evalB B σ = some false := by
            simpa [down,Nat.add_assoc] using testDown
          have run : Run B fromCell σ _ _ := Run.ite_false nz (Run.ite_false nf
            (Run.ite_false nu (Run.ite_false nd rejectRun)))
          exact ⟨_,run.mono (by simp only [Cond.size,Expr.size]; unfold cost; omega),
            by simp [cellTarget,zero,face,up,down]⟩

private theorem fromSource_spec (n q slot B : ℕ) (hB : budget n q slot < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
      σ.vars "candidate.slot" = slot ∧
      σ.arrs "neighbor.base" = [0,0] ∧ σ.arrs "neighbor.perm" = [0])
      fromSource
      (fun σ τ => τ.out = σ.out ++ match target (none : KuhnRecursiveState n q) slot with
        | none => [0]
        | some s => 1 :: bitWords (kuhnRecursiveStateToList s))
      (cost n q) := by
  have noSource := unreachable B sourceCell
  obtain ⟨nFits,qFits,_⟩ := baseBounds hB
  have slotFits : slot < B := by unfold budget at hB; omega
  have hEmit : 1000 * ((n + 1) * (q.size + n.size + 1)) +
      1000 * kuhnNestedWordBits n q + 1024 + 64 ≤ cost n q := by
    unfold cost
    omega
  intro σ hσ
  by_cases hs : slot = 0
  · by_cases hn : 0 < n
    · by_cases hq : 0 < q
      · have he := emitCell_spec ⟨0,hn⟩ (kuhnOneSourceCell q hq) true B
          (by unfold budget at *; omega)
        unfold fromSource sourceCell
        run_vcg [he]
        all_goals simp_all [CellReady,target,kuhnOneSourceCell,Env.setVar,Env.setArr,
          List.ofFn_succ,List.ofFn_zero]
        all_goals try unfold cost budget SpernerKuhnNestedStateReadRAM.wordBound at *
        all_goals try omega
        all_goals exact ⟨rfl,rfl⟩
      · unfold fromSource
        run_vcg [noSource]
        all_goals simp_all [target]
        all_goals try unfold cost
        all_goals try omega
    · unfold fromSource
      run_vcg [noSource]
      all_goals simp_all [target]
      all_goals try unfold cost
      all_goals try omega
  · unfold fromSource
    run_vcg [noSource]
    all_goals simp_all [target]
    all_goals try unfold cost
    all_goals try omega

private theorem accepted_dimension (a : Case) (s : KuhnRecursiveState a.dimension a.scale)
    (h : parsed a = some s) :
    SpernerKuhnNestedStateRawRAM.dimension a.word =
      match s with | none => 0 | some ⟨j,_⟩ => j.val + 1 := by
  have hc := SpernerKuhnNestedWordListLayout.list_of_accepted
    (eolWordToList a.word) s h
  have hw : kuhnRecursiveStateWord s = a.word := by
    funext i
    have he := congrArg (fun l : List Bool => l[i.val]!) hc
    simpa [kuhnRecursiveStateToList,eolWordToList,getElem!_pos, i.isLt] using he
  rw [← hw]
  cases s with
  | none => simp [SpernerKuhnNestedStateRawRAM.dimension,kuhnRecursiveStateWord,kuhnNestedSourceFlag_true]
  | some s =>
      rcases s with ⟨j,c⟩
      have tagExact : SpernerKuhnNestedWordDecompose.tag (kuhnNestedCellWord j c) = j.val := by
        rw [SpernerKuhnNestedWordDecompose.tag, kuhnNestedWordDimension_cell]
        change (bitVecOfFn (fun i => (BitVec.ofNatLT j.val
          (j.isLt.trans (Nat.lt_size_self a.dimension))).getLsb i)).toNat = j.val
        rw [bitVecOfFn_getLsb_roundtrip, BitVec.toNat_ofNatLT]
      simp [SpernerKuhnNestedStateRawRAM.dimension,kuhnRecursiveStateWord,
        kuhnNestedCellFlag_false,tagExact,j.isLt]

/-- The actual parser dispatches all malformed fixed-width words to the
zero reply; no well-formed geometric input is assumed here. -/
theorem program_spec (a : Case) (B : ℕ) (hB : budget a.dimension a.scale a.slot < B)
    (hlen : (inputWords a).length < B) :
    Spec B
      (fun σ => σ = initEnv (extent a) ((inputWords a).length :: inputWords a))
      program (fun _ τ => τ.out = outputWords a)
      (3 * cost a.dimension a.scale + 64) := by
  have hp : SpernerKuhnNestedStateReadRAM.wordBound a.dimension a.scale < B := by
    unfold budget at hB
    omega
  obtain ⟨hnB,hqB,hpowB⟩ := baseBounds hB
  have clock : SpernerKuhnNestedStateRawRAM.runCost a.dimension a.scale ≤ cost a.dimension a.scale := by
    unfold cost
    omega
  intro σ hσ
  subst σ
  let d := SpernerKuhnNestedStateRawRAM.dimension a.word
  let bits := bitWords (eolWordToList a.word)
  let σ₀ := initEnv (extent a) ((inputWords a).length :: inputWords a)
  let σ₁ := { σ₀.setVar "candidate.inputLength" (inputWords a).length with inp := inputWords a }
  let σ₂ := { σ₁.setVar "kuhn.topDimension" a.dimension with inp := a.scale :: a.slot :: bits }
  let σ₃ := { σ₂.setVar "kuhn.q" a.scale with inp := a.slot :: bits }
  let σ₄ := { σ₃.setVar "candidate.slot" a.slot with inp := bits }
  have r₁ : Run B (.read "candidate.inputLength") σ₀ σ₁ 1 := Run.read rfl
  have r₂ : Run B (.read "kuhn.topDimension") σ₁ σ₂ 1 := Run.read rfl
  have r₃ : Run B (.read "kuhn.q") σ₂ σ₃ 1 := Run.read rfl
  have r₄ : Run B (.read "candidate.slot") σ₃ σ₄ 1 := Run.read rfl
  obtain ⟨σ₅, r₅, parsedState, out⟩ :=
    SpernerKuhnNestedStateRawRAM.program_spec a.word [] B hp σ₄
      ⟨rfl, rfl, rfl, rfl, by simp [σ₄,σ₃,σ₂,σ₁,σ₀,d,extent,initEnv], by simp [σ₄,bits]⟩
  have hn : σ₅.vars "kuhn.topDimension" = a.dimension := r₅.frame_var _ (by decide)
  have hq : σ₅.vars "kuhn.q" = a.scale := r₅.frame_var _ (by decide)
  have hs' : σ₅.vars "candidate.slot" = a.slot := r₅.frame_var _ (by decide)
  have hbase : σ₅.arrs "neighbor.base" = List.replicate (scratchDimension a + 1) 0 :=
    r₅.frame_arr _ (by decide)
  have hperm : σ₅.arrs "neighbor.perm" = List.replicate (scratchDimension a) 0 :=
    r₅.frame_arr _ (by decide)
  have hinverse : (σ₅.arrs "kuhn.inverse").length = d := by
    rw [FairDivision.Optimization.run_array_length r₅ "kuhn.inverse"]
    change (List.replicate d 0).length = d
    exact List.length_replicate
  have hnone : σ₅.out = [] := out
  have flag (x : String) (k : ℕ) (value : σ₅.vars x = k) (bounded : k < B) :
      (Cond.eq (.var x) (.lit 1)).evalB B σ₅ = some (k == 1) := by
    have reg : (Expr.var x).evalB B σ₅ = some k := by
      simpa [value] using evalB_var (B := B) (σ := σ₅) (x := x) (by simpa [value] using bounded)
    exact evalB_condEq reg (evalB_lit (by omega))
  have finish {τ : Env} {K : ℕ}
      (r : Run B (.ite (.eq (.var "state.valid") (.lit 1)) choose reject) σ₅ τ K)
      (hK : K ≤ cost a.dimension a.scale + 16) (reply : τ.out = outputWords a) :
      ∃ τ, Run B program σ₀ τ (3 * cost a.dimension a.scale + 64) ∧ τ.out = outputWords a :=
    ⟨τ, (r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq r))))).mono (by omega),reply⟩
  have validity : σ₅.vars "state.valid" = (if (parsed a).isSome then 1 else 0) := parsedState.1
  cases hs : parsed a with
  | none =>
      have hv : σ₅.vars "state.valid" = 0 := by simpa [hs] using validity
      have rejectRun := Run.write (σ := σ₅) (evalB_lit (B := B) (n := 0) (by omega))
      refine finish (Run.ite_false (flag "state.valid" 0 hv (by omega)) rejectRun) ?_ ?_
      · simp [Cond.size,Expr.size] <;> omega
      · simp [outputWords,result,hs,hnone]
  | some s =>
      have hdim := accepted_dimension a s hs
      have hv : σ₅.vars "state.valid" = 1 := by simpa [hs] using validity
      cases s with
      | none =>
          have hsource : kuhnNestedWordSourceFlag a.word = true := by
            have hc := SpernerKuhnNestedWordListLayout.list_of_accepted
              (eolWordToList a.word) none hs
            have he := congrArg (fun l : List Bool => l[0]!) hc
            simpa [source_toList,eolWordToList,kuhnNestedWordSourceFlag,kuhnNestedWordBits_pos] using he
          have hi : σ₅.vars "state.isSource" = 1 := by
            simpa [hsource,bitWord] using parsedState.2.1
          have qbase : σ₅.arrs "neighbor.base" = [0,0] := by
            simpa [scratchDimension,hdim] using hbase
          have qperm : σ₅.arrs "neighbor.perm" = [0] := by
            simpa [scratchDimension,hdim] using hperm
          obtain ⟨τ,hr,reply⟩ := fromSource_spec a.dimension a.scale a.slot B hB σ₅
            ⟨hn,hq,hs',qbase,qperm⟩
          have runChoose : Run B choose σ₅ τ (4 + cost a.dimension a.scale) :=
            Run.ite_true (flag "state.isSource" 1 hi (by omega)) hr
          refine finish (Run.ite_true (flag "state.valid" 1 hv (by omega)) runChoose) ?_ ?_
          · simp [Cond.size,Expr.size] <;> omega
          · cases htarget : target (none : KuhnRecursiveState a.dimension a.scale) a.slot <;>
              simpa [outputWords,result,hs,hnone,htarget] using reply
      | some s =>
          rcases s with ⟨j,c⟩
          obtain ⟨_,hi,hface,hdim',hbc,hpc⟩ :=
            SpernerKuhnNestedStateRawRAM.parsed_accepted_cell a.word σ₅ parsedState j c hs
          have scratch : scratchDimension a = if a.slot = j.val + 3 then j.val + 2
              else if a.slot = j.val + 4 then j.val else j.val + 1 := by
            simp [scratchDimension,hdim] <;> split_ifs <;> omega
          obtain ⟨τ,hr,reply⟩ := fromCell_spec j c a.slot B hB _ scratch σ₅
            ⟨⟨hn,hq,hface,hdim',hbc,hpc⟩,hs',hinverse.trans hdim,hbase,hperm⟩
          have runChoose : Run B choose σ₅ τ (4 + cost a.dimension a.scale) :=
            Run.ite_false (flag "state.isSource" 0 hi (by omega)) hr
          refine finish (Run.ite_true (flag "state.valid" 1 hv (by omega)) runChoose) ?_ ?_
          · simp [Cond.size,Expr.size] <;> omega
          · cases htarget : cellTarget j c a.slot <;>
              simpa [outputWords,result,hs,hnone,target,htarget] using reply

end FairDivision.FE.SpernerKuhnCandidateAttemptRAM
