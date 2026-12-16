import SantaClaus.Hardness.SparseChildren
import SantaClaus.Hardness.SparseSelector
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram

/-! Width-three priority selection. The first successful mask supplies the
core, selected clauses and both children of the disjoint search. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open SparsePriorityProgram (selectedRaw masked masked_words RawPriority rawCandidates)
open SparsePriorityProgram.Selector

abbrev Pass := ℕ × ℕ × Word

def hits (F : Formula) (M : ℕ) (p : Pass) :=
  (widthFamily F p.1.bits).filter (passCandidate F M p)

def branchAt (F : Formula) (p : Pass) (C : Clause) : List Formula :=
  let H := masked p.2.2 C
  let S := selectedRaw F p.1 H
  [ExecCoreChildProgram.result F S H, DisjointBranchProgram.resultB opposite F S H]

def split (M : ℕ) (F : Formula) : List Formula :=
  firstPass (hits F M) (branchAt F) (passes 3)

variable {m : Word → ℕ} {F : Word → Formula} {C : Word → Clause}

-- uses: mask_fp
theorem masked_fp (mask : Word) (hC : Wire clause C) :
    Wire clause (fun z => masked mask (C z)) := by
  simp only [masked_words]
  exact mask_fp mask hC

-- uses: family_fp masked_fp power_le_fp
theorem hits_fp (hm : UnaryFn m) (hF : Wire formula F) (p : Pass) :
    Wire formula (fun z => hits (F z) (m z) p) := by
  have hw : Wire formula (fun z => widthFamily (F z) p.1.bits) :=
    (family_fp (BinaryArithmetic.toNat p.1.bits) hF (const_wire clause [])).reverse
  have hc := masked_fp p.2.2 (read_wire clause pairSnd_mem_FP)
  have hp := power_le_fp hm.lift (family_fp p.1 hF.lift hc).length (p.1 - p.2.1)
  exact hw.filter (fun z => passCandidate (F z) (m z) p)
    (((FPPred.eq hc.length (UnaryFn.const p.2.1)).and hp).of_iff fun _ => by
      simp only [passCandidate, Bool.and_eq_true, decide_eq_true_eq]
      rfl)

-- uses: family_fp masked_fp children_fp
theorem branchAt_fp (hF : Wire formula F) (p : Pass) (hC : Wire clause C) :
    Wire (many formula) (fun z => branchAt (F z) p (C z)) := by
  have hh := masked_fp p.2.2 hC
  exact children_fp hF (family_fp p.1 hF hh) hh

-- uses: firstPass_fp hits_fp branchAt_fp
theorem split_fp (hm : UnaryFn m) (hF : Wire formula F) :
    Wire (many formula) (fun z => split (m z) (F z)) := by
  exact firstPass_fp (fun z => hits (F z) (m z)) (fun z => branchAt (F z))
    (hits_fp hm hF) (fun p {_} hC => branchAt_fp hF p hC) (passes 3)

-- uses: hits
theorem no_hit {M : ℕ} {G : Formula} {p : Pass} (h : hits G M p = []) :
    passFound G M p = false := by
  apply List.any_eq_false.mpr
  intro C hc he
  have hx : C ∈ hits G M p := List.mem_filter.mpr ⟨hc,he⟩
  simp only [h,List.not_mem_nil] at hx

-- uses: no_hit firstPass_spec
theorem split_spec (M : ℕ) (F : Formula) (hw : ∀ C ∈ F, C.length ≤ 3) :
    ((split M F = []) ∧ (∀ c H, (c,H) ∈ rawCandidates 3 F → 0 < H.length → H.length < c →
      (selectedRaw F c H).length < M ^ (c - H.length))) ∨
      ∃ c H, RawPriority 3 F M c H ∧ split M F =
        [ExecCoreChildProgram.result F (selectedRaw F c H) H,
          DisjointBranchProgram.resultB opposite F (selectedRaw F c H) H] := by
  rcases firstPass_spec (hits F M) (branchAt F) (passes 3) with
    ⟨hout,hn⟩ | ⟨before,p,after,C,hs,hfail,hC,hout⟩
  · left
    refine ⟨hout,passes_failure 3 F M hw (List.any_eq_false.mpr fun q hq => ?_)⟩
    simp [no_hit (hn q hq)]
  right
  obtain ⟨hmem,hacc⟩ := List.mem_filter.mp hC
  let H := masked p.2.2 C
  let S := selectedRaw F p.1 H
  -- SearchHit reads only the two output fields. Injectivity recovers
  -- the corresponding lists without changing the FP encoding.
  let e : SparsePriorityProgram.Selector.Data :=
    ⟨fun _ => false, fun i => if i = 9 then SparsePriorityProgram.Filter.clauseCode H
      else SparsePriorityProgram.Filter.formulaCode S⟩
  have hit : SearchHit F M (passes 3) e :=
    .intro before p after C hs (fun q hq => no_hit (hfail q hq)) hmem hacc rfl rfl
  obtain ⟨c,G,hp,hg,hs'⟩ := SearchHit.priority 3 F M e hw hit
  have hc : Function.Injective SparsePriorityProgram.Filter.clauseCode :=
    Encoding.encodeList_injective Function.injective_id
  have hf : Function.Injective SparsePriorityProgram.Filter.formulaCode :=
    Encoding.encodeList_injective hc
  have hG : H = G := hc hg
  have hS : S = selectedRaw F c G := hf hs'
  refine ⟨c,G,hp,hout.trans ?_⟩
  change [ExecCoreChildProgram.result F S H, DisjointBranchProgram.resultB opposite F S H] = _
  rw [hS,hG]

end SantaClaus.Sparse
