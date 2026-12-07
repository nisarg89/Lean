import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.AggregateWords
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchWords
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchSolution
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.GridApproximation
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.GridLabel
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.KuhnReduction

/-! Physical first-vertex recovery and the exact balanced-divisible Kuhn reduction. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open Complexity Optimization UniformLaxProgramFP RationalWordOpsFP CRNT.Analysis.SpernerN SpernerND
open Lax109476.RationalEncoding Lax109476.RationalCertificates
open SquareUpdateWords BoundedLaxFieldsFP

noncomputable def recoverAtVertex : Word → Word :=
  AggregateWords.answer ∘ fun z => pair (pairFst z) (UniformLaxSolverFP.run
    (BranchWords.programWord (GridWords.squarePacket z)))

theorem recoverAtVertex_fp : recoverAtVertex ∈ FP :=
  mem_FP_comp (g := AggregateWords.answer)
    (mem_FP_pair Cobham.fstBlock_mem_FP
      (mem_FP_comp (g := UniformLaxSolverFP.run)
        (mem_FP_comp (g := BranchWords.programWord) GridWords.physical.1 BranchWords.programWord_fp)
        UniformLaxSolverFP.run_fp)) AggregateWords.answer_fp

theorem recoverAtVertex_correct_of
    (hwrite : ∀ {N : ℕ} (a : PacketData N),
      BranchWords.programWord a.word = block (encodeProgram (BranchInstance.program a)))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ)
    (top : SpernerColoring (stateDimension (n*m)) (GridWords.meshSize (rationalInstanceBits v)))
    (c : Cell (stateDimension (n*m)) (GridWords.meshSize (rationalInstanceBits v)))
    (hcell : isPanchromatic top.color c.simplexVerts)
    (hlabel :
      let source := rationalInstanceBits v
      let v' (i g : Fin (n*m)) : ℝ := (cloneValues v i g : ℚ)
      let F := inducedSimplexMap (unitUpdate v' (Parameters.floor source.length (n * m))
        (Parameters.priceLimit source.length (n * m)))
      ∀ p, F (realGridPoint p) (top.color p) ≤ realGridPoint p (top.color p)) :
    ∃ x : Fin n → Fin m → ℚ,
      recoverAtVertex (pair (rationalInstanceBits v) (block (List.ofFn (c.vertex 0).1))) =
        rationalInstanceBits x ∧ isSolution v x := by
  obtain ⟨a, η, hword, hv, hδ, hP, hbox, hη, hres, hprec⟩ :=
    first_vertex_has_small_residual hn hm v top c hcell hlabel
  obtain ⟨u, dual, hsolve, hu, hgood⟩ :=
    branch_exact_solution hn hm v a hv hδ hP hbox η hη hres hprec
  let N := n*m
  let p : Fin (BranchInstance.variableCount N + 1) → ℚ := Fin.lastCases 0 u
  have hrun : UniformLaxSolverFP.run (block (encodeProgram (BranchInstance.program a))) =
      block (encodeCertificate (.optimal p dual)) := by
    have h := UniformLaxSolverFP.run_exact (encodeProgram (BranchInstance.program a))
    rw [hsolve] at h
    exact h
  have hsize : N * N ≤ BranchInstance.variableCount N + 1 := by
    change N * N ≤ stateDimension N + N * N + 1
    omega
  have hprimal (j : Fin (BranchInstance.variableCount N + 1)) : 0 ≤ p j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [p]
    · simpa only [p, Fin.lastCases_castSucc] using hu i
  have hw := AggregateWords.answer_exact hn hm v hsize p dual hprimal
  let z (i g : Fin N) : ℚ := p (⟨(finProdFinEquiv (i,g)).val,
    (finProdFinEquiv (i,g)).isLt.trans_le hsize⟩ : Fin (BranchInstance.variableCount N + 1))
  have hz : z = clonedAllocation u := by
    funext i g
    have he : (⟨(finProdFinEquiv (i,g)).val,
        (finProdFinEquiv (i,g)).isLt.trans_le hsize⟩ : Fin (BranchInstance.variableCount N + 1)) =
        (BranchInstance.forState (.inl (i,g))).castSucc := by
      apply Fin.ext
      simp [BranchInstance.forState, stateCode]
    simp only [z, he, p, Fin.lastCases_castSucc, clonedAllocation]
  refine ⟨aggregate (clonedAllocation u), ?_, hgood⟩
  have hspell : AggregateWords.answer (pair (rationalInstanceBits v)
      (block (encodeCertificate (.optimal p dual)))) = rationalInstanceBits (aggregate z) := hw
  rw [recoverAtVertex, Function.comp_apply, pairFst_pair, hword, hwrite a, hrun, hspell, hz]

noncomputable def actualGridOracleOf
    (hwrite : ∀ {N : ℕ} (a : PacketData N),
      BranchWords.programWord a.word = block (encodeProgram (BranchInstance.program a))) : GridOracle := by
  refine ⟨GridWords.frame, GridWords.label, recoverAtVertex, GridWords.frame_fp, GridWords.physical.2,
    recoverAtVertex_fp, ?_⟩
  intro n m hn hm v
  obtain ⟨top, hlabel, hres⟩ := GridLabel.typed_labels hn hm v
  have hq : 0 < GridWords.meshSize (rationalInstanceBits v) := Nat.pow_pos (by decide)
  have hd : 0 < stateDimension (n*m) := by unfold stateDimension; positivity
  have hframe : GridWords.frame (rationalInstanceBits v) =
      KuhnMeshFrame.pack (rationalInstanceBits v) (stateDimension (n*m))
        (GridWords.meshSize (rationalInstanceBits v)) := by
    rw [GridWords.frame_exact, GridWords.dimension, CloneWords.squareSize_on_input hn hm v]
  have hread (p : Pt (stateDimension (n*m)) (GridWords.meshSize (rationalInstanceBits v))) :
      (GridWords.label (pair (rationalInstanceBits v) (block (List.ofFn p.1)))).length =
        (top.color p).val := by rw [hlabel, List.length_replicate]
  have hrecover (c : Cell (stateDimension (n*m)) (GridWords.meshSize (rationalInstanceBits v)))
      (hc : isPanchromatic top.color c.simplexVerts) :
      ∃ x : Fin n → Fin m → ℚ,
        recoverAtVertex (pair (rationalInstanceBits v) (block (List.ofFn (c.vertex 0).1))) =
          rationalInstanceBits x ∧ isSolution v x :=
    recoverAtVertex_correct_of hwrite hn hm v top c hc hres
  clear hlabel hres
  generalize hD : stateDimension (n*m) = D at top hframe hread hrecover hd
  cases D with
  | zero => exact (Nat.not_lt_zero _ hd).elim
  | succ d => exact ⟨d, _, top, hq, hframe, hread, hrecover⟩

end FairDivision.FE.MixedManna.DivisibleMembership
