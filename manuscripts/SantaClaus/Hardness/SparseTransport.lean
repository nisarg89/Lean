import SantaClaus.Hardness.SparseBranch
import SantaClaus.Hardness.SparseEncoding
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.CountDFS

/-! The word selector returns the exact finite-variable children in the
order required by the disjoint traversal. -/
noncomputable section
namespace SantaClaus.Sparse
open OAI.Algorithms.SubexponentialSAT
open SqrtLogSpace.DisjointReuse SparseDFSRefinement
open SparsePriorityProgram (RawPriority selectedRaw_map select_none_of_raw_failure)
open SparsePriorityProgram.Selector (rawCandidate_map rawPriority_of_map)
variable {v : ℕ}

-- uses: literal_negate
theorem units_words (H : List (SAT.Literal (Fin v))) :
    DisjointBranchProgram.negatedUnits opposite (H.map literalBits) =
      asWords (DisjointBranchProgram.negatedUnits SAT.Literal.negate H) := by
  simp only [DisjointBranchProgram.negatedUnits, asWords, List.map_reverse, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, literal_negate]

-- uses: split_spec literal_injective units_words
theorem split_typed (M : ℕ) (F : RawCNF v) (hm : 2 ≤ M) (hv : Valid 3 F) :
    (split M (asWords F) = [] ∧ SparsePriority.select (ExecCNF.formulaSet F) M = none) ∨
      ∃ c H, RawPriority 3 F M c H ∧
        split M (asWords F) = [asWords (childA F c H), asWords (childB F c H)] := by
  have hw : ∀ C ∈ asWords F, C.length ≤ 3 := by
    intro C hc
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hc
    simpa only [List.length_map] using hv.width D hd
  rcases split_spec M (asWords F) hw with ⟨he,hfail⟩ | ⟨c,W,hp,he⟩
  · left
    refine ⟨he,select_none_of_raw_failure 3 F M (by omega) hv.width hv.literal_nodup
      hv.clause_nodup ?_⟩
    intro c H hraw hpos hproper
    have hx := hfail c (H.map literalBits) (rawCandidate_map literalBits 3 F c H hraw)
      (by simpa only [List.length_map] using hpos)
      (by simpa only [List.length_map] using hproper)
    simpa only [asWords,selectedRaw_map literalBits literal_injective,List.length_map] using hx
  right
  obtain ⟨H,rfl,hp'⟩ := rawPriority_of_map literalBits literal_injective 3 F M c W hp
  refine ⟨c,H,hp',he.trans ?_⟩
  simp only [asWords, childA, childB, selectedRaw_map literalBits literal_injective,
    ExecCoreChildProgram.result_map literalBits literal_injective, DisjointBranchProgram.resultB,
    units_words, ← List.map_append, ExecPetalChildProgram.result_map literalBits literal_injective]

end SantaClaus.Sparse
