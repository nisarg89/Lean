import Algorithms.Complexity.Kuhn.WordPrograms.KuhnVertexWords
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedFromTop

/-! Top-colour calls and bounded permutation reads for a native nested cell. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCellLabels
open FairDivision.Optimization Complexity RationalWordOpsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN

abbrev W := List Bool

def original (z : W) := pairFst (pairFst (pairFst z))

noncomputable def colour (label : W → W) (z : W) :=
  (label (pair (original z) (KuhnVertexWords.vertex z))).length

def cellWord {d q : ℕ} (source : W) (j : Fin d) (c : Cell (j.val + 1) q) :=
  pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList (some ⟨j,c⟩))

def dimension (z : W) := KuhnWordFieldSlices.dim (KuhnVertexPacket.install z)

def rootInput (z : W) := pair (KuhnVertexPacket.install (pairFst z)) (pairSnd z)

def root (z : W) := KuhnBoundedField.read (fun w => dimension (pairFst w))
  (KuhnCellColumns.permField ∘ rootInput) z

theorem colour_unary {label : W → W} (hf : label ∈ FP) : UnaryFn (colour label) := by
  have first := Cobham.fstBlock_mem_FP
  have source : original ∈ FP := mem_FP_comp (mem_FP_comp first first) first
  exact UnaryFn.length (mem_FP_comp (mem_FP_pair source KuhnVertexWords.vertex_fp) hf)

theorem dimension_unary : UnaryFn dimension := by
  have second := Cobham.sndBlock_mem_FP
  have size : UnaryFn KuhnWordFieldSlices.dim := UnaryFn.length (mem_FP_comp second second)
  exact size.comp KuhnVertexPacket.install_fp

theorem root_unary : UnaryFn root := by
  have first := Cobham.fstBlock_mem_FP
  have prep : rootInput ∈ FP := mem_FP_pair (mem_FP_comp first KuhnVertexPacket.install_fp)
    Cobham.sndBlock_mem_FP
  exact KuhnBoundedField.read_unary (dimension_unary.comp first)
    (mem_FP_comp prep KuhnCellColumns.fields_fp.2)

theorem colour_exact {d q : ℕ} (source : W) (top : SpernerColoring d q) (label : W → W)
    (reads : ∀ p : Pt d q, (label (pair source (block (List.ofFn p.1)))).length = (top.color p).val)
    (j : Fin d) (c : Cell (j.val + 1) q) (k : Fin (j.val + 2)) :
    colour label (child (cellWord source j c) k) =
      (((kuhnNestedColoringFromTop top).color j).color (c.vertex k)).val := by
  have src : original (child (cellWord source j c) k) = source := by
    simp only [original, child, cellWord, KuhnMeshFrame.pack, pairFst_pair]
  rw [colour, src, cellWord, KuhnVertexWords.exact_vertex, reads]
  exact (kuhnNestedColoringFromTop_color_val top j (c.vertex k)).symm

theorem dimension_exact {d q : ℕ} (source : W) (j : Fin d) (c : Cell (j.val + 1) q) :
    dimension (cellWord source j c) = j.val + 1 := by
  rw [dimension, cellWord, KuhnVertexPacket.installed]
  simp [KuhnCellColumns.state, KuhnWordFieldSlices.dim, KuhnWordFieldSlices.ctx]

theorem root_exact {d q : ℕ} (source : W) (j : Fin d) (c : Cell (j.val + 1) q) (i : Fin (j.val + 1)) :
    root (child (cellWord source j c) i) = (c.perm i).val := by
  have fits := (c.perm i).isLt.trans (Nat.lt_size_self (j.val + 1))
  apply KuhnBoundedField.exact_padded _ _ _ fits
  · simpa only [child, pairFst_pair, dimension_exact] using (c.perm i).isLt.le
  · have input : rootInput (child (cellWord source j c) i) =
        child (KuhnCellColumns.state source j c) i := by
      simp only [rootInput, child, pairFst_pair, pairSnd_pair, cellWord, KuhnVertexPacket.installed]
    simpa only [Function.comp_apply, input] using (KuhnCellColumns.fields_exact source j c).2 i

end FairDivision.FE.MixedManna.KuhnCellLabels
