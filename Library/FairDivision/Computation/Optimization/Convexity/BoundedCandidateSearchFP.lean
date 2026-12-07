import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! Search over indexed calls on the provided physical unary budget and return a successful candidate. -/
set_option autoImplicit false
namespace FairDivision.Optimization.BoundedCandidateSearchFP
open Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP
abbrev W := List Bool
def index (N : W → ℕ) (ok : W → Prop) [DecidablePred ok] (z : W) :=
  (List.range (N z)).findIdx fun i => decide (ok (child z i))
def output (N : W → ℕ) (ok : W → Prop) [DecidablePred ok] (read : W → W) (z : W) :=
  read (child z (index N ok z))
theorem output_fp {N : W → ℕ} {ok : W → Prop} [DecidablePred ok] {read : W → W}
    (hn : UnaryFn N) (hp : FPPred ok) (hr : read∈FP) : output N ok read∈FP := by
  have hi : UnaryFn (index N ok) := hn.find hp
  exact mem_FP_comp (Cobham.pairFn_mem_FP id_mem_FP hi.mem_FP) hr
theorem correct (N : W → ℕ) (ok : W → Prop) [DecidablePred ok] (read : W → W) (good : W → Prop) (z : W)
    (complete : ∃ i<N z,ok (child z i)) (sound : ∀i<N z,ok (child z i) → good (read (child z i))) :
    good (output N ok read z) := by
  let isOk (i : ℕ) := decide (ok (child z i))
  have h : ∃ i ∈ List.range (N z), isOk i := by
    obtain ⟨i,hi,ho⟩ := complete
    exact ⟨i,List.mem_range.mpr hi,by simpa [isOk] using ho⟩
  have i := List.findIdx_lt_length_of_exists h
  have hi : index N ok z < N z := by simpa only [List.length_range,index,isOk] using i
  apply sound _ hi
  simpa [isOk,index] using (List.findIdx_getElem (w := i))
end FairDivision.Optimization.BoundedCandidateSearchFP
