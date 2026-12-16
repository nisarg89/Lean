import SantaClaus.Hardness.SparseController
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.CountDFS
import SantaClaus.Appendix.SamplerSize

/-! Both lists of a valid traversal fit in the polynomial storage bound. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity OAI.Algorithms.SubexponentialSAT
open SqrtLogSpace.DisjointReuse SparseDFSRefinement

-- uses: node_width packed_length_bound
theorem storage {v j : ℕ} (p : List (Node v)) (l : List (RawCNF v)) (hv : v ≤ j)
    (hp : ∀ a ∈ p, Valid 3 a.formula) (hl : ∀ F ∈ l, Valid 3 F)
    (hn : p.length + l.length ≤ j + 1) :
    (code (p.map fun a => asWords a.formula) (l.map asWords)).length ≤ space j := by
  let b := 128 * (j + 16*(2*j+1)^3 + 1)^2
  have one (F : RawCNF v) (h : Valid 3 F) : (formula.put (asWords F)).length ≤ b := by
    apply (node_width F h.clause_nodup h.width).trans
    unfold b
    gcongr
  have bound {α : Type} (a : α → RawCNF v) (xs : List α)
      (ha : ∀ x ∈ xs, Valid 3 (a x)) (hx : xs.length ≤ j+1) :
      ((many formula).put (xs.map fun x => asWords (a x))).length ≤ (j+1)*(2*b+1) := by
    let ys := (xs.map fun x => asWords (a x)).map formula.put
    have hy (w) (hw : w ∈ ys) : w.length ≤ b := by
      obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hG
      exact one _ (ha x hx)
    apply (packed_length_bound hy).trans
    exact Nat.mul_le_mul_right _ (by simpa only [ys,List.length_map] using hx)
  have hp' := bound Node.formula p hp (by omega)
  have hl' := bound id l hl (by omega)
  rw [code, pair_length]
  change 2 * ((many formula).put (p.map fun a => asWords a.formula)).length + 2 +
    ((many formula).put (l.map fun a => asWords (id a))).length ≤ 3*((j+1)*(2*b+1))+2
  omega

end SantaClaus.Sparse
