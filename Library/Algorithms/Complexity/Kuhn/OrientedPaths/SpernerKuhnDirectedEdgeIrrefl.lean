import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedRelation
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor

/-!
# Recursive Kuhn edges never self-loop

The total End-of-Line word pointers use self-loops to represent missing edges.
To interpret a raw circuit mismatch, a genuine directed edge must therefore
always change the state. This is a semantic lemma; it carries no FP runtime
claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A genuine recursive Kuhn edge has distinct source and target. -/
theorem KuhnNestedEdge.ne {n q : ℕ} {C : KuhnNestedColoring n q}
    {s t : KuhnRecursiveState n q} (h : KuhnNestedEdge C s t) : s ≠ t := by
  cases h with
  | lateral j c c' m _ hn =>
      intro heq
      have hcell : c = c' := by
        have hs := Option.some.inj heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
      exact (kuhnFacetNeighbor?_sound c c' m hn).1 hcell.symm
  | upward j hj c m _ _ =>
      intro heq
      have hs := Option.some.inj heq
      have hj' := (Sigma.mk.inj_iff.mp hs).1
      have hv := congrArg Fin.val hj'
      change j.val = j.val + 1 at hv
      omega
  | downward j hj c m _ _ =>
      intro heq
      have hs := Option.some.inj heq
      have hj' := (Sigma.mk.inj_iff.mp hs).1
      have hv := congrArg Fin.val hj'
      change j.val + 1 = j.val at hv
      omega
  | source hn hq =>
      simp

end FairDivision.FE
