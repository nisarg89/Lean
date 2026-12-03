import EF1FPO.Binary.Certificate
import EF1FPO.StronglyPolynomial.Pareto
import EF1FPO.FixedAgents.Certificate
import EF1FPO.Chores.NonuniqueKKM

/-! Verification entry point for fair and efficient allocation of indivisible goods.

* Theorem 1 (`EF1FPO.ef1_fpo_polynomial`) computes a complete EF1 and fPO allocation
  in polynomial binary time.
* Theorem 2 (`EF1FPO.ef1_po_strongly_polynomial`) computes a complete EF1 and PO
  allocation in strongly polynomial time.
* Theorem 3 (`EF1FPO.ef1_fpo_strongly_polynomial`) computes a complete EF1 and fPO
  allocation in strongly polynomial time.
* Theorem 4 (`EF1FPO.ef1_fpo_fixed_agents`) computes a complete EF1 and fPO allocation
  in \(O(m\log^{n-1}(m+1))\) arithmetic operations for fixed \(n\).
  `EF1FPO.FixedAgents.fixedAgentsCode_certified` certifies the concrete program.
* Appendix C exhibits two distinct KKM points for chores, each supporting a unique
  allocation even though every positive weight vector gives an acyclic MBB graph.
  `EF1FPO.Chores.two_kkm_points` certifies the example,
  `EF1FPO.Chores.two_kkm_points_perturbation` certifies its stability under small
  perturbations, and `EF1FPO.Chores.two_kkm_points_shrunken` covers the shrunken simplex.

See the accompanying README for the source locations, build, and audit.
-/
