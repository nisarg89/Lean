import EF1FPO.StronglyPolynomial.Localize
import EF1FPO.StronglyPolynomial.Parametric

set_option autoImplicit false

namespace EF1FPO.V5Localize

theorem recover_adaptive {I : Instance} {cap : I.Weights} (f : Factors I)
    (hp : PrivateCap I cap) (i : I.Agent) (tree : V5Parametric.Tree)
    (agrees : ∀ t : ℝ, 0 < t → (tree.evalReal t = true ↔ Decision f i t)) :
    ∃ r : ℚ, tree.search = some r ∧ 0 < (r : ℝ) ∧
      (∀ t : ℝ, 0 < t → (Decision f i t ↔ t ≤ (r : ℝ))) ∧
      (r, true) ∈ (tree.run tree.eval).probes ∧
      ∀ s : ℚ, (s, true) ∈ (tree.run tree.eval).probes → s ≤ r := by
  obtain ⟨T, hT, hclosed⟩ := exists_endpoint f hp i
  obtain ⟨r, hr, he, hprobe, hmax⟩ := V5Parametric.exactEndpoint tree T hT
    (fun t ht => (agrees t ht).trans (hclosed t ht))
  exact ⟨r, hr, he.symm ▸ hT, fun t ht => by simpa only [he] using hclosed t ht, hprobe, hmax⟩

end EF1FPO.V5Localize
