import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnOutgoingUpwardSound

/-!
# Source representation of a computable downward candidate

A successful downward candidate supplies a predecessor face index and a lower
cell whose canonical lift is the original upper source. This discharges the
dependent index/cast bridge before applying the graph's downward constructor.

-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The optional downward candidate carries the exact canonical-lift source
representation required by the directed graph. -/
theorem kuhnDownwardCandidate?_source_rep {n q : ℕ}
    (j : Fin n) (c : Cell (j.val + 1) q)
    (t : KuhnRecursiveState n q)
    (h : kuhnDownwardCandidate? j c = some t) :
    ∃ (k : Fin n) (hk : k.val + 1 < n)
      (lower : Cell (k.val + 1) q),
      t = some ⟨k, lower⟩ ∧
      (some ⟨j, c⟩ : KuhnRecursiveState n q) =
        some ⟨⟨k.val + 1, hk⟩, kuhnFaceLiftCell lower⟩ := by
  rcases j with ⟨j, hj⟩
  cases j with
  | zero =>
      simp [kuhnDownwardCandidate?] at h
  | succ d =>
      let k : Fin n := ⟨d, by omega⟩
      have hdim : (d + 1) + 1 = k.val + 2 := by
        dsimp [k]
      let upper : Cell (k.val + 2) q :=
        cast (congrArg (fun x => Cell x q) hdim) c
      have hmap : (kuhnFaceDrop? upper).map
          (fun lower => (some ⟨k, lower⟩ : KuhnRecursiveState n q)) = some t := by
        simpa [kuhnDownwardCandidate?, k, hdim, upper] using h
      cases hdrop : kuhnFaceDrop? upper with
      | none => simp [hdrop] at hmap
      | some lower =>
          have ht : t = some ⟨k, lower⟩ := by
            simpa [hdrop] using hmap.symm
          have hlift := kuhnFaceDrop?_some_lift upper lower hdrop
          have hk : k.val + 1 < n := by
            dsimp [k]
            omega
          refine ⟨k, hk, lower, ht, ?_⟩
          have hjk : (⟨d + 1, hj⟩ : Fin n) = ⟨k.val + 1, hk⟩ := by
            apply Fin.ext
            dsimp [k]
          cases hjk
          have hc : c = kuhnFaceLiftCell lower := by
            simpa [upper, k] using hlift.symm
          cases hc
          rfl

end FairDivision.FE
