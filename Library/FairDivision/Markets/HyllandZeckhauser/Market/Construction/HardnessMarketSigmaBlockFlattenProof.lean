import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorGlobalBlockOrder

/-!
# Finite-sigma ordinals enumerate blocks consecutively

This source proof supplies the generic `SigmaBlockFlatten` premise used by
the two market descriptor order bridges.  The induction splits the final
vertex from the earlier prefix; `finSigmaFinEquiv_apply` proves that the
finite-sigma ordinal places precisely those two pieces at their expected
prefix offsets.  Source staged under the no-build instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketDescriptorOrdinalList

private theorem sigma_castSucc_index {n : ℕ}
    (d : Fin (n + 1) → ℕ)
    (p : Σ v : Fin n, Fin (d (Fin.castSucc v))) :
    (finSigmaFinEquiv (n := d)
      ⟨Fin.castSucc p.1, p.2⟩) =
    Fin.cast (Fin.sum_univ_castSucc d).symm
      (Fin.castAdd (d (Fin.last n))
        (finSigmaFinEquiv
          (n := fun v : Fin n => d (Fin.castSucc v)) p)) := by
  apply Fin.ext
  simp only [finSigmaFinEquiv_apply, Fin.val_cast,
    Fin.val_castAdd, Fin.val_castSucc]
  rfl

private theorem sigma_last_index {n : ℕ}
    (d : Fin (n + 1) → ℕ)
    (j : Fin (d (Fin.last n))) :
    (finSigmaFinEquiv (n := d) ⟨Fin.last n, j⟩) =
    Fin.cast (Fin.sum_univ_castSucc d).symm
      (Fin.natAdd
        (∑ v : Fin n, d (Fin.castSucc v)) j) := by
  apply Fin.ext
  simp only [finSigmaFinEquiv_apply, Fin.val_cast,
    Fin.val_natAdd, Fin.val_last]
  rfl

private theorem sigma_symm_castAdd {n : ℕ}
    (d : Fin (n + 1) → ℕ)
    (i : Fin (∑ v : Fin n, d (Fin.castSucc v))) :
    (finSigmaFinEquiv (n := d)).symm
      (Fin.cast (Fin.sum_univ_castSucc d).symm
        (Fin.castAdd (d (Fin.last n)) i)) =
    ⟨Fin.castSucc
      ((finSigmaFinEquiv
        (n := fun v : Fin n => d (Fin.castSucc v))).symm i).1,
      ((finSigmaFinEquiv
        (n := fun v : Fin n => d (Fin.castSucc v))).symm i).2⟩ := by
  let p := (finSigmaFinEquiv
    (n := fun v : Fin n => d (Fin.castSucc v))).symm i
  have hp :
      (finSigmaFinEquiv (n := d)) ⟨Fin.castSucc p.1, p.2⟩ =
        Fin.cast (Fin.sum_univ_castSucc d).symm
          (Fin.castAdd (d (Fin.last n)) i) := by
    simpa [p] using sigma_castSucc_index d p
  rw [← hp, Equiv.symm_apply_apply]

private theorem sigma_symm_natAdd {n : ℕ}
    (d : Fin (n + 1) → ℕ)
    (j : Fin (d (Fin.last n))) :
    (finSigmaFinEquiv (n := d)).symm
      (Fin.cast (Fin.sum_univ_castSucc d).symm
        (Fin.natAdd
          (∑ v : Fin n, d (Fin.castSucc v)) j)) =
      ⟨Fin.last n, j⟩ := by
  rw [← sigma_last_index d j,
    Equiv.symm_apply_apply]

/-- Mathlib's `finSigmaFinEquiv` has the exact vertex-major block order.
This supplies the one generic premise of the FE descriptor bridges. -/
theorem sigmaBlockFlatten (n : ℕ) : SigmaBlockFlatten n := by
  induction n with
  | zero =>
      intro α d f
      simp [SigmaBlockFlatten]
  | succ n ih =>
      intro α d f
      let d0 : Fin n → ℕ := fun v => d (Fin.castSucc v)
      let f0 : (Σ v : Fin n, Fin (d0 v)) → α :=
        fun p => f ⟨Fin.castSucc p.1, p.2⟩
      have hcount :
          (∑ v : Fin (n + 1), d v) =
            (∑ v : Fin n, d0 v) + d (Fin.last n) :=
        Fin.sum_univ_castSucc d
      have hsplit :
          List.ofFn (fun i : Fin
              ((∑ v : Fin n, d0 v) + d (Fin.last n)) =>
            f ((finSigmaFinEquiv (n := d)).symm
              (Fin.cast hcount.symm i))) =
          List.ofFn (Fin.append
            (fun i : Fin (∑ v : Fin n, d0 v) =>
              f0 ((finSigmaFinEquiv (n := d0)).symm i))
            (fun j : Fin (d (Fin.last n)) =>
              f ⟨Fin.last n, j⟩)) := by
        congr 1
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]
          exact congrArg f (sigma_symm_castAdd d j)
        · rw [Fin.append_right]
          exact congrArg f (sigma_symm_natAdd d j)
      have hprefix := ih α d0 f0
      calc
        List.ofFn (fun i : Fin (∑ v : Fin (n + 1), d v) =>
            f ((finSigmaFinEquiv (n := d)).symm i))
            = List.ofFn (fun i : Fin
                ((∑ v : Fin n, d0 v) + d (Fin.last n)) =>
                f ((finSigmaFinEquiv (n := d)).symm
                  (Fin.cast hcount.symm i))) := by
                  simpa using (List.ofFn_congr hcount
                    (fun i : Fin (∑ v : Fin (n + 1), d v) =>
                      f ((finSigmaFinEquiv (n := d)).symm i)))
        _ = List.ofFn (fun i : Fin (∑ v : Fin n, d0 v) =>
              f0 ((finSigmaFinEquiv (n := d0)).symm i)) ++
              List.ofFn (fun j : Fin (d (Fin.last n)) =>
                f ⟨Fin.last n, j⟩) := by
                rw [hsplit, List.ofFn_fin_append]
        _ = (List.finRange n).flatMap
              (fun v => List.ofFn (fun j : Fin (d0 v) =>
                f0 ⟨v, j⟩)) ++
              List.ofFn (fun j : Fin (d (Fin.last n)) =>
                f ⟨Fin.last n, j⟩) := by rw [hprefix]
        _ = (List.finRange (n + 1)).flatMap
              (fun v => List.ofFn (fun j : Fin (d v) =>
                f ⟨v, j⟩)) := by
              rw [List.finRange_succ_last,
                List.flatMap_append, List.flatMap_map,
                List.flatMap_singleton]

end MarketDescriptorOrdinalList
end FairDivision.FE.Hardness
