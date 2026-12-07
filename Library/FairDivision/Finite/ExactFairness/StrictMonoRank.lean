import Mathlib.Data.Finset.Sort

/-!
# Rank lower bound for increasing maps of finite ordinals
-/

set_option autoImplicit false

namespace FairDivision

/-- The `j`th entry of a strictly increasing map into `Fin N`
has index at least `j`. -/
theorem fin_strictMono_rank_le {c N : ℕ} (f : Fin c → Fin N)
    (hf : StrictMono f) (j : Fin c) : j.val ≤ (f j).val := by
  cases c with
  | zero => exact Fin.elim0 j
  | succ c =>
      induction j using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
          have hlt : f j.castSucc < f (Fin.succ j) :=
            hf (Fin.castSucc_lt_succ)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)

end FairDivision
