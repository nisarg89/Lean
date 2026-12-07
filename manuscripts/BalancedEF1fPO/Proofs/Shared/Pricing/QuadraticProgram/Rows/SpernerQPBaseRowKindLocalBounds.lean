import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindBounds
import Mathlib.Tactic

/-!
# Finite local indices in all eight literal FE QP row families

The first family has a row-major dual index; the next two and final
three have an agent-local index; the two price families have a
good-local index.  Empty families are resolved by the finite row
bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPBaseRowKindLocalBounds

open FairDivision.FE
open SpernerQPBaseRowKindRAM

theorem local_bounds (n m : ℕ)
    (r : Fin (spernerQPRowCount n m)) :
    (baseKind n m r.val = 0 → baseLocal n m r.val < n * m) ∧
    (baseKind n m r.val = 1 → baseLocal n m r.val < n) ∧
    (baseKind n m r.val = 2 → baseLocal n m r.val < n) ∧
    (baseKind n m r.val = 3 → baseLocal n m r.val < m) ∧
    (baseKind n m r.val = 4 → baseLocal n m r.val < m) ∧
    (baseKind n m r.val = 5 → baseLocal n m r.val < n) ∧
    (baseKind n m r.val = 6 → baseLocal n m r.val < n) ∧
    (baseKind n m r.val = 7 → baseLocal n m r.val < n) := by
  have hr := r.isLt
  dsimp only [spernerQPRowCount] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk
    have h := (kind_zero_iff n m r.val).mp hk
    unfold baseLocal e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega
  · intro hk
    have h := (kind_one_iff n m r.val).mp hk
    unfold baseLocal e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega
  · intro hk
    have h := (kind_two_iff n m r.val).mp hk
    unfold baseLocal e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega
  · intro hk
    have h := (kind_three_iff n m r.val).mp hk
    unfold baseLocal e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega
  · intro hk
    have h := (kind_four_iff n m r.val).mp hk
    unfold baseLocal e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega
  · intro hk
    have h := (kind_five_iff n m r.val).mp hk
    unfold baseLocal e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega
  · intro hk
    have h := (kind_six_iff n m r.val).mp hk
    unfold baseLocal e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega
  · intro hk
    have h := (kind_seven_iff n m r.val r.isLt).mp hk
    unfold baseLocal e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

end FairDivision.FE.SpernerQPBaseRowKindLocalBounds
