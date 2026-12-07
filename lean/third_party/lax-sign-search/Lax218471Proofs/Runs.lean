import Mathlib.Computability.TuringMachine.Computable

namespace Lax218471Proofs

/-- A finite run, recording the exact number of successful transitions. -/
inductive Runs {α : Type} (step : α → Option α) : α → α → ℕ → Prop
  | refl (a) : Runs step a a 0
  | cons {a b c n} : step a = some b → Runs step b c n → Runs step a c (n + 1)

namespace Runs

variable {α : Type} {step : α → Option α}

theorem trans {a b c : α} {m n : ℕ}
    (h : Runs step a b m) (h' : Runs step b c n) : Runs step a c (m + n) := by
  induction h with
  | refl => simpa using h'
  | cons hab _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using cons hab (ih h')

theorem one {a b : α} (h : step a = some b) : Runs step a b 1 :=
  cons h (refl b)

theorem iterate {a b : α} {n : ℕ} (h : Runs step a b n) :
    (fun x => x.bind step)^[n] (some a) = some b := by
  induction h with
  | refl => rfl
  | cons hab _ ih => simpa [Function.iterate_succ_apply, hab] using ih

theorem iterate_none (n : ℕ) : (fun x => x.bind step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Function.iterate_succ_apply] using ih

theorem of_iterate {a b : α} {n : ℕ}
    (h : (fun x => x.bind step)^[n] (some a) = some b) : Runs step a b n := by
  induction n generalizing a with
  | zero => cases Option.some.inj h; exact .refl _
  | succ n ih =>
      rw [Function.iterate_succ_apply, Option.bind_some] at h
      cases hs : step a with
      | none =>
          rw [hs] at h
          simp [iterate_none] at h
      | some c => exact .cons hs (ih (by simpa [hs] using h))

end Runs
end Lax218471Proofs
