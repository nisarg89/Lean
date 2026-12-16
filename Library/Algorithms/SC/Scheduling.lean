import Algorithms.SC.Bit

/-! Unrelated-machine schedules. A missing entry forbids the assignment. -/
noncomputable section
namespace SantaClaus

structure ScheduleInput where
  m : ℕ
  jobs : ℕ
  duration : Fin jobs → Fin m → Option ℚ
  nonneg : ∀ j i p, duration j i = some p → 0 ≤ p
  available : ∀ j, ∃ i p, duration j i = some p

abbrev Schedule (x : ScheduleInput) := Fin x.jobs → Fin x.m

def eligible (x : ScheduleInput) (s : Schedule x) : Prop :=
  ∀ j, (x.duration j (s j)).isSome = true

def load (x : ScheduleInput) (s : Schedule x) (i : Fin x.m) : ℚ :=
  ∑ j : Fin x.jobs, if s j = i then (x.duration j i).getD 0 else 0

def makespan (x : ScheduleInput) (s : Schedule x) : ℚ :=
  (insert 0 (Finset.univ.image (load x s))).max' (by simp)

/-- Two distinct finite times globally, with at most three choices per job. -/
def twoTimes (x : ScheduleInput) : Prop :=
  (∃ a b : ℚ, a ≠ b ∧ (∃ i j, x.duration j i = some a) ∧
    (∃ i j, x.duration j i = some b) ∧ ∀ j i p, x.duration j i = some p → p = a ∨ p = b) ∧
  ∀ j, (Finset.univ.filter fun i => (x.duration j i).isSome).card ≤ 3

def schedBits (x : ScheduleInput) : Word :=
  pack [natBits x.m, natBits x.jobs, tab fun j => tab fun i =>
    match x.duration j i with
    | none => [false]
    | some p => true :: ratBits p]

def schedOut (x : ScheduleInput) (s : Schedule x) : Word := tab fun j => natBits (s j).val

/-- Bounding cost against every eligible schedule avoids a separate optimum convention. -/
def SchedApprox (domain : ScheduleInput → Prop) (factor : ℝ) : Prop :=
  Poly (fun x : {x // domain x} => schedBits x.val) fun x w =>
    ∃ s : Schedule x.val, w = schedOut x.val s ∧ eligible x.val s ∧
      ∀ t : Schedule x.val, eligible x.val t →
        (makespan x.val s : ℝ) ≤ factor * makespan x.val t

end SantaClaus
