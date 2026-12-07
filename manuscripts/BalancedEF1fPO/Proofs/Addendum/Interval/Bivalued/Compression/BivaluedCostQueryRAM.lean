import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedCostQuery
import OAI.Optimization.LinearProgramming.RAM.Code

/-! A finite scalar/address RAM block for the signed normalized row comparison. -/
set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedCostQueryRAM

open EF1FPO.V5RamSize OAI.Optimization.LinearProgramming RAM BivaluedCostQuery

def gapBlock (low high dst : ℕ) : Block :=
  .branch (.scalarLT low high) (.op (.sub dst high low)) (.op (.const dst 1))

def query : Block :=
  .seq (gapBlock 0 1 5) <| .seq (gapBlock 2 3 6) <|
  .seq (.op (.mul 7 4 5)) <| .seq (.op (.add 8 0 7)) <|
  .seq (.op (.mul 9 8 6)) (.op (.mul 10 2 5))

def safe (B : ℕ) (s : Memory ℚ) : Prop := ∀ j, ratBits (s.data j) ≤ B

def finalMemory (s : Memory ℚ) : Memory ℚ :=
  let x := s.data 0
  let y := s.data 2
  let d := effectiveGap x (s.data 1)
  let e := effectiveGap y (s.data 3)
  let t := s.data 4 * d
  let s₁ := s.putData 5 d
  let s₂ := s₁.putData 6 e
  let s₃ := s₂.putData 7 t
  let s₄ := s₃.putData 8 (x + t)
  let s₅ := s₄.putData 9 (left x (s.data 1) y (s.data 3) (s.data 4))
  s₅.putData 10 (right x (s.data 1) y)

private theorem safe_write {B : ℕ} {s : Memory ℚ} (hs : safe B s)
    (j : ℕ) {q : ℚ} (hq : ratBits q ≤ B) : safe B (s.putData j q) := by
  intro l
  by_cases e : l = j
  · simpa [e, Memory.putData] using hq
  · simpa [Memory.putData, Function.update_of_ne e] using hs l

private theorem mul_step {B : ℕ} {s : Memory ℚ} (hs : safe B s) (a b dst : ℕ)
    {q : ℚ} (e : s.data a * s.data b = q) (hq : ratBits q ≤ B) :
    Block.Eval (safe B) (.op (.mul dst a b)) s 1 (s.putData dst q) := by
  subst q
  exact .op hs (safe_write hs dst hq) (fun _ => rfl)

private theorem add_step {B : ℕ} {s : Memory ℚ} (hs : safe B s) (a b dst : ℕ)
    {q : ℚ} (e : s.data a + s.data b = q) (hq : ratBits q ≤ B) :
    Block.Eval (safe B) (.op (.add dst a b)) s 1 (s.putData dst q) := by
  subst q
  exact .op hs (safe_write hs dst hq) (fun _ => rfl)

private theorem gap_step {B : ℕ} {s : Memory ℚ} (hs : safe B s) (low high dst : ℕ)
    {q : ℚ} (e : effectiveGap (s.data low) (s.data high) = q) (hq : ratBits q ≤ B) :
    ∃ steps ≤ 3, Block.Eval (safe B) (gapBlock low high dst) s steps (s.putData dst q) := by
  subst q
  have hsafe := safe_write hs dst hq
  by_cases e : s.data low < s.data high
  · refine ⟨3, le_rfl, .branchTrue (by simp [Cond.test, e]) (.op hs hsafe ?_)⟩
    intro pc
    simp [effectiveGap, e, RAM.execInstr, State.putData, Memory.atPC, Memory.putData]
  · refine ⟨2, by decide, .branchFalse (by simp [Cond.test, e]) (.op hs hsafe ?_)⟩
    intro pc
    simp [effectiveGap, e, RAM.execInstr, State.putData, Memory.atPC, Memory.putData]

theorem execution {H : ℕ} (s : Memory ℚ) (hs : safe (3 + 16*(H+1)) s)
    (hraw : ∀ j < 5, Height H (s.data j)) :
    ∃ steps ≤ 10, Block.Eval (safe (3 + 16*(H+1))) query s steps (finalMemory s) := by
  let x := s.data 0
  let X := s.data 1
  let y := s.data 2
  let Y := s.data 3
  let k := s.data 4
  let d := effectiveGap x X
  let e := effectiveGap y Y
  let u := k * d
  let v := x + u
  let l := left x X y Y k
  let r := right x X y
  have hh := heights (hraw 0 (by decide)) (hraw 1 (by decide))
    (hraw 2 (by decide)) (hraw 3 (by decide)) (hraw 4 (by decide))
  rcases hh with ⟨hd, he, hu, hv, hl, hr⟩
  have bits {a : ℚ} (ha : Height (8*(H+1)) a) : ratBits a ≤ 3 + 16*(H+1) :=
    ha.ratBits.trans (by omega)
  let s₁ := s.putData 5 d
  let s₂ := s₁.putData 6 e
  let s₃ := s₂.putData 7 u
  let s₄ := s₃.putData 8 v
  let s₅ := s₄.putData 9 l
  obtain ⟨k₁, h₁, run₁⟩ := gap_step hs 0 1 5 (q := d) rfl (bits hd)
  have h₁safe : safe _ s₁ := run₁.safe_end
  obtain ⟨k₂, h₂, run₂⟩ := gap_step h₁safe 2 3 6 (q := e)
    (by simp [s₁, Memory.putData, Function.update, e, y, Y]) (bits he)
  have h₂safe : safe _ s₂ := run₂.safe_end
  have run₃ := mul_step h₂safe 4 5 7 (q := u)
    (by simp [s₂, s₁, Memory.putData, Function.update, u, k]) (bits hu)
  have h₃safe : safe _ s₃ := run₃.safe_end
  have run₄ := add_step h₃safe 0 7 8 (q := v)
    (by simp [s₃, s₂, s₁, Memory.putData, Function.update, v, x]) (bits hv)
  have h₄safe : safe _ s₄ := run₄.safe_end
  have run₅ := mul_step h₄safe 8 6 9 (q := l)
    (by simp [s₄, s₃, s₂, Memory.putData, Function.update, l, left, v, u, d, e]) (bits hl)
  have h₅safe : safe _ s₅ := run₅.safe_end
  have run₆ := mul_step h₅safe 2 5 10 (q := r)
    (by simp [s₅, s₄, s₃, s₂, s₁, Memory.putData, Function.update, r, right, d, y])
    (bits hr)
  exact ⟨_, by omega, run₁.seq (run₂.seq (run₃.seq (run₄.seq (run₅.seq run₆))))⟩

theorem results (s : Memory ℚ) :
    (finalMemory s).data 9 = left (s.data 0) (s.data 1) (s.data 2) (s.data 3) (s.data 4) ∧
    (finalMemory s).data 10 = right (s.data 0) (s.data 1) (s.data 2) ∧
    (finalMemory s).index = s.index ∧
    ∀ j, (j < 5 ∨ 10 < j) → (finalMemory s).data j = s.data j := by
  refine ⟨by simp [finalMemory, Memory.putData, Function.update], ?_, rfl, ?_⟩
  · simp [finalMemory, Memory.putData, Function.update]
  · intro j outside
    have h5 : j ≠ 5 := by omega
    have h6 : j ≠ 6 := by omega
    have h7 : j ≠ 7 := by omega
    have h8 : j ≠ 8 := by omega
    have h9 : j ≠ 9 := by omega
    have h10 : j ≠ 10 := by omega
    simp [finalMemory, Memory.putData, Function.update, h5, h6, h7, h8, h9, h10]

end FairDivision.FE.MixedManna.Interval.BivaluedCostQueryRAM
