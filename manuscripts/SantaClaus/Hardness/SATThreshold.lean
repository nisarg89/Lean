import SantaClaus.Hardness.SATInputCost

/-! Substitute one of two constant formulas below a fixed threshold. The
test of a small input is the same finite truth-table search used for SAT
scan trials. Both output formulas have size at least the threshold. -/
noncomputable section
namespace SantaClaus.SATThreshold
open SATInputCost Complexity
open scoped Classical

def normal (N : ℕ) (s : SATInput) : SATInput :=
  if satSize s < N then
    if satYes s then .cnf N [] else .cnf N [[]]
  else s

def fixInput (N : ℕ) (w : Word) :=
  if read w < N then
    if Exhaustive.found (searchInput (frameBody w) (2^N)) then padded (.cnf N [])
    else padded (.cnf N [[]])
  else w

variable {N : ℕ} {s : SATInput} {T : Scale SATInput}


-- uses:
theorem large (N : ℕ) (s : SATInput) : N ≤ satSize (normal N s) := by
  unfold normal
  split
  · split <;> simp [satSize]
  · omega

-- uses:
theorem answer (N : ℕ) (s : SATInput) : satYes (normal N s) ↔ satYes s := by
  unfold normal
  split
  · split
    · rename_i h
      exact iff_of_true ⟨fun _ => false,by simp⟩ h
    · rename_i h
      exact iff_of_false (by simp [satYes]) h
  · rfl

-- uses:
theorem cost {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (N : ℕ) (s : SATInput) :
    f (satSize (normal N s)) ≤ 1 + f N + f (N+1) + f (satSize s) := by
  have h₀ := hf N
  have h₁ := hf (N+1)
  have h₂ := hf (satSize s)
  unfold normal
  split
  · split
    · rw [show satSize (.cnf N []) = N by simp [satSize]]
      linarith
    · rw [show satSize (.cnf N [[]]) = N+1 by simp [satSize]]
      linarith
  · linarith

-- uses: SATInputCost.read_fp Exhaustive.found_fp frameBody_fp
theorem fix_fp (N : ℕ) : fixInput N ∈ FP := by
  have h₁ := FPPred.lt read_fp (UnaryFn.const N)
  have h₂ : (fun w => searchInput (frameBody w) (2^N)) ∈ FP :=
    Cobham.appendFn_mem_FP (constFn_mem_FP _) (Cobham.appendFn_mem_FP
      (constFn_mem_FP [false]) frameBody_fp)
  exact h₁.ite_mem_FP ((Exhaustive.found_fp.comp h₂).ite_mem_FP
    (constFn_mem_FP _) (constFn_mem_FP _)) id_mem_FP

-- uses: SATInputCost.read_eq frame_split Exhaustive.found_spec
theorem fix_eq (N : ℕ) (s : SATInput) : fixInput N (padded s) = padded (normal N s) := by
  rw [fixInput,read_eq,normal]
  split
  · rename_i h
    have he : frameBody (padded s) = satBits s := (frame_split _ _).1
    have hy : satSize s < Nat.log 2 (2^N) := by rwa [Nat.log_pow (by decide : 1 < 2)]
    simp only [he,Exhaustive.found_spec s hy]
    split <;> rfl
  · rfl

-- uses: SATInputCost.prepare Scale.Call.map fix_fp fix_eq
theorem prepare (N : ℕ) (hs : T.Small (fun s => satSize s)) :
    T.Call satBits (fun s => padded (normal N s)) := by
  exact (SATInputCost.prepare hs).map (fix_fp N) (fix_eq N)

end SantaClaus.SATThreshold
