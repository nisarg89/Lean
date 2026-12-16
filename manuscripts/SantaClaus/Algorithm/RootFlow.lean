import SantaClaus.Algorithm.TerminalObjective
import Algorithms.SC.IntegralRounding

/-! Round the initial network while keeping the terminal estimator small.
The denominator D and the original integral coordinates are preserved. -/
noncomputable section
namespace SantaClaus

variable {V E B G : Type*} [DecidableEq V] [Fintype E]

def terminalEdges (N : UnitNetwork V E) : Finset E :=
  Finset.univ.filter (fun i => N.dst i = N.sink)

def rootFlowMark (N : UnitNetwork V E) (D : ℤ) (n h : ℕ) (b : Finset B) (g : Finset G)
    (c : E → ℝ) (a : B → E → DualNumber ℝ) (z : G → E → DualNumber ℝ) (x : E → ℤ) : ℝ :=
  initialMark n h (terminalEdges N) b g c a z (fun i => x i / (D : ℝ))

theorem rootFlowMark_concave (N : UnitNetwork V E) (D : ℤ) (net : V → ℤ)
    (n h : ℕ) (b : Finset B) (g : Finset G)
    (c : E → ℝ) (a : B → E → DualNumber ℝ) (z : G → E → DualNumber ℝ)
    (ha : ∀ k ∈ b, ∀ i ∈ terminalEdges N, 1 ≤ (a k i).fst ∧ 0 ≤ (a k i).snd)
    (hz : ∀ k ∈ g, ∀ i ∈ terminalEdges N, 1 ≤ (z k i).fst ∧ 0 ≤ (z k i).snd) :
    N.exchangeConcave D net (rootFlowMark N D n h b g c a z) := by
  intro x v hx hv l r hl hr _ _
  let p (i : E) : ℝ := x i / (D : ℝ)
  let δ (i : E) : ℝ := v i
  have hD : (0 : ℝ) < D := by exact_mod_cast hx.1
  have hp (i : E) (_ : i ∈ terminalEdges N) : 0 ≤ p i :=
    div_nonneg (by exact_mod_cast (hx.2.1 i).1) hD.le
  have hd : pairDirection (terminalEdges N) δ := by
    rcases hv with h₀|⟨i,j,hne,hi,hj,h₁,h₂,h₀⟩
    · exact Or.inl fun i hi => by simp [δ, h₀ i (Finset.mem_filter.mp hi).2]
    · refine Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩, j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩, hne,
        by simp [δ,h₁], by simp [δ,h₂], ?_⟩
      exact fun k hk hki hkj => by simp [δ,h₀ k (Finset.mem_filter.mp hk).2 hki hkj]
  have hl' : (0 : ℝ) < l / (D : ℝ) := by positivity
  have hr' : (0 : ℝ) < r / (D : ℝ) := by positivity
  have hm := (terminal_interpolation n h (terminalEdges N) b g c a z ha hz p δ hp hd
    hl'.le hr'.le).choose hl' hr'
  have he (t : ℤ) :
      (fun i => slide x v t i / (D : ℝ)) = fun i => p i + t / (D : ℝ) * δ i := by
    funext i
    unfold slide p δ
    push_cast
    ring
  unfold rootFlowMark
  rw [he, he, Int.cast_neg, neg_div]
  simpa only [zero_mul, add_zero] using hm

end SantaClaus
