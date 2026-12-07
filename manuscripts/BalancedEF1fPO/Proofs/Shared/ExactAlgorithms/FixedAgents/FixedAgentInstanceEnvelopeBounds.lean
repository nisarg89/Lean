import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentUniformEnvelopeClosure

/-!
# Existential uniform envelope bounds on typed runtime inputs

This facade keeps three constants outside the entire typed input domain.
In particular, putting runtime n in that domain does not select a different
machine or an independently chosen polynomial degree for each n.
-/

set_option autoImplicit false

namespace FairDivision.FE.FixedAgentUniformWorkBounds

open Polynomial Lax759944Proofs.RamToTM

variable {α β : Type}

def HasInstanceBound (agents items length quantity : α → ℕ) : Prop :=
  ∃ C a d, ∀ x, quantity x ≤ envelope C a d (agents x) (items x) (length x)

namespace HasInstanceBound

variable {n m L f g : α → ℕ}

theorem const (n m L : α → ℕ) (K : ℕ) :
    HasInstanceBound n m L (fun _ => K) := by
  exact ⟨K,0,0,fun x => by simp [envelope]⟩

theorem input (n m L : α → ℕ) : HasInstanceBound n m L L := by
  refine ⟨1,0,1,?_⟩
  intro x
  simp only [envelope, zero_mul, pow_zero, one_mul, pow_one]
  omega

theorem agents (n m L : α → ℕ) : HasInstanceBound n m L n := by
  refine ⟨1,0,1,?_⟩
  intro x
  simp only [envelope, zero_mul, pow_zero, one_mul, pow_one]
  omega

theorem items (n m L : α → ℕ) : HasInstanceBound n m L m := by
  refine ⟨1,0,1,?_⟩
  intro x
  simp only [envelope, zero_mul, pow_zero, one_mul, pow_one]
  omega

theorem of_threeVariable {r : ℕ → ℕ → ℕ → ℕ}
    (hr : HasLinearAgentBound r) (hn : ∀ x, 0 < n x) :
    HasInstanceBound n m L (fun x => r (n x) (m x) (L x)) := by
  obtain ⟨C,a,d,h⟩ := hr
  exact ⟨C,a,d,fun x => h (n x) (m x) (L x) (hn x)⟩

theorem mono (hg : HasInstanceBound n m L g) (h : ∀ x, f x ≤ g x) :
    HasInstanceBound n m L f := by
  obtain ⟨C,a,d,hg⟩ := hg
  exact ⟨C,a,d,fun x => (h x).trans (hg x)⟩

theorem add (hf : HasInstanceBound n m L f) (hg : HasInstanceBound n m L g) :
    HasInstanceBound n m L (fun x => f x + g x) := by
  obtain ⟨C,a,d,hf⟩ := hf
  obtain ⟨D,b,e,hg⟩ := hg
  exact ⟨C+D,max a b,max d e,fun x =>
    (Nat.add_le_add (hf x) (hg x)).trans
      (envelope_add_le C a d D b e (n x) (m x) (L x))⟩

theorem mul (hf : HasInstanceBound n m L f) (hg : HasInstanceBound n m L g) :
    HasInstanceBound n m L (fun x => f x * g x) := by
  obtain ⟨C,a,d,hf⟩ := hf
  obtain ⟨D,b,e,hg⟩ := hg
  refine ⟨C*D,a+b,d+e,?_⟩
  intro x
  rw [← envelope_mul]
  exact Nat.mul_le_mul (hf x) (hg x)

theorem polynomial (hf : HasInstanceBound n m L f) (p : Polynomial ℕ) :
    HasInstanceBound n m L (fun x => p.eval (f x)) := by
  obtain ⟨C,a,d,hf⟩ := hf
  refine ⟨polyCoeffSum p*(C+1)^p.natDegree,a*p.natDegree,d*p.natDegree,?_⟩
  intro x
  exact (polynomial_eval_mono p (hf x)).trans
    (polynomial_eval_envelope_le p C a d (n x) (m x) (L x))

theorem reindex (hf : HasInstanceBound n m L f) (r : β → α) :
    HasInstanceBound (n ∘ r) (m ∘ r) (L ∘ r) (f ∘ r) := by
  obtain ⟨C,a,d,hf⟩ := hf
  exact ⟨C,a,d,fun x => hf (r x)⟩

/-- A fixed polynomial increase in an original input length is harmless.
The substituted polynomial and its degree are selected before dimensions. -/
theorem polynomial_input {r : α → ℕ} (hf : HasInstanceBound n m r f)
    (p : Polynomial ℕ) (hr : ∀ x, r x ≤ p.eval (L x)) :
    HasInstanceBound n m L f := by
  obtain ⟨C,a,d,hf⟩ := hf
  refine ⟨C*(polyCoeffSum p+1)^d,a,(p.natDegree+1)*d,?_⟩
  intro x
  have hRx:=hr x
  apply (hf x).trans
  apply le_trans _ (envelope_polynomial_input_le p C a d (n x) (m x) (L x))
  unfold envelope
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega :
    n x+m x+r x+1 ≤ n x+m x+p.eval (L x)+1) d)

/-- A branch is analyzed on its actual typed subdomain. Both fixed sets of
constants are chosen before the common input, so either selected clock has
one common existential envelope. -/
theorem dite {P : α → Prop} [DecidablePred P]
    {yes : {x // P x} → ℕ} {no : {x // ¬ P x} → ℕ}
    (hy : HasInstanceBound (fun x => n x.1) (fun x => m x.1) (fun x => L x.1) yes)
    (hn : HasInstanceBound (fun x => n x.1) (fun x => m x.1) (fun x => L x.1) no) :
    HasInstanceBound n m L (fun x => if h:P x then yes ⟨x,h⟩ else no ⟨x,h⟩) := by
  obtain ⟨C,a,d,hy⟩ := hy
  obtain ⟨D,b,e,hn⟩ := hn
  refine ⟨C+D,max a b,max d e,?_⟩
  intro x
  dsimp only
  by_cases h:P x
  · rw [dif_pos h]
    exact (hy ⟨x,h⟩).trans (envelope_mono (by omega)
      (Nat.le_max_left a b) (Nat.le_max_left d e) (n x) (m x) (L x))
  · rw [dif_neg h]
    exact (hn ⟨x,h⟩).trans (envelope_mono (by omega)
      (Nat.le_max_right a b) (Nat.le_max_right d e) (n x) (m x) (L x))

/-- A later stage may read an expanded retained record whose size already
has a linear-agent envelope. Its own original-input degree is an absolute
constant, so this substitution adds linear-agent exponents, rather than
multiplying two dimension-dependent exponents. -/
theorem change_length {r : α → ℕ} (hf : HasInstanceBound n m r f)
    (hr : HasInstanceBound n m L r) : HasInstanceBound n m L f := by
  obtain ⟨C,a,d,hf⟩ := hf
  have hSum := (((HasInstanceBound.agents n m L).add
    (HasInstanceBound.items n m L)).add hr).add (HasInstanceBound.const n m L 1)
  have hPower := hSum.polynomial (X^d)
  have hBase : HasInstanceBound n m L
      (fun x => C * (base (n x) (m x))^(a*(n x+1))) := by
    exact ⟨C,a,0,fun x => by simp [envelope]⟩
  apply (hBase.mul hPower).mono
  intro x
  simpa only [envelope, eval_pow, eval_X, Nat.add_assoc] using hf x

end HasInstanceBound

end FairDivision.FE.FixedAgentUniformWorkBounds
