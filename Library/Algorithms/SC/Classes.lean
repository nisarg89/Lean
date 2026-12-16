import Algorithms.SC.Compose

/-! Effective parameterized complexity and the single-machine Clique time bound. -/
noncomputable section
namespace SantaClaus

structure CliqueInput where
  V : ℕ
  k : ℕ
  edge : Fin V → Fin V → Bool

/-- Read the strict upper triangle as an undirected simple graph. -/
def IsCliqueYes (G : CliqueInput) : Prop :=
  ∃ S : Finset (Fin G.V), S.card = G.k ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → G.edge i j = true

def cliqueBits (G : CliqueInput) : Word :=
  pack [natBits G.V, natBits G.k, tab fun i : Fin G.V => List.ofFn (G.edge i)]

def FPT {X : Type} (enc : X → Word) (param : X → ℕ) (yes : X → Prop) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (d : ℕ), Computable f ∧ ∀ x, ∃ b : Bool,
    Runs M (enc x) [b] ((f (param x) : ℝ) * ((enc x).length + 1 : ℝ) ^ d) ∧
      (yes x ↔ b = true)

/-- One machine returns a bit on every input. Outside the promise either bit is allowed. -/
def XP {X : Type} (enc : X → Word) (param : X → ℕ) (yes no : X → Prop) : Prop :=
  ∃ (M : Machine) (f d : ℕ → ℕ), Computable f ∧ Computable d ∧ ∀ x, ∃ b : Bool,
    Runs M (enc x) [b] ((f (param x) : ℝ) * ((enc x).length + 1 : ℝ) ^ d (param x)) ∧
      (yes x → b = true) ∧ (no x → b = false)

def ParamReduction {X Y : Type} (enc : X → Word) (param : X → ℕ) (yes : X → Prop)
    (dst : Y → Word) (key : Y → ℕ) (accept reject : Y → Prop) : Prop :=
  ∃ (M : Machine) (f h : ℕ → ℕ) (d : ℕ), Computable f ∧ Computable h ∧
    ∀ x, ∃ y, Runs M (enc x) (dst y) ((f (param x) : ℝ) * ((enc x).length + 1 : ℝ) ^ d) ∧
      key y ≤ h (param x) ∧ (yes x → accept y) ∧ (¬yes x → reject y)

/-- Use the characterization of W[1] by effective many-one reductions to k-Clique. -/
def WOne {X : Type} (enc : X → Word) (param : X → ℕ) (yes : X → Prop) : Prop :=
  ParamReduction enc param yes cliqueBits CliqueInput.k IsCliqueYes (fun G => ¬IsCliqueYes G)

def WHard {Y : Type} (dst : Y → Word) (key : Y → ℕ) (accept reject : Y → Prop) : Prop :=
  ∀ (X : Type) (enc : X → Word) (param : X → ℕ) (yes : X → Prop),
    WOne enc param yes → ParamReduction enc param yes dst key accept reject

def Collapse : Prop :=
  ∀ (X : Type) (enc : X → Word) (param : X → ℕ) (yes : X → Prop),
    FPT enc param yes ↔ WOne enc param yes

def CliqueFPT : Prop := FPT cliqueBits CliqueInput.k IsCliqueYes

/-- A single exponent function works for all V ≥ k. The outer constant covers tiny graphs. -/
def CliqueFast : Prop :=
  ∃ (M : Machine) (C : ℕ) (φ : ℕ → ℝ), (∀ k, 0 ≤ φ k) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K, ∀ k : ℕ, K ≤ k → φ k ≤ ε * k) ∧
    ∀ G : CliqueInput, G.k ≤ G.V → ∃ b : Bool,
      Runs M (cliqueBits G) [b] ((C : ℝ) * (max 1 (G.V : ℝ)) ^ (φ G.k)) ∧
        (IsCliqueYes G ↔ b = true)

/-- The second machine's time coefficient need not be monotone. -/
def prefixMax (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (g 0) (fun i z => max z (g (i + 1))) n

-- uses:
theorem le_prefixMax (g : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : g m ≤ prefixMax g n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ n ih =>
    change g m ≤ max (prefixMax g n) (g (n + 1))
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_max_right _ _
    · exact le_max_of_le_left (ih (Nat.le_of_lt_succ h'))

-- uses:
theorem computable_prefixMax {g : ℕ → ℕ} (hg : Computable g) :
    Computable (prefixMax g) := by
  exact Computable.nat_rec (f := id) (g := fun _ : ℕ => g 0)
    (h := fun (_ : ℕ) (p : ℕ × ℕ) => max p.2 (g (p.1 + 1)))
    Computable.id (Computable.const (g 0))
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂

-- uses:
theorem computable_natPow {f : ℕ → ℕ} (hf : Computable f) (d : ℕ) :
    Computable (fun k => f k ^ d) := by
  induction d with
  | zero => simpa using (Computable.const (α := ℕ) (1 : ℕ))
  | succ d ih =>
    simpa only [pow_succ] using Primrec.nat_mul.to_comp.comp ih hf

/-- The empty graph has a zero-clique and no one-clique. -/
def answerGraph (b : Bool) : CliqueInput :=
  ⟨0, if b then 0 else 1, fun _ _ => false⟩

-- uses:
theorem answerGraph_yes (b : Bool) : IsCliqueYes (answerGraph b) ↔ b = true := by
  constructor
  · rintro ⟨S, h, _⟩
    have hc := Finset.card_le_univ S
    cases b <;> simp [answerGraph] at h hc ⊢
    omega
  · rintro rfl
    exact ⟨∅, rfl, by simp⟩

def writeAnswerGraph : Machine where
  states := 6
  extra := 0
  start := 0
  step q tops _ :=
    (if h : q.val + 1 < 6 then some ⟨q.val + 1, h⟩ else none, fun _ => .keep,
      (cliqueBits (answerGraph ((tops 0).getD false)))[q.val]?)

-- uses:
theorem writeAnswerGraph_runs (b : Bool) :
    Runs writeAnswerGraph [b] (cliqueBits (answerGraph b)) 6 := by
  refine ⟨6, by norm_num, ?_⟩
  cases b <;> exact ⟨rfl, rfl⟩

-- uses:
theorem composedTimeBound (f g L w d e : ℕ)
    (hw : (w : ℝ) ≤ (f : ℝ) * (L + 1 : ℝ)^d) :
    (f : ℝ) * (L + 1 : ℝ)^d + w + 1 + g * (w + 1 : ℝ)^e ≤
      ((2 * f + 1 + g * (f + 1)^e : ℕ) : ℝ) * (L + 1 : ℝ)^(d + d * e) := by
  have hL : 1 ≤ (L : ℝ) + 1 := by simp
  have hL' : 1 ≤ ((L : ℝ) + 1)^d := one_le_pow₀ hL
  have h₁ := pow_le_pow_right₀ hL (Nat.le_add_right d (d * e))
  have h₂ := pow_le_pow_right₀ hL (Nat.le_add_left (d * e) d)
  push_cast
  rw [add_mul]
  apply add_le_add
  · exact le_trans (b := (2 * (f : ℝ) + 1) * (L + 1 : ℝ)^d) (by linarith)
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  · calc
      _ ≤ (g : ℝ) * (((f : ℝ) + 1) * (L + 1 : ℝ)^d)^e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      _ = g * ((f : ℝ) + 1)^e * (L + 1 : ℝ)^(d * e) := by rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

-- uses: Runs.comp Runs.mono Runs.length_le le_prefixMax computable_prefixMax computable_natPow
-- uses: answerGraph_yes writeAnswerGraph_runs composedTimeBound
theorem cliqueCollapse : CliqueFPT → Collapse := by
  rintro ⟨D, g, e, hg, hD⟩ X enc param yes
  constructor
  · rintro ⟨M, f, d, hf, hM⟩
    refine ⟨compose M writeAnswerGraph, fun k => f k + 8, fun _ => 1, d,
      Primrec.nat_add.to_comp.comp hf (Computable.const 8), Computable.const 1, ?_⟩
    intro x
    obtain ⟨b, hrun, hb⟩ := hM x
    refine ⟨answerGraph b, (hrun.comp (writeAnswerGraph_runs b)).mono ?_, ?_,
      fun h => (answerGraph_yes b).mpr (hb.mp h),
      fun h hy => h (hb.mpr ((answerGraph_yes b).mp hy))⟩
    · have hL := one_le_pow₀ (by simp : 1 ≤ ((enc x).length : ℝ) + 1) (n := d)
      simp only [List.length_singleton, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
      linarith
    · cases b <;> simp [answerGraph]
  · rintro ⟨M, f, h, d, hf, hh, hM⟩
    let bound := fun k => prefixMax g (h k)
    have hb : Computable bound := (computable_prefixMax hg).comp hh
    refine ⟨compose M D, fun k => 2 * f k + 1 + bound k * (f k + 1)^e, d + d * e, ?_, ?_⟩
    · exact Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) hf) (Computable.const 1))
        (Primrec.nat_mul.to_comp.comp hb
          (computable_natPow (Primrec.nat_add.to_comp.comp hf (Computable.const 1)) e))
    · intro x
      obtain ⟨G, hG, hk, hy, hn⟩ := hM x
      obtain ⟨b, hr, ha⟩ := hD G
      have htime : (g G.k : ℝ) ≤ bound (param x) := by
        exact_mod_cast le_prefixMax g hk
      refine ⟨b, ?_, (Iff.intro hy (fun hyes => by_contra fun hno => hn hno hyes)).trans ha⟩
      have hr' := hr.mono (mul_le_mul_of_nonneg_right htime
        (by positivity : 0 ≤ ((cliqueBits G).length + 1 : ℝ)^e))
      exact (hG.comp hr').mono (composedTimeBound _ _ _ _ _ _ hG.length_le)

end SantaClaus
