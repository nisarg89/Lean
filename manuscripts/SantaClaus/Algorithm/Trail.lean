import SantaClaus.Algorithm.Parameters

/-! Normalized exchanges. A path lists its start and goods. The matching identifies the owners. -/
noncomputable section
namespace SantaClaus

structure ExchangeInput where
  I : Inst
  h : ℕ
  hn : 2 ≤ I.n
  depth : 1 ≤ h ∧ h ≤ roundsLog I.n
  M : Alloc I
  R : Finset (Fin I.n)
  single : ∀ i g g', M g = some i → M g' = some i → g = g'
  big : ∀ i g, M g = some i → 1 / (lossSC I.n h : ℚ) ≤ I.v i g
  unmatched : ∀ i ∈ R, ∀ g, M g ≠ some i

abbrev TrailSC (s : ExchangeInput) := Fin s.I.n × List (Fin s.I.m)

def bigTrail (s : ExchangeInput) : Fin s.I.n → List (Fin s.I.m) → Option (Fin s.I.n) → Prop
  | i, [], e => e = some i
  | i, g :: gs, e =>
    1 / (lossSC s.I.n s.h : ℚ) ≤ s.I.v i g ∧
      match s.M g with
      | none => gs = [] ∧ e = none
      | some j => bigTrail s j gs e

def initialSC (s : ExchangeInput) (p : List (TrailSC s)) : Prop :=
  p.length = (s.R.card + 1) / 2 ∧ (p.map Prod.fst).Nodup ∧
    (p.flatMap Prod.snd).Nodup ∧ ∀ t ∈ p, t.1 ∈ s.R

def smallTrail (s : ExchangeInput) (X : Finset (Fin s.I.n)) (p : TrailSC s) : Prop :=
  p.1 ∈ X ∧ p.2.Nodup ∧ ∃ g gs, p.2 = g :: gs ∧
    0 < s.I.v p.1 g ∧ s.I.v p.1 g < 1 / (lossSC s.I.n s.h : ℚ) ∧
    match s.M g with
    | none => gs = []
    | some j => ∃ e, bigTrail s j gs e ∧ ∀ i, e = some i → i ∈ X

def trailBits (s : ExchangeInput) (p : TrailSC s) : Word :=
  pack [natBits p.1.val, pack (p.2.map fun g => natBits g.val)]

def setBitsSC {n : ℕ} (X : Finset (Fin n)) : Word :=
  tab fun i : Fin n => [decide (i ∈ X)]

/-- Owner load equals the load on its matched good. Starting copies have no capacity. -/
def exchangeSpec (s : ExchangeInput) (w : Word) : Prop :=
  ∃ (p : List (TrailSC s)) (E X : Finset (Fin s.I.n)) (f : List (ℚ × TrailSC s)),
    w = pack [pack (p.map (trailBits s)), setBitsSC E, setBitsSC X,
      pack (f.map fun t => pack [ratBits t.1, trailBits s t.2])] ∧
    initialSC s p ∧ (∀ t ∈ p, ∃ i ∈ E, bigTrail s t.1 t.2 (some i)) ∧
    (∀ i ∈ E, ∃ t ∈ p, bigTrail s t.1 t.2 (some i)) ∧
    E ⊆ X ∧ X ∩ s.R = E ∩ s.R ∧
    (∀ i ∈ X, i ∈ s.R ∨ ∃ g, s.M g = some i) ∧
    (∀ t ∈ f, 0 < t.1 ∧ smallTrail s X t.2) ∧
    (∀ i ∈ X, (1/32 : ℚ) ≤ (f.map fun t =>
      if t.2.1 = i then t.1 * (t.2.2.head?.elim 0 (s.I.v i)) else 0).sum) ∧
    ∀ g : Fin s.I.m, (f.map fun t => if g ∈ t.2.2 then t.1 else 0).sum ≤
      2 * (congestionSC s.I.n s.h : ℚ)

def exchangeBits (s : ExchangeInput) : Word :=
  pack [request s.I s.h, out s.I s.M, setBitsSC s.R]

end SantaClaus
