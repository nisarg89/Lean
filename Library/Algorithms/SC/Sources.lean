import Algorithms.SC.Classes

/-! Dense SAT and list inputs, explicit bit strings, and the two SAT time scales. -/
noncomputable section
namespace SantaClaus

/-- A truth table for a gate with two earlier input wires. Unary gates may ignore one wire. -/
structure BinaryGate (n : ℕ) where
  left : Fin n
  right : Fin n
  table : Bool → Bool → Bool

inductive SATInput where
  | cnf (v : ℕ) (clauses : List (List (Fin v × Bool)))
  | circuit (v g : ℕ) (gates : (j : Fin g) → BinaryGate (v + j.val)) (output : Fin (v + g))

def satBits : SATInput → Word
  | .cnf v cs => false :: pack [natBits v, pack (cs.map fun c =>
      pack (c.map fun l => l.2 :: natBits l.1.val))]
  | .circuit v g gates o => true :: pack [natBits v, natBits g, natBits o.val,
      pack (List.ofFn fun j : Fin g =>
        let h := gates j
        pack [natBits h.left.val, natBits h.right.val,
          [h.table false false, h.table false true, h.table true false, h.table true true]])]

def satSize : SATInput → ℕ
  | .cnf v cs => v + cs.length + (cs.map List.length).sum
  | .circuit v g _ _ => v + g + 2 * g

/-- The dense CNF and circuit presentations have quadratic bit length, including framing. -/
-- uses:
theorem satBits_length (s : SATInput) : (satBits s).length ≤ 128 * (satSize s + 1)^2 := by
  have hb (n : ℕ) : (natBits n).length ≤ n := by
    rw [natBits, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hp (a : Word) (b : List Word) :
      (pack (a :: b)).length = 2*a.length + 1 + (pack b).length := by
    simp [pack, frame]
    omega
  have he : (pack []).length = 0 := rfl
  cases s with
  | cnf v cs =>
    let clause (c : List (Fin v × Bool)) := pack (c.map fun l => l.2 :: natBits l.1.val)
    have hc (c : List (Fin v × Bool)) : (clause c).length ≤ (2*v+3)*c.length := by
      unfold clause
      induction c with
      | nil => simp [he]
      | cons l c ih =>
        rw [List.map_cons, hp, List.length_cons, List.length_cons, Nat.mul_succ (2*v+3)]
        have := (hb l.1.val).trans l.1.isLt.le
        omega
    have hcs : (pack (cs.map clause)).length ≤
        2*(2*v+3)*(cs.map List.length).sum + cs.length := by
      induction cs with
      | nil => simp [he]
      | cons c cs ih =>
        rw [List.map_cons, hp, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
        linarith [hc c]
    change (false :: pack [natBits v, pack (cs.map clause)]).length ≤
      128 * (v + cs.length + (cs.map List.length).sum + 1)^2
    rw [List.length_cons, hp, hp, he]
    let N := v + cs.length + (cs.map List.length).sum
    have hv : v ≤ N := by unfold N; omega
    have hl : cs.length ≤ N := by unfold N; omega
    have hn : (cs.map List.length).sum ≤ N := by unfold N; omega
    have hcs' : (pack (cs.map clause)).length ≤ 2*(2*N+3)*N + N := hcs.trans (by gcongr)
    have scalar (a b n : ℕ) (ha : a ≤ n) (hb' : b ≤ 2*(2*n+3)*n+n) :
        2*a + 1 + (2*b + 1 + 0) + 1 ≤ 128*(n+1)^2 := by nlinarith
    exact scalar _ _ N ((hb v).trans hv) hcs'
  | circuit v g gates o =>
    let gate := fun j : Fin g =>
      let h := gates j
      pack [natBits h.left.val, natBits h.right.val,
        [h.table false false, h.table false true, h.table true false, h.table true true]]
    have hg (j : Fin g) : (gate j).length ≤ 4*(v+g)+11 := by
      dsimp only [gate]
      rw [hp, hp, hp, he]
      have hl := (hb (gates j).left.val).trans (gates j).left.isLt.le
      have hr := (hb (gates j).right.val).trans (gates j).right.isLt.le
      simp only [List.length_cons, List.length_nil]
      omega
    have hpack (l : List Word) (h : ∀ w ∈ l, w.length ≤ 4*(v+g)+11) :
        (pack l).length ≤ (8*(v+g)+23)*l.length := by
      induction l with
      | nil => simp [he]
      | cons w l ih =>
        rw [hp, List.length_cons, Nat.mul_succ]
        simp only [List.forall_mem_cons] at h
        have := ih h.2
        omega
    have htab := hpack (List.ofFn gate) (by
      intro w hw
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
      exact hg j)
    rw [List.length_ofFn] at htab
    change (true :: pack [natBits v, natBits g, natBits o.val, pack (List.ofFn gate)]).length ≤
      128 * (v + g + 2*g + 1)^2
    rw [List.length_cons, hp, hp, hp, hp, he]
    nlinarith [hb v, hb g, (hb o.val).trans o.isLt.le]

def satYes : SATInput → Prop
  | .cnf v cs => ∃ a : Fin v → Bool, ∀ c ∈ cs, ∃ l ∈ c, a l.1 = l.2
  | .circuit v _ gates o => ∃ a : ℕ → Bool, a o.val = true ∧ ∀ j,
      let h := gates j
      a (v + j.val) = h.table (a h.left.val) (a h.right.val)

def Decision (M : Machine) (w : Word) (P : Prop) (time : ℝ) : Prop :=
  ∃ b : Bool, Runs M w [b] time ∧ (b = true ↔ P)

def SATTime (f : ℕ → ℝ) : Prop :=
  ∃ (M : Machine) (C d : ℕ), ∀ s, Decision M (satBits s) (satYes s) (C * f (satSize s) ^ d)

def SATExp (f : ℕ → ℝ) : Prop :=
  SATTime fun n => (2 : ℝ) ^ (f n)

inductive Source where
  | sat (s : SATInput)
  | clique (g : CliqueInput)
  | xor (rows : List (List ℕ)) (target : ℕ)
  | sum (rows : List (List ℤ)) (target : ℤ)
  | subset (items : List ℤ) (target : ℤ)
  | grid (k : ℕ) (edge : Fin (k*k) → Fin (k*k) → Bool)

namespace Source

def yes : Source → Prop
  | .sat s => satYes s
  | .clique g => IsCliqueYes g
  | .xor rs u => ∃ f : Fin rs.length → ℕ, (∀ i, f i ∈ rs.get i) ∧
      (List.ofFn f).foldl Nat.xor 0 = u
  | .sum rs u => ∃ f : Fin rs.length → ℤ, (∀ i, f i ∈ rs.get i) ∧ (List.ofFn f).sum = u
  | .subset xs u => ∃ ys : List ℤ, ys.Sublist xs ∧ ys.sum = u
  | .grid k e => ∃ f : Fin k → Fin (k*k), (∀ i, (f i).val / k = i.val) ∧
      ∀ i j, i ≠ j → e (f i) (f j) = true

def intWord (z : ℤ) : Word := decide (z < 0) :: natBits z.natAbs

def bits : Source → Word
  | .sat s => pack [natBits 0, satBits s]
  | .clique g => pack [natBits 1, cliqueBits g]
  | .xor rs u => pack [natBits 2, pack (rs.map fun r => pack (r.map natBits)), natBits u]
  | .sum rs u => pack [natBits 3, pack (rs.map fun r => pack (r.map intWord)), intWord u]
  | .subset xs u => pack [natBits 4, pack (xs.map intWord), intWord u]
  | .grid n e => pack [natBits 5, natBits n, tab fun i => List.ofFn (e i)]

def k : Source → ℕ
  | .sat s => satSize s
  | .clique g => g.k
  | .xor rs _ => rs.length
  | .sum rs _ => rs.length
  | .subset xs _ => xs.length
  | .grid n _ => n

def V : Source → ℕ
  | .clique g => max 1 g.V
  | .xor rs _ => (rs.map List.length).foldl max 1
  | .sum rs _ => (rs.map List.length).foldl max 1
  | .grid n _ => n*n
  | _ => 1

def a : Source → ℕ
  | .sat _ => 3
  | .xor _ _ => 4
  | _ => 6

def x (s : Source) : ℝ := (s.k : ℝ) * lg (2 * s.V)

def lists : Source → Prop
  | .xor _ _ | .sum _ _ | .subset _ _ => True
  | _ => False

def magnitudes : Source → List ℕ
  | .xor rs u => u :: rs.flatten
  | .sum rs u => (u :: rs.flatten).map Int.natAbs
  | .subset xs u => (u :: xs).map Int.natAbs
  | _ => []

def bounded (s : Source) (B : ℕ) : Prop :=
  ∀ y ∈ s.magnitudes, (y.size : ℝ) ≤ B * s.x

end Source
end SantaClaus
