import Algorithms.SC.FP
import Complexitylib.Classes.P

/-! Pairing, indexed iteration and size bounds for the unary simulation of
a fixed Mathlib partial-recursive code at an explicit deadline. -/
namespace SantaClaus
open Complexity Nat.Partrec

variable {f g : Word → ℕ}

theorem unary_natPair (hf : UnaryFn f) (hg : UnaryFn g) :
    UnaryFn (fun z => Nat.pair (f z) (g z)) := by
  exact UnaryFn.ite (FPPred.lt hf hg) ((hg.mul hg).add hf) (((hf.mul hf).add hf).add hg)

theorem unary_sqrt (hf : UnaryFn f) :
    UnaryFn (fun z => Nat.sqrt (f z)) := by
  have h := UnaryFn.index.add (UnaryFn.const 1)
  apply ((hf.add (UnaryFn.const 1)).find (FPPred.lt hf.lift (h.mul h))).of_eq
  intro z
  apply (List.findIdx_eq (by simpa using Nat.sqrt_le_self (f z))).mpr
  constructor
  · simp only [pairFst_pair, pairSnd_pair, List.getElem_range, List.length_replicate,
      decide_eq_true_eq, ← Nat.sqrt_lt]
    omega
  · intro i hi
    simp only [pairFst_pair, pairSnd_pair, List.getElem_range, List.length_replicate,
      decide_eq_false_iff_not, ← Nat.sqrt_lt]
    omega

theorem unary_unpair (hf : UnaryFn f) :
    UnaryFn (fun z => (Nat.unpair (f z)).1) ∧
    UnaryFn (fun z => (Nat.unpair (f z)).2) := by
  have hs := unary_sqrt hf
  have hr := hf.sub (hs.mul hs)
  have hp := FPPred.lt hr hs
  constructor
  · apply (UnaryFn.ite hp hr hs).of_eq
    intro z
    simp only [Nat.unpair]
    split <;> rfl
  · apply (UnaryFn.ite hp hs (hr.sub hs)).of_eq
    intro z
    simp only [Nat.unpair]
    split <;> rfl

theorem unary_iteration (v : Word → ℕ → ℕ) (step : Word → ℕ → ℕ → ℕ)
    {count bound : Word → ℕ} (hc : UnaryFn count) (hb : UnaryFn bound)
    (hi : UnaryFn (fun z => v z 0))
    (hs : ∀ j u : Word → ℕ, ∀ src : Word → Word, UnaryFn j → UnaryFn u →
      src ∈ FP → UnaryFn (fun w => step (src w) (j w) (u w)))
    (he : ∀ z i, i < count z → v z (i + 1) = step z i (v z i))
    (hv : ∀ z i, i ≤ count z → v z i ≤ bound z) :
    UnaryFn (fun z => v z (count z)) := by
  let s (z : Word) (u : ℕ) :=
    Nat.pair ((Nat.unpair u).1 + 1) (step z (Nat.unpair u).1 (Nat.unpair u).2)
  have hh (z : Word) (i : ℕ) (h : i ≤ count z) :
      (s z)^[i] (Nat.pair 0 (v z 0)) = Nat.pair i (v z i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), he z i h]
      simp only [s, Nat.unpair_pair]
  obtain ⟨h₁,h₂⟩ := unary_unpair UnaryFn.index
  have hr := UnaryFn.iterate (s := s)
    (unary_natPair (h₁.add (UnaryFn.const 1)) (hs _ _ _ h₁ h₂ Cobham.fstBlock_mem_FP))
    (unary_natPair (UnaryFn.const 0) hi) hc (unary_natPair hc hb) (by
      intro z i h
      rw [hh z i h]
      apply le_trans (b := Nat.pair (count z) (v z i))
      · rcases h.eq_or_lt with hj|hj
        · rw [hj]
        · exact (Nat.pair_lt_pair_left _ hj).le
      · rcases (hv z i h).eq_or_lt with hj|hj
        · rw [hj]
        · exact (Nat.pair_lt_pair_right _ hj).le)
  apply (unary_unpair hr).2.of_eq
  intro z
  rw [hh z (count z) le_rfl, Nat.unpair_pair]

def resultCode : Option ℕ → ℕ
  | Option.none => 0
  | Option.some y => y + 1

def codeBudget : Code → ℕ → ℕ
  | .zero, _ => 1
  | .succ, k | .left, k | .right, k | .rfind' _, k => k + 1
  | .pair a b, k => Nat.pair (codeBudget a k) (codeBudget b k) + 1
  | .comp a _, k => codeBudget a k
  | .prec a b, k => max (codeBudget a k) (codeBudget b k)

theorem codeBudget_unary (c : Code) (hf : UnaryFn f) :
    UnaryFn (fun z => codeBudget c (f z)) := by
  induction c with
  | zero => exact UnaryFn.const 1
  | succ | left | right | rfind' => exact hf.add (UnaryFn.const 1)
  | pair _ _ ha hb => exact (unary_natPair ha hb).add (UnaryFn.const 1)
  | comp _ _ ha _ => exact ha
  | prec _ _ ha hb => exact ha.max hb

theorem evaln_size (c : Code) {k K : ℕ} (h : k ≤ K) (x : ℕ) :
    resultCode (Code.evaln k c x) ≤ codeBudget c K := by
  suffices ∀ y, y ∈ Code.evaln k c x → y+1 ≤ codeBudget c K by
    cases he : Code.evaln k c x with
    | none => exact Nat.zero_le _
    | some y => exact this y he
  induction k generalizing c x with
  | zero => simp [Code.evaln]
  | succ k ih =>
    intro y hy
    induction c generalizing x y <;>
      simp only [Code.evaln, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.guard_eq_some', exists_const] at hy
    case zero =>
      simp [codeBudget]
      simpa using hy.2.symm
    case succ =>
      simp [codeBudget]
      simp at hy
      omega
    case left =>
      simp [codeBudget]
      simp at hy
      have := Nat.unpair_left_le x
      omega
    case right =>
      simp [codeBudget]
      simp at hy
      have := Nat.unpair_right_le x
      omega
    case pair a b ha hb =>
      simp_rw [Seq.seq, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff,
        exists_exists_and_eq_and] at hy
      obtain ⟨_,u,hu,v,hv,rfl⟩ := hy
      exact Nat.succ_le_succ (le_trans (Nat.pair_lt_pair_left _ (ha x u hu)).le
        (Nat.pair_lt_pair_right _ (hb x v hv)).le)
    case comp a b ha hb =>
      obtain ⟨_,u,hu,hv⟩ := hy
      exact ha u y hv
    case prec a b ha hb =>
      obtain ⟨_,hy⟩ := hy
      simp only [Nat.unpaired] at hy
      simp only [codeBudget]
      cases hp : x.unpair.2 with
      | zero =>
        rw [hp] at hy
        exact le_max_of_le_left (ha _ _ hy)
      | succ i =>
        rw [hp] at hy
        simp only [Option.bind_eq_some_iff] at hy
        obtain ⟨z,_,hz⟩ := hy
        exact le_max_of_le_right (hb _ _ hz)
    case rfind' a ha =>
      obtain ⟨hx,hy⟩ := hy
      obtain ⟨z,_,hz⟩ := hy
      split at hz
      · simp at hz
        simp only [codeBudget]
        have := Nat.unpair_right_le x
        omega
      · exact ih (.rfind' a) (by omega) _ _ hz

end SantaClaus
