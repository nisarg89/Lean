import Algorithms.SC.Unary

/-! Each fixed partial-recursive code can be evaluated at a unary deadline in
polynomial time. Zero represents a timeout and a positive result encodes y+1. -/
namespace SantaClaus
open Complexity Nat.Partrec

theorem unary_evaln (c : Code) {k x : Word → ℕ} (hk : UnaryFn k) (hx : UnaryFn x) :
    UnaryFn (fun z => resultCode (Code.evaln (k z) c (x z))) := by
  have timeout (a : Code) {i j : ℕ} (h : ¬ j < i) : Code.evaln i a j = Option.none := by
    cases he : Code.evaln i a j with
    | none => rfl
    | some y => exact False.elim (h (Code.evaln_bound (x := y) he))
  induction c generalizing k x with
  | zero =>
    apply (UnaryFn.ite (FPPred.lt hx hk) (UnaryFn.const 1)
      (UnaryFn.const 0)).of_eq
    intro z
    cases k z with
    | zero => simp [Code.evaln, resultCode]
    | succ i =>
      by_cases h : x z ≤ i <;> simp [Code.evaln, guard, h, resultCode]
  | succ =>
    apply (UnaryFn.ite (FPPred.lt hx hk) (hx.add (UnaryFn.const 2))
      (UnaryFn.const 0)).of_eq
    intro z
    cases k z with
    | zero => simp [Code.evaln, resultCode]
    | succ i =>
      by_cases h : x z ≤ i <;> simp [Code.evaln, guard, h, resultCode]
  | left =>
    apply (UnaryFn.ite (FPPred.lt hx hk) ((unary_unpair hx).1.add (UnaryFn.const 1))
      (UnaryFn.const 0)).of_eq
    intro z
    cases k z with
    | zero => simp [Code.evaln, resultCode]
    | succ i =>
      by_cases h : x z ≤ i <;> simp [Code.evaln, guard, h, resultCode]
  | right =>
    apply (UnaryFn.ite (FPPred.lt hx hk) ((unary_unpair hx).2.add (UnaryFn.const 1))
      (UnaryFn.const 0)).of_eq
    intro z
    cases k z with
    | zero => simp [Code.evaln, resultCode]
    | succ i =>
      by_cases h : x z ≤ i <;> simp [Code.evaln, guard, h, resultCode]
  | pair a b ha hb =>
    have u := ha hk hx
    have v := hb hk hx
    have p := (FPPred.lt (UnaryFn.const 0) u).and (FPPred.lt (UnaryFn.const 0) v)
    apply (UnaryFn.ite p
      ((unary_natPair (u.sub (UnaryFn.const 1)) (v.sub (UnaryFn.const 1))).add
        (UnaryFn.const 1)) (UnaryFn.const 0)).of_eq
    intro z
    by_cases h : x z < k z
    · cases he : k z with
      | zero => omega
      | succ i =>
        conv_rhs => rw [Code.evaln]
        have hl : x z ≤ i := by omega
        cases ea : Code.evaln (i+1) a (x z) <;> cases eb : Code.evaln (i+1) b (x z) <;>
          simp [guard, hl, resultCode, Seq.seq, ea, eb]
    · rw [timeout a h, timeout (.pair a b) h]
      simp [resultCode]
  | comp a b ha hb =>
    have u := hb hk hx
    apply (UnaryFn.ite (FPPred.lt (UnaryFn.const 0) u)
      (ha hk (u.sub (UnaryFn.const 1))) (UnaryFn.const 0)).of_eq
    intro z
    by_cases h : x z < k z
    · cases he : k z with
      | zero => omega
      | succ i =>
        conv_rhs => rw [Code.evaln]
        have hl : x z ≤ i := by omega
        cases eb : Code.evaln (i+1) b (x z) <;> simp [guard, hl, resultCode, eb]
    · rw [timeout b h, timeout (.comp a b) h]
      simp [resultCode]
  | prec a b ha hb =>
    let u (z : Word) := (x z).unpair.1
    let n (z : Word) := (x z).unpair.2
    let r (z : Word) := k z - n z
    obtain ⟨hu,hn⟩ := unary_unpair hx
    have hr : UnaryFn r := hk.sub hn
    let v (z : Word) (i : ℕ) :=
      resultCode (Code.evaln (r z + i) (.prec a b) (Nat.pair (u z) i))
    let step (z : Word) (i t : ℕ) :=
      if Nat.pair (u z) (i+1) < r z + i + 1 ∧ 0 < t then
        resultCode (Code.evaln (r z+i+1) b (Nat.pair (u z) (Nat.pair i (t-1))))
      else 0
    have h0 : UnaryFn (fun z => v z 0) := by
      apply (UnaryFn.ite (FPPred.lt (unary_natPair hu (UnaryFn.const 0)) hr)
        (ha hr hu) (UnaryFn.const 0)).of_eq
      intro z
      change (if Nat.pair (u z) 0 < r z then resultCode (Code.evaln (r z) a (u z)) else 0) =
        resultCode (Code.evaln (r z) (.prec a b) (Nat.pair (u z) 0))
      cases r z with
      | zero => simp [Code.evaln, resultCode]
      | succ i =>
        by_cases h : Nat.pair (u z) 0 ≤ i <;>
          simp [Code.evaln, Nat.unpaired, guard, h, resultCode]
    have hloop : UnaryFn (fun z => v z (n z)) := by
      apply unary_iteration v step hn (codeBudget_unary (.prec a b) (hk.add hn)) h0
      · intro j t src hj ht hs
        have u' := hu.comp hs
        have i' := hj.add (UnaryFn.const 1)
        have f' := ((hr.comp hs).add hj).add (UnaryFn.const 1)
        have p := (FPPred.lt (unary_natPair u' i') f').and (FPPred.lt (UnaryFn.const 0) ht)
        exact UnaryFn.ite p
          (hb f' (unary_natPair u' (unary_natPair hj (ht.sub (UnaryFn.const 1))))) (UnaryFn.const 0)
      · intro z i hi
        change resultCode (Code.evaln (r z+i+1) (.prec a b) (Nat.pair (u z) (i+1))) = _
        rw [Code.evaln]
        by_cases h : Nat.pair (u z) (i+1) ≤ r z + i
        · cases he : Code.evaln (r z+i) (.prec a b) (Nat.pair (u z) i) <;>
            simp [step, v, Nat.unpaired, guard, h, resultCode, he]
        · simp [step, guard, h, resultCode]
      · intro z i hi
        apply evaln_size
        change r z + i ≤ k z + n z
        exact Nat.add_le_add (Nat.sub_le _ _) hi
    apply (UnaryFn.ite (FPPred.lt hx hk) hloop (UnaryFn.const 0)).of_eq
    intro z
    by_cases h : x z < k z
    · have he : r z + n z = k z :=
        Nat.sub_add_cancel ((Nat.unpair_right_le _).trans h.le)
      simp only [v, he, u, n, Nat.pair_unpair, h, ite_true]
    · simp [h, timeout (.prec a b) h, resultCode]
  | rfind' a ha =>
    let u (z : Word) := (x z).unpair.1
    let n (z : Word) := (x z).unpair.2
    obtain ⟨hu,hn⟩ := unary_unpair hx
    let v (z : Word) (i : ℕ) :=
      resultCode (Code.evaln i (.rfind' a) (Nat.pair (u z) (n z + k z - i)))
    let step (z : Word) (i t : ℕ) :=
      let j := n z + k z - (i+1)
      let b := Nat.pair (u z) j
      let y := resultCode (Code.evaln (i+1) a b)
      if b < i+1 ∧ 0 < y then (if y = 1 then j+1 else t) else 0
    have hloop : UnaryFn (fun z => v z (k z)) := by
      have h0 : UnaryFn (fun z => v z 0) := (UnaryFn.const 0).of_eq (by intro z; simp [v, Code.evaln, resultCode])
      apply unary_iteration v step hk (codeBudget_unary (.rfind' a) hk) h0
      · intro i t src hi ht hs
        have j := ((hn.add hk).comp hs).sub (hi.add (UnaryFn.const 1))
        have b := unary_natPair (hu.comp hs) j
        have y := ha (hi.add (UnaryFn.const 1)) b
        have p := (FPPred.lt b (hi.add (UnaryFn.const 1))).and (FPPred.lt (UnaryFn.const 0) y)
        exact UnaryFn.ite p
          (UnaryFn.ite (FPPred.eq y (UnaryFn.const 1)) (j.add (UnaryFn.const 1)) ht)
          (UnaryFn.const 0)
      · intro z i hi
        let j := n z + k z - (i+1)
        have hj : n z + k z - i = j+1 := by unfold j; omega
        unfold v step
        rw [Code.evaln, hj]
        by_cases h : Nat.pair (u z) j ≤ i
        · cases he : Code.evaln (i+1) a (Nat.pair (u z) j) <;>
            simp [Nat.unpaired, guard, ← show j = n z + k z - (i+1) from rfl,
              h, resultCode, he]
          rename_i t
          by_cases ht : t = 0 <;> simp [ht]
        · simp [guard, ← show j = n z + k z - (i+1) from rfl, h, resultCode]
      · intro z i hi
        exact evaln_size _ hi _
    apply hloop.of_eq
    intro z
    simp [v,u,n]

end SantaClaus
