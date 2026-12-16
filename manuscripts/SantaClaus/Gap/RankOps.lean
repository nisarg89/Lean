import SantaClaus.Gap.Numbering

/-! Polynomial-time tuple access for query-network labels. The cap on
powers remains in place on every malformed input word. -/
noncomputable section
namespace SantaClaus.QueryNetwork.Index
open Complexity

def readDigit (cap base x i : ℕ) : ℕ := x / min (base^i) cap % base

def assemble (cap base size : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range size, a i * min (base^i) cap

def overwrite (cap base size x i y : ℕ) : ℕ :=
  assemble cap base size (fun j => if j = i then y else readDigit cap base x j)

variable {α β : Type} {m n cap : ℕ} (e : β ≃ Fin n)

theorem readDigit_exact (h : n^m ≤ cap) (f : Fin m → β) (i : Fin m) :
    readDigit cap n (func (Equiv.refl (Fin m)) e f).val i = (e (f i)).val := by
  have hn : 0 < n := Nat.zero_lt_of_lt (e (f i)).isLt
  unfold readDigit
  rw [min_eq_left ((Nat.pow_le_pow_right hn i.isLt.le).trans h)]
  let g : Fin m → Fin n := fun j => e (f j)
  have hi := congrArg (fun a : Fin m → Fin n => (a i).val)
    (finFunctionFinEquiv.symm_apply_apply g)
  exact hi

-- uses: func_rank
theorem assemble_exact (h : n^m ≤ cap) (f : Fin m → β) (a : ℕ → ℕ)
    (ha : ∀ i : Fin m, a i = (e (f i)).val) :
    assemble cap n m a = (func (Equiv.refl (Fin m)) e f).val := by
  rw [assemble, ← Fin.sum_univ_eq_sum_range, func_rank]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hn : 0 < n := Nat.zero_lt_of_lt (e (f i)).isLt
  rw [ha i, min_eq_left ((Nat.pow_le_pow_right hn i.isLt.le).trans h)]
  rfl

-- uses: readDigit_exact assemble_exact
theorem overwrite_exact (h : n^m ≤ cap) (f : Fin m → β) (i : Fin m) (y : β) :
    overwrite cap n m (func (Equiv.refl (Fin m)) e f).val i (e y).val =
      (func (Equiv.refl (Fin m)) e (Function.update f i y)).val := by
  apply assemble_exact e h
  intro j
  by_cases hj : j = i
  · subst j
    simp
  · rw [ite_eq_right (mt Fin.ext hj), Function.update_of_ne hj]
    exact readDigit_exact e h f j

variable {c r s x i y : Word → ℕ}

theorem readDigit_fp (hc : UnaryFn c) (hr : UnaryFn r) (hx : UnaryFn x) (hi : UnaryFn i) :
    UnaryFn (fun z => readDigit (c z) (r z) (x z) (i z)) :=
  (hx.div (hr.powMin hi hc)).mod hr

theorem sum_fp {a : Word → ℕ → ℕ} (hs : UnaryFn s)
    (ha : UnaryFn (fun z => a (pairFst z) (pairSnd z).length)) :
    UnaryFn (fun z => ∑ j ∈ Finset.range (s z), a z j) := by
  apply (hs.sum ha).of_eq
  intro z
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: sum_fp
theorem assemble_fp {a : Word → ℕ → ℕ} (hc : UnaryFn c) (hr : UnaryFn r) (hs : UnaryFn s)
    (ha : UnaryFn (fun z => a (pairFst z) (pairSnd z).length)) :
    UnaryFn (fun z => assemble (c z) (r z) (s z) (a z)) := by
  exact sum_fp (a := fun z j => a z j * min (r z ^ j) (c z)) hs
    (ha.mul (hr.lift.powMin UnaryFn.index hc.lift))

-- uses: readDigit_fp assemble_fp
theorem overwrite_fp (hc : UnaryFn c) (hr : UnaryFn r) (hs : UnaryFn s)
    (hx : UnaryFn x) (hi : UnaryFn i) (hy : UnaryFn y) :
    UnaryFn (fun z => overwrite (c z) (r z) (s z) (x z) (i z) (y z)) := by
  exact assemble_fp (a := fun z j =>
    if j = i z then y z else readDigit (c z) (r z) (x z) j) hc hr hs
    (UnaryFn.ite (FPPred.eq UnaryFn.index hi.lift) hy.lift
      (readDigit_fp hc.lift hr.lift hx.lift UnaryFn.index))

end SantaClaus.QueryNetwork.Index
