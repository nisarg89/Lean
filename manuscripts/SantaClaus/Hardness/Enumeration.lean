import Algorithms.SC.Frame

/-! Ranking and reading a filtered finite collection. The raw addresses are
bounded naturals, while the output uses consecutive indices. -/
noncomputable section
namespace SantaClaus.Enumeration
open Complexity
open scoped Classical Count

def select (p : ℕ → Prop) (n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if p i ∧ Nat.count p i = j then i else 0

def TestFP (p : Word → ℕ → Prop) : Prop :=
  ∀ {z : Word → Word} {i : Word → ℕ}, z ∈ FP → UnaryFn i → FPPred (fun w => p (z w) (i w))

-- uses:
theorem select_count {n x : ℕ} {p : ℕ → Prop} (hx : x < n) (hp : p x) :
    select p n (Nat.count p x) = x := by
  unfold select
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_range.mpr hx)]
  · simp [hp]
  · intro y _ hy
    exact ite_eq_right (fun h => hy (Nat.count_injective h.1 hp h.2))

-- uses: select_count
theorem enumerate {α : Type} [Fintype α] {n : ℕ} {p : ℕ → Prop} (f : α → ℕ)
    (hi : Function.Injective f) (hr : ∀ x, x < n ∧ p x ↔ ∃ a, f a = x) :
    Nat.count p n = Fintype.card α ∧
      ∃ e : α ≃ Fin (Fintype.card α),
        (∀ a, (e a).val = Nat.count p (f a)) ∧
        ∀ j, select p n j.val = f (e.symm j) := by
  have hf (a : α) := (hr (f a)).mpr ⟨a,rfl⟩
  let g (a : α) : {x // x < n ∧ p x} := ⟨f a, hf a⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨a,ha⟩ := (hr x.val).mp x.property
    exact ⟨a,Subtype.ext ha⟩
  have hcard : Nat.count p n = Fintype.card α := by
    rw [Nat.count_eq_card_fintype]
    symm
    apply Fintype.card_congr
    exact Equiv.ofBijective g hg
  let rank (a : α) : Fin (Fintype.card α) :=
    ⟨Nat.count p (f a), (Nat.count_strict_mono (hf a).2 (hf a).1).trans_eq hcard⟩
  have bij : Function.Bijective rank := by
    refine (Fintype.bijective_iff_injective_and_card rank).mpr ⟨?_,by simp⟩
    intro a b h
    exact hi (Nat.count_injective (hf a).2 (hf b).2 (congrArg Fin.val h))
  let e := Equiv.ofBijective rank bij
  refine ⟨hcard,e,fun _ => rfl,?_⟩
  intro j
  obtain ⟨a,rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  exact select_count (hf a).1 (hf a).2

variable {p : Word → ℕ → Prop} {n j : Word → ℕ}

-- uses:
theorem count_fp (hn : UnaryFn n) (hp : TestFP p) :
    UnaryFn (fun w => Nat.count (p w) (n w)) := by
  apply (hn.count (hp Cobham.fstBlock_mem_FP UnaryFn.index)).of_eq
  intro w
  simp only [Nat.count_eq_card_filter_range, pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: count_fp
theorem select_fp (hn : UnaryFn n) (hj : UnaryFn j) (hp : TestFP p) :
    UnaryFn (fun w => select (p w) (n w) (j w)) := by
  have hc := count_fp (p := fun z => p (pairFst z)) UnaryFn.index
    (fun hz hi => hp (mem_FP_comp hz Cobham.fstBlock_mem_FP) hi)
  have hk := (hp Cobham.fstBlock_mem_FP UnaryFn.index).and (FPPred.eq hc hj.lift)
  apply (hn.sum (UnaryFn.ite hk UnaryFn.index (UnaryFn.const 0))).of_eq
  intro w
  simp only [select, pairFst_pair, pairSnd_pair, List.length_replicate]

variable {α : Type} {m : ℕ} (e : α ≃ Fin m)

def code (a : α → Bool) : ℕ := Nat.fromBitsLE (List.ofFn (a ∘ e.symm))

def decode (x : ℕ) (a : α) : Bool := (Nat.toBitsLE m x)[(e a).val]?.getD false

-- uses:
theorem code_lt (a : α → Bool) : code e a < 2^m := by
  simpa only [code, List.length_ofFn] using Nat.fromBitsLE_lt_pow_length (List.ofFn (a ∘ e.symm))

-- uses:
theorem decode_code (a : α → Bool) : decode e (code e a) = a := by
  have back := Nat.toBitsLE_fromBitsLE (List.ofFn (a ∘ e.symm))
  rw [List.length_ofFn] at back
  funext x
  rw [decode, code, back, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  simp

-- uses:
theorem code_decode {x : ℕ} (hx : x < 2^m) : code e (decode e x) = x := by
  have back : List.ofFn (decode e x ∘ e.symm) = Nat.toBitsLE m x := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, Function.comp_apply, decode, e.apply_symm_apply,
      List.getElem?_eq_getElem hj]
    rfl
  rw [code, back, Nat.fromBitsLE_toBitsLE hx]

end SantaClaus.Enumeration
