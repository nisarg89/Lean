import Algorithms.SC.Frame

/-! Decode a permutation matrix by scanning the rows of its support. -/
namespace SantaClaus
open Complexity

theorem integralPermutation {n : ℕ} (x : Fin n → Fin n → ℚ)
    (hn : ∀ i j, 0 ≤ x i j) (hi : ∀ i j, ∃ t : ℤ, x i j = t)
    (hr : ∀ i, ∑ j, x i j = 1) (hc : ∀ j, ∑ i, x i j = 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, 0 < x i j ↔ j = σ i := by
  classical
  have unique (a : Fin n → ℚ) (hn : ∀ j, 0 ≤ a j)
      (hi : ∀ j, ∃ t : ℤ, a j = t) (hs : ∑ j, a j = 1) :
      ∃ i, ∀ j, 0 < a j ↔ j = i := by
    obtain ⟨i, _, hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hn j)).mp (show 0 < ∑ j, a j by rw [hs]; norm_num)
    have hu : 1 ≤ a i := by
      obtain ⟨t, ht⟩ := hi i
      rw [ht] at hp ⊢
      have ht0 : 0 < t := by exact_mod_cast hp
      exact_mod_cast (show 1 ≤ t by omega)
    have hz : ∑ j ∈ Finset.univ.erase i, a j = 0 := by
      have ha := Finset.sum_erase_add (s := Finset.univ) a (Finset.mem_univ i)
      have hb := Finset.sum_nonneg (s := Finset.univ.erase i) (fun j _ => hn j)
      linarith
    refine ⟨i, fun j => ⟨fun h => ?_, fun e => e.symm ▸ hp⟩⟩
    by_contra hne
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz j
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    exact h.ne' he
  choose s hs using fun i => unique (x i) (hn i) (hi i) (hr i)
  have inj : Function.Injective s := by
    intro i j hij
    obtain ⟨k, hk⟩ := unique (fun r => x r (s j)) (fun r => hn r _) (fun r => hi r _) (hc _)
    exact ((hk i).mp ((hs i _).mpr hij.symm)).trans ((hk j).mp ((hs j _).mpr rfl)).symm
  exact ⟨Equiv.ofBijective s ⟨inj, Finite.surjective_of_injective inj⟩, hs⟩

theorem table_width {n : ℕ} (f : Fin n → Word) : n ≤ (tab f).length := by
  have h (ws : List Word) : ws.length ≤ (pack ws).length := by
    induction ws with
    | nil => simp
    | cons b ws ih =>
      change (b :: ws).length ≤ (frame b ++ pack ws).length
      simp only [frame, List.length_append, List.length_replicate, List.length_cons]
      omega
  simpa [tab] using h (List.ofFn f)

def scanRows (count : Word → ℕ) (p : Word → ℕ → ℕ → Prop)
    [∀ z i, DecidablePred (p z i)] (z : Word) : Word :=
  (List.range (count z)).flatMap fun i =>
    frame (natBits ((List.range (count z)).findIdx fun j => decide (p z i j)))

variable {count : Word → ℕ} {p : Word → ℕ → ℕ → Prop} [∀ z i, DecidablePred (p z i)]

theorem scanRows_fp (hc : UnaryFn count)
    (hp : FPPred fun w => p (pairFst (pairFst w)) (pairSnd (pairFst w)).length
      (pairSnd w).length) :
    scanRows count p ∈ FP := by
  have hs := hc.lift.find hp
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate] at hs
  apply mem_FP_of_eq (flatMap_range_mem_FP (frame_fp (bits_mem_FP hs)) hc.mem_FP)
  intro z
  simp only [List.length_replicate, pairFst_pair, pairSnd_pair, scanRows, natBits]

theorem scanRows_exact {n : ℕ} (σ : Fin n → Fin n) (z : Word)
    (hc : count z = n) (hp : ∀ i j : Fin n, p z i j ↔ j = σ i) :
    scanRows count p z = tab (fun i => natBits (σ i).val) := by
  rw [scanRows, hc, tab, pack, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < n := by simpa using hi
  let a : Fin n := ⟨i,h⟩
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply congrArg frame
  apply congrArg natBits
  apply (List.findIdx_eq (by simp)).mpr
  constructor
  · rw [List.getElem_range, decide_eq_true_eq]
    exact (hp a (σ a)).mpr rfl
  · intro j hj
    rw [List.getElem_range, decide_eq_false_iff_not]
    intro hpos
    have eq := (hp a ⟨j, lt_trans hj (σ a).isLt⟩).mp hpos
    exact hj.ne (congrArg Fin.val eq)

end SantaClaus
