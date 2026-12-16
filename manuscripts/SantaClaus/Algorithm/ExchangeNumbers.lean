import SantaClaus.Algorithm.CoinKeys
import SantaClaus.Algorithm.Depth
import Algorithms.SC.Unary

/-! Uniform arithmetic for the loss and explicit LP size. -/
noncomputable section
namespace SantaClaus
open Complexity ExchangeTree
variable {n h c : Word → ℕ}

theorem unary_ceil_root (hn : UnaryFn n) (hh : UnaryFn h) (hp : ∀ z, 0 < h z) :
    UnaryFn (fun z => ⌈(n z : ℝ) ^ (1 / (h z : ℝ))⌉₊) := by
  have test := FPPred.le hn.lift (UnaryFn.index.powMin hh.lift hn.lift)
  apply ((hn.add (UnaryFn.const 1)).find test).of_eq
  intro z
  have hle := (depth_root_le_iff (n z) (h z) (n z) (hp z)).2 (Nat.le_self_pow (hp z).ne' _)
  apply (List.findIdx_eq (by simp only [List.length_range]; omega)).mpr
  constructor
  · simp only [pairFst_pair,pairSnd_pair,List.getElem_range,List.length_replicate,
      decide_eq_true_eq,le_min_iff,le_refl,and_true,← depth_root_le_iff _ _ _ (hp z)]
  · intro j hj
    simp only [pairFst_pair,pairSnd_pair,List.getElem_range,List.length_replicate,
      decide_eq_false_iff_not,le_min_iff,le_refl,and_true,← depth_root_le_iff _ _ _ (hp z)]
    exact hj.not_ge

theorem unary_loss (hn : UnaryFn n) (hh : UnaryFn h) (hp : ∀ z, 0 < h z) :
    UnaryFn (fun z => lossSC (n z) (h z)) := by
  have hl : UnaryFn (fun z => roundsLog (n z)) := by
    simp only [roundsLog_eq]
    exact (UnaryFn.const 2).clog ((UnaryFn.const 2).mul hn)
  have hk := (UnaryFn.const 256).mul
    ((((UnaryFn.const 2).mul hl).add hh).add (UnaryFn.const 10))
  exact ((UnaryFn.const 4).mul (unary_ceil_root hn hh hp)).max
    (((UnaryFn.const (2^16)).mul hk).mul (((UnaryFn.const 4).mul hl).pow_const 2))

theorem count_clip (n c k : ℕ) :
    min (Layout.count n (k+1)) c = min (min (Layout.count n k) c * n + 1) c := by
  rw [Layout.count]
  by_cases hu : Layout.count n k ≤ c
  · rw [min_eq_left hu]
  rw [min_eq_right (le_of_lt (not_le.mp hu))]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n; rfl
  have hc : c ≤ c * n := by simpa using Nat.mul_le_mul_left c hn
  have hb := Nat.mul_le_mul_right n (le_of_lt (not_le.mp hu))
  rw [min_eq_right (by omega : c ≤ Layout.count n k * n + 1),
    min_eq_right (by omega : c ≤ c * n + 1)]

theorem unary_node_count (hn : UnaryFn n) (hh : UnaryFn h) (hc : UnaryFn c) :
    UnaryFn (fun z => min (Layout.count (n z) (h z)) (c z)) := by
  exact unary_iteration (fun z i => min (Layout.count (n z) i) (c z))
    (fun z _ u => min (u * n z + 1) (c z)) hh hc
    ((UnaryFn.const 1).min hc)
    (fun _ _ _ _ hu hs => ((hu.mul (hn.comp hs)).add (UnaryFn.const 1)).min (hc.comp hs))
    (fun z i _ => count_clip _ _ _) (fun _ _ _ => min_le_right _ _)

end SantaClaus
