import SantaClaus.Algorithm.NodeTotal

/-! A deterministic product of pairs carries the sum of charges multiplied
by the load product. Indexing by list position preserves repeated labels. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)

theorem sum_positions {α : Type*} (L : List α) (f : α → ℝ) :
    ∑ i, f (L.get i) = (L.map f).sum := by
  have hh := congrArg (fun M : List α => (M.map f).sum) (List.ofFn_get L)
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] using hh

theorem prod_positions {α : Type*} (L : List α) (f : α → ℝ) :
    ∏ i, f (L.get i) = (L.map f).prod := by
  have hh := congrArg (fun M : List α => (M.map f).prod) (List.ofFn_get L)
  simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_apply] using hh

theorem moment_list (L : List (History s)) (g : Good s) :
    let W := (L.map (fun u => (charge T A u g : ℝ) / 4)).sum
    let B := (L.map (fun u => 1 + (d T A u g : ℝ) / 16)).prod
    (L.map (localMoment T A g)).prod = (B,W*B) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, zero_mul]
    rfl
  | cons u L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih]
    apply TrivSqZeroExt.ext
    · rfl
    · erw [DualNumber.snd_mul]
      simp only [localMoment,nodeMoment,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk]
      ring

theorem moment_positions (L : List (History s)) (g : Good s) :
    let W := ∑ i, (charge T A (L.get i) g : ℝ) / 4
    let B := loadMark Finset.univ (fun i => (d T A (L.get i) g : ℝ))
    (L.map (localMoment T A g)).prod = (B,W*B) := by
  intro W B
  unfold W B loadMark
  rw [sum_positions L (fun u => (charge T A u g : ℝ) / 4),
      prod_positions L (fun u => 1 + (d T A u g : ℝ) / 16)]
  exact moment_list T A L g

end SantaClaus
