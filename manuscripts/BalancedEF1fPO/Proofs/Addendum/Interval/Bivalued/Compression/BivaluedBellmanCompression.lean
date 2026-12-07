import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedCostCompression
import OAI.Optimization.LinearProgramming.PriceGame.MarketBitStackTable

/-! Projection of the released bit-stack Bellman controller onto integer row offsets. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedBellmanCompression
open OAI.Optimization.LinearProgramming.PriceGame.Market GridMachine GridMachine.Table

abbrev Edges (n : ℕ) := Fin n → List (Fin n × ℤ)

def graph {n : ℕ} (edges : Edges n) : Graph := List.ofFn fun j =>
  (0,((j.val,0),0)::(edges j).map (fun a => ((a.1.val,a.2),0)))

def step {n : ℕ} (edges : Edges n) (x : Fin n → ℤ) (j : Fin n) : ℤ :=
  (edges j).foldl (fun v a => max v (x a.1+a.2)) (max 0 (x j))

def offsets {n : ℕ} (edges : Edges n) : ℕ → Fin n → ℤ
  | 0 => fun _ => 0
  | k+1 => step edges (offsets edges k)

private theorem winner_score (a b : Item) : (winner (a,b)).1.1 = max a.1.1 b.1.1 := by
  unfold winner improves
  split
  · apply (max_eq_right _).symm
    simp_all only [decide_eq_true_eq]
    omega
  · apply (max_eq_left _).symm
    simp_all only [decide_eq_true_eq]
    omega

private theorem fold_map {α : Type} (xs : List α) (f : α → Item) (acc : Item) :
    ((xs.map f).foldl (fun a b => winner (a,b)) acc).1.1 =
      xs.foldl (fun v a => max v (f a).1.1) acc.1.1 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.foldl_cons,ih,winner_score]

private theorem from_neighbor {n : ℕ} (xs : List Item) (x : Fin n → ℤ)
    (hx : ∀ i : Fin n, (xs.getD i.val zeroItem).1.1=x i) (j : Fin n) (w : ℤ) :
    (extend (xs,((j.val,w),0))).1.1=x j+w := by
  simpa only [extend,neighbor,nextKey,List.headD_eq_head?_getD,List.head?_drop,
    List.getD_eq_getElem?_getD] using congrArg (·+w) (hx j)

private theorem layer_score {n : ℕ} (edges : Edges n) (xs : List Item) (x : Fin n → ℤ)
    (hx : ∀ i : Fin n, (xs.getD i.val zeroItem).1.1=x i) (j : Fin n) :
    ((layer (graph edges,xs)).getD j.val zeroItem).1.1=step edges x j := by
  let arcs := fun a : Fin n × ℤ => ((a.1.val,a.2),0)
  let first := extend (xs,((j.val,0),0))
  have ffirst : first.1.1=x j := by simpa [first] using from_neighbor xs x hx j 0
  let f (a : Fin n × ℤ) := extend (xs,arcs a)
  have score (a : Fin n × ℤ) : (f a).1.1=x a.1+a.2 := from_neighbor xs x hx a.1 a.2
  have nth : (layer (graph edges,xs)).getD j.val zeroItem =
      rowResult (xs,(0,((j.val,0),0)::(edges j).map arcs)) := by
    simp [layer,graph,List.map_ofFn,List.getD_eq_getElem,arcs,Function.comp_def]
  rw [nth]
  change (((((j.val,0),0)::(edges j).map arcs).map (fun a => extend (xs,a))).foldl
    (fun a b => winner (a,b)) zeroItem).1.1 = _
  simp only [List.map_cons,List.foldl_cons,List.map_map]
  change (((edges j).map f).foldl (fun a b => winner (a,b)) (winner (zeroItem,first))).1.1 = _
  rw [fold_map,winner_score,ffirst]
  simp only [score,zeroItem,step]

theorem score_after {n : ℕ} (edges : Edges n) (k : ℕ) (j : Fin n) :
    ((solve (k,graph edges)).getD j.val zeroItem).1.1 = offsets edges k j := by
  have fixed (i : ℕ) : ((update^[i]) (graph edges,(graph edges).map start)).1 = graph edges := by
    induction i with
    | zero => rfl
    | succ i ih => simpa [Function.iterate_succ_apply',update] using ih
  induction k generalizing j with
  | zero =>
    simp [solve,graph,List.map_ofFn,List.getD_eq_getElem,Function.comp_def,start,offsets]
  | succ k ih =>
    have result := layer_score edges (solve (k,graph edges)) (offsets edges k) ih j
    have pair : (update^[k]) (graph edges,(graph edges).map start) = (graph edges,solve (k,graph edges)) :=
      Prod.ext (fixed k) rfl
    change ((solve (k+1,graph edges)).getD j.val zeroItem).1.1=step edges (offsets edges k) j
    have last : solve (k+1,graph edges)=layer (graph edges,solve (k,graph edges)) := by
      exact (show solve (k+1,graph edges)=layer ((update^[k]) (graph edges,(graph edges).map start)) by
        simp [solve,Function.iterate_succ_apply',update]).trans (congrArg layer pair)
    rw [last]
    exact result

end FairDivision.FE.MixedManna.Interval.BivaluedBellmanCompression
