import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedDenseTable
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedBitGraph
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedCompressionGraph

/-! Exact interpretation of the dimension-only word machine on original signed rational rows. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedBitGraphCorrect
open BivaluedSolution
variable {n m : ℕ}

def packet (v : Fin n → Fin m → ℚ) : BivaluedBitQuery.Input :=
  (n,m,BivaluedDenseTable.encode (n+m+2) (BivaluedDenseTable.flat v))

private theorem map_range {α : Type} (k : ℕ) (f : ℕ → α) :
    (List.range k).map f = (List.finRange k).map (fun a => f a.val) := by
  apply List.ext_getElem <;> simp

theorem read_correct (v : Fin n → Fin m → ℚ)
    (q : BivaluedDenseTable.Query (n*m) (n+m+2)) :
    BivaluedBitQuery.flag (packet v,q.1.val,q.2.1.val,q.2.2.1.val,q.2.2.2.1.val,q.2.2.2.2.val) =
      BivaluedDenseTable.read (packet v).2.2 q := by
  rcases q with ⟨a,b,c,d,s⟩
  simp only [BivaluedBitQuery.flag, List.headD_eq_head?_getD, List.head?_drop,BivaluedDenseTable.read]
  congr 2
  let N := n*m
  let len := 2*(n+m+2)+1
  change (((a.val*N+b.val)*N+c.val)*N+d.val)*len+s.val =
    s.val+len*d.val+(N*len)*c.val+(N*(N*len))*b.val+(N*(N*(N*len)))*a.val
  ring

private theorem no_true (xs : List Bool) :
    decide (xs.length ≤ BivaluedBitExtrema.firstIndex xs) = xs.all (!·) := by
  change decide (xs.length ≤ xs.findIdx id) = xs.all (!·)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro h
    exact List.findIdx_eq_length.mp (le_antisymm (List.findIdx_le_length ..) h)
  · intro h
    exact (List.findIdx_eq_length.mpr h).ge

private theorem first_fin (hm : 0 < m) (f : Fin m → Bool) :
    (let i := BivaluedBitExtrema.firstIndex ((List.finRange m).map f)
     if m ≤ i then 0 else i) = (((List.finRange m).find? f).getD ⟨0,hm⟩).val := by
  simp only [BivaluedBitExtrema.firstIndex,List.findIdx_map,Function.comp_def,id, List.find?_eq_getElem?_findIdx]
  by_cases h : (List.finRange m).findIdx f < m
  · have h' : (List.finRange m).findIdx f < (List.finRange m).length := by simpa using h
    simp [Nat.not_le.mpr h, List.getElem?_eq_getElem h']
  · have h' : (List.finRange m).length ≤ (List.finRange m).findIdx f := by simpa using Nat.le_of_not_gt h
    simp [Nat.le_of_not_gt h,List.getElem?_eq_none h']

theorem select_correct (v : Fin n → Fin m → ℚ) (hm : 0 < m) (i : Fin n) (top : Bool) :
    BivaluedBitExtrema.select top (packet v,i.val) =
      (BivaluedDenseTable.select (n+m+2) (packet v).2.2 hm i top).val := by
  let r := n+m+2
  let bits := (packet v).2.2
  let addr (g : Fin m) := finProdFinEquiv (i,g)
  let good (g : Fin m) := (List.finRange m).all fun h =>
    !(if top then BivaluedDenseTable.rawLT r bits (addr g) (addr h)
      else BivaluedDenseTable.rawLT r bits (addr h) (addr g))
  have compare (h g : Fin m) : BivaluedBitExtrema.better top (h.val,g.val,packet v,i.val) =
      (if top then BivaluedDenseTable.rawLT r bits (addr g) (addr h)
       else BivaluedDenseTable.rawLT r bits (addr h) (addr g)) := by
    cases top with
    | false =>
      simpa [BivaluedBitExtrema.better,BivaluedDenseTable.rawLT,BivaluedDenseTable.zero,
        packet, bits,r,addr,finProdFinEquiv, Nat.mul_comm,Nat.add_comm] using
        read_correct v (addr h,addr h,addr g,addr g,BivaluedDenseTable.zero r)
    | true =>
      simpa [BivaluedBitExtrema.better,BivaluedDenseTable.rawLT,BivaluedDenseTable.zero,
        packet,bits,r,addr,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using
        read_correct v (addr g,addr g,addr h,addr h,BivaluedDenseTable.zero r)
  have possible (g : Fin m) : BivaluedBitExtrema.possible top (g.val,packet v,i.val)=good g := by
    let qs := (List.finRange m).map fun h => BivaluedBitExtrema.better top (h.val,g.val,packet v,i.val)
    have len : qs.length=m := by simp [qs]
    change decide (m ≤ BivaluedBitExtrema.firstIndex ((List.range m).map _)) = good g
    rw [map_range]
    change decide (m ≤ BivaluedBitExtrema.firstIndex qs) = _
    rw [← len,no_true]
    simp [qs,good,List.all_map,compare,Function.comp_def]
  change (let j := BivaluedBitExtrema.firstIndex ((List.range m).map _)
          if m ≤ j then 0 else j) = _
  rw [map_range]
  simp only [possible]
  change (if m ≤ BivaluedBitExtrema.firstIndex ((List.finRange m).map good) then 0
    else BivaluedBitExtrema.firstIndex ((List.finRange m).map good)) =
    (((List.finRange m).find? good).getD ⟨0,hm⟩).val
  exact first_fin hm good

private theorem threshold_read (v : Fin n → Fin m → ℚ) (hm : 0 < m) (i j : Fin n)
    (s : Fin (2*(n+m+2)+1)) :
    BivaluedBitGraph.threshold (s.val,i.val,j.val,packet v) =
      BivaluedDenseTable.strict (packet v).2.2 hm i j s := by
  let addr (k : Fin n) (top : Bool) := finProdFinEquiv
    (k,BivaluedDenseTable.select (n+m+2) (packet v).2.2 hm k top)
  have h := read_correct v (addr i false,addr i true,addr j false,addr j true,s)
  simp only [BivaluedBitGraph.threshold, select_correct v hm, BivaluedDenseTable.strict]
  simpa [addr,packet,finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using h

private theorem flat_range {α : Type} (k : ℕ) (f : ℕ → List α) :
    (List.range k).flatMap f = (List.finRange k).flatMap (fun a => f a.val) := by
  simp only [List.flatMap_def,map_range]

private theorem graph_eq (v : Fin n → Fin m → ℚ) (hm : 0 < m) :
    BivaluedBitGraph.graph (packet v) =
    BivaluedBellmanCompression.graph (BivaluedCompressionGraph.arcs
      (BivaluedDenseTable.weak (n:=n) (r:=n+m+2) (packet v).2.2 hm)
      (BivaluedDenseTable.strict (n:=n) (r:=n+m+2) (packet v).2.2 hm)) := by
  let r := n+m+2
  let x := packet v
  let flagW := BivaluedDenseTable.weak (n:=n) (r:=r) x.2.2 hm
  let flagS := BivaluedDenseTable.strict (n:=n) (r:=r) x.2.2 hm
  let fmt (z : Fin n × ℤ) : OAI.Optimization.LinearProgramming.PriceGame.Market.GridMachine.Table.Arc :=
    ((z.1.val,z.2),0)
  have atArc (j i : Fin n) (s : Fin (2*r+1)) : BivaluedBitGraph.arc (s.val,i.val,j.val,x) =
      fmt (if flagW i j s then (i,((n+1:ℕ):ℤ)*BivaluedCompressionGraph.offset s +
        if flagS i j s then 1 else 0) else (j,0)) := by
    have rev : 2*r-s.val = s.rev.val := by simp only [Fin.rev]; omega
    change (if !BivaluedBitGraph.threshold (2*r-s.val,j.val,i.val,x) then _ else _) = _
    rw [rev,threshold_read v hm,threshold_read v hm]
    change (if flagW i j s then _ else _) = _
    cases h : flagW i j s <;> simp [h,fmt,x,BivaluedBitGraph.radius,packet,r,BivaluedCompressionGraph.offset,flagS] <;> split_ifs <;> simp_all
  change (List.range n).map _ = List.ofFn _
  rw [map_range,List.ofFn_eq_map]
  apply List.map_congr_left
  intro j _
  apply congrArg (fun t => ((0:ℤ),(((j.val,0),0))::t))
  change (List.range n).flatMap (fun i => (List.range (2*r+1)).map (fun s => BivaluedBitGraph.arc (s,i,j.val,x))) =
    (BivaluedCompressionGraph.arcs flagW flagS j).map fmt
  rw [flat_range,BivaluedCompressionGraph.arcs,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [map_range,List.map_map]
  exact List.map_congr_left (fun s _ => atArc j i s)

theorem labels_correct (v : Fin n → Fin m → ℚ) (hm : 0 < m) (i : Fin n) :
    (BivaluedBitGraph.labels (packet v)).getD i.val 0 =
      (BivaluedCostCompression.compress (fun j => rowLow v j/gap v j) (n+m+2) i : ℤ) := by
  let r := n+m+2
  let w := BivaluedDenseTable.weak (n:=n) (r:=r) (packet v).2.2 hm
  let s := BivaluedDenseTable.strict (n:=n) (r:=r) (packet v).2.2 hm
  let edges := BivaluedCompressionGraph.arcs w s
  let t (j : Fin n) := rowLow v j / gap v j
  have w_ok (i j : Fin n) (k : Fin (2*r+1)) := (BivaluedDenseTable.threshold_flags (r:=r) v hm i j k).2
  have s_ok (i j : Fin n) (k : Fin (2*r+1)) := (BivaluedDenseTable.threshold_flags (r:=r) v hm i j k).1
  unfold BivaluedBitGraph.labels
  rw [graph_eq v hm]
  let score : OAI.Optimization.LinearProgramming.PriceGame.Market.GridMachine.Table.Item → ℤ := fun a => a.1.1
  change (List.map score _).getD i.val (score OAI.Optimization.LinearProgramming.PriceGame.Market.GridMachine.Table.zeroItem) = _
  let result := OAI.Optimization.LinearProgramming.PriceGame.Market.GridMachine.Table.solve
    (n*BivaluedCostCompression.bound n r,BivaluedBellmanCompression.graph edges)
  let zero := OAI.Optimization.LinearProgramming.PriceGame.Market.GridMachine.Table.zeroItem
  change (result.map score).getD i.val (score zero) = _
  calc
    _ = score (result.getD i.val zero) := List.getD_map (l:=result) (n:=i.val) (d:=zero) score
    _ = _ := ?_
  exact (BivaluedBellmanCompression.score_after edges (n*BivaluedCostCompression.bound n r) i).trans
    (BivaluedCompressionGraph.compressed_labels t w s w_ok s_ok i)

end FairDivision.FE.MixedManna.Interval.BivaluedBitGraphCorrect
