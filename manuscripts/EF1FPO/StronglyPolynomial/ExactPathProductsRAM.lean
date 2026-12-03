import EF1FPO.StronglyPolynomial.ExactReplay
import EF1FPO.StronglyPolynomial.Exact
import EF1FPO.StronglyPolynomial.SignProductRAM
import EF1FPO.StronglyPolynomial.CeilingSize

/-! Native readout of all accepted tight path products. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open OAI.Optimization.LinearProgramming RAM RAM.Callable EF1FPO.V5RamSize

namespace EF1FPO.V5ExactPathProductsRAM

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) := V5SignProductRAM.Safe W
abbrev Eval (W : ℕ) := Block.Eval (Safe W)

structure Ports where
  s : ℕ
  a : ℕ
  count : ℕ
  directory : ℕ
  output : ℕ

def AddrOutside (a i : ℕ) : Prop := i < a ∨ a + 8 < i
def Outside (o k i : ℕ) : Prop := i < o ∨ o+k ≤ i

def header (R : Ports) (m : Mem) (i : ℕ) : ℕ := m.index (m.index R.directory+i)
def head (R : Ports) (m : Mem) (i : ℕ) : ℕ := m.index (header R m i)

structure Resident {n D : ℕ} (R : Ports) (m : Mem) (enc : Fin D → ℕ)
    (p : Fin n → List (Fin D)) (r : Fin D → ℚ) : Prop where
  count : m.index R.count = n
  countFree : AddrOutside R.a R.count
  dirRegFree : AddrOutside R.a R.directory
  outRegFree : AddrOutside R.a R.output
  dirFree : ∀ i : Fin n, AddrOutside R.a (m.index R.directory+i.val)
  headerFree : ∀ i : Fin n, AddrOutside R.a (header R m i.val)
  lengthFree : ∀ i : Fin n, AddrOutside R.a (header R m i.val+1)
  headHigh : ∀ i : Fin n, R.a+8 < head R m i.val
  length : ∀ i : Fin n, m.index (header R m i.val+1) = (p i).length
  names : ∀ (i : Fin n) (j : Fin (p i).length),
    m.index (head R m i.val+1+j.val) = enc (p i)[j.val]
  outHigh : R.s+5 < m.index R.output
  factorHigh : ∀ e, R.s+5 < enc e
  factorFree : ∀ e, Outside (m.index R.output) n (enc e)
  factors : ∀ e, m.data (enc e) = r e

def prepare (a : ℕ) : Block := Block.straight
  [.addrLoad (a+2) (a+3), .addrLoad a (a+2), .incr (a+2) (a+2), .addrLoad (a+1) (a+2), .incr a a]

def finish (s a : ℕ) : Block := Block.straight [.store (a+4) s, .incr (a+3) (a+3), .incr (a+4) (a+4)]
def row (R : Ports) : Block := .seq (prepare R.a)
  (.seq (V5SignProductRAM.product R.s R.a R.s R.a (R.a+1)) (finish R.s R.a))
def setup (R : Ports) : Block := Block.straight [.addrCopy (R.a+3) R.directory, .addrCopy (R.a+4) R.output]
def block (R : Ports) : Block := .seq (setup R) (.forRange (R.a+5) R.count (row R))
def fragment (R : Ports) : Fragment := .ofBlock (block R)
def cost (n K : ℕ) : ℕ := 4+n*(7*K+15)
def width (B K : ℕ) : ℕ := 3+2*(B*K)

structure Output {n D : ℕ} (R : Ports) (s t : Mem) (p : Fin n → List (Fin D)) (r : Fin D → ℚ) : Prop where
  values : ∀ i, t.data (s.index R.output+i.val) = ((p i).map r).prod
  dataFrame : ∀ j, j ≠ R.s → j ≠ R.s+2 → Outside (s.index R.output) n j → t.data j = s.data j
  indexFrame : ∀ j, AddrOutside R.a j → t.index j = s.index j

open Block.Eval

private theorem apart {a i j : ℕ} (hi : AddrOutside a i) (h₁ : a ≤ j) (h₂ : j ≤ a+8) : i ≠ j := by
  rcases hi with h | h <;> omega

private theorem outside_mono {o j k i : ℕ} (h : j ≤ k) (hi : Outside o k i) : Outside o j i := by
  rcases hi with hh | hh
  · exact .inl hh
  · exact .inr (by omega)

theorem prepare_correct {W a base h x l : ℕ} (m : Mem) (safe : Safe W m)
    (cursor : m.index (a+3) = base) (hd : m.index base = h)
    (hb : m.index h = x) (hl : m.index (h+1) = l)
    (hdF : AddrOutside a base) (hbF : AddrOutside a h) (hlF : AddrOutside a (h+1)) :
    ∃ t, Eval W (prepare a) m 5 t ∧ t.index a = x+1 ∧ t.index (a+1) = l ∧
      t.data = m.data ∧ (∀ j, j ≠ a → j ≠ a+1 → j ≠ a+2 → t.index j = m.index j) := by
  let u := m.putIndex (a+2) h
  let v := u.putIndex a x
  let w := v.putIndex (a+2) (h+1)
  let z := w.putIndex (a+1) l
  let t := z.putIndex a (x+1)
  have a₁ : Eval W (.op (.addrLoad (a+2) (a+3))) m 1 u := by
    simpa only [u,cursor,hd] using op_addrLoad (safe := Safe W) m (a+2) (a+3) safe safe
  have h2 : u.index (u.index (a+2)) = x := by
    have hne : h ≠ a+2 := apart hbF (by omega) (by omega)
    simp [u,hne,hb]
  have a₂ : Eval W (.op (.addrLoad a (a+2))) u 1 v := by
    simpa only [v,h2] using op_addrLoad (safe := Safe W) u a (a+2) safe safe
  have h3 : v.index (a+2) = h := by simp [v,u]
  have a₃ : Eval W (.op (.incr (a+2) (a+2))) v 1 w := by
    simpa only [w,h3] using op_incr (safe := Safe W) v (a+2) (a+2) safe safe
  have h4 : w.index (w.index (a+2)) = l := by
    have hne : h+1 ≠ a+2 := apart hlF (by omega) (by omega)
    have hna : h+1 ≠ a := apart hlF (by omega) (by omega)
    rw [show w.index (a+2) = h+1 from Memory.putIndex_same v (a+2) (h+1)]
    change (((m.putIndex (a+2) h).putIndex a x).putIndex (a+2) (h+1)).index (h+1) = l
    rw [Memory.putIndex_ne _ hne, Memory.putIndex_ne _ hna, Memory.putIndex_ne _ hne, hl]
  have a₄ : Eval W (.op (.addrLoad (a+1) (a+2))) w 1 z := by
    simpa only [z,h4] using op_addrLoad (safe := Safe W) w (a+1) (a+2) safe safe
  have h5 : z.index a = x := by simp [z,w,v]
  have a₅ : Eval W (.op (.incr a a)) z 1 t := by
    simpa only [t,h5] using op_incr (safe := Safe W) z a a safe safe
  refine ⟨t,a₁.seq (a₂.seq (a₃.seq (a₄.seq (a₅.seq (.skip safe))))),by simp [t],
    by simp [t,z],rfl,?_⟩
  intro j h₁ h₂ h₃
  simp [t,z,w,v,u,h₁,h₂,h₃]

theorem block_correct {n D H K W : ℕ} (R : Ports) (m : Mem) (p : Fin n → List (Fin D))
    (enc : Fin D → ℕ) (r : Fin D → ℚ) (hmem : Resident R m enc p r) (safe : Safe W m)
    (hl : ∀ i, (p i).length ≤ K) (small : ∀ e, Height H (r e)) (wide : width H K ≤ W) :
    ∃ t k, k ≤ cost n K ∧ Eval W (block R) m k t ∧ Output R m t p r := by
  let a := R.a
  let s := R.s
  let o := m.index R.output
  let di := m.index R.directory
  let u := m.putIndex (a+3) di
  let v := u.putIndex (a+4) o
  have init₁ : Eval W (.op (.addrCopy (a+3) R.directory)) m 1 u :=
    op_addrCopy (safe := Safe W) m _ _ safe safe
  have init₂ : Eval W (.op (.addrCopy (a+4) R.output)) u 1 v := by
    have h : u.index R.output = o := Memory.putIndex_ne _ (apart hmem.outRegFree (by omega) (by omega)) _
    simpa only [h] using op_addrCopy (safe := Safe W) u (a+4) R.output safe safe
  have init : Eval W (setup R) m 2 v := init₁.seq (init₂.seq (.skip safe))
  let I (j : ℕ) (t : Mem) := Safe W t ∧ t.index (a+5)=j ∧ t.index (a+3)=di+j ∧ t.index (a+4)=o+j ∧
    (∀ i : Fin n, i.val<j → t.data (o+i.val) = ((p i).map r).prod) ∧
    (∀ i, i≠s → i≠s+2 → Outside o j i → t.data i=m.data i) ∧
    ∀ i, AddrOutside a i → t.index i=m.index i
  have hI₀ : I 0 (v.putIndex (a+5) 0) := by
    refine ⟨safe, by simp, by simp [v,u],
      by simp [v], ?_, ?_, ?_⟩
    · intro i hi; omega
    · intro i _ _ _; rfl
    · intro i hi
      have h₁ : i≠a+3 := apart hi (by omega) (by omega)
      have h₂ : i≠a+4 := apart hi (by omega) (by omega)
      have h₃ : i≠a+5 := apart hi (by omega) (by omega)
      simp [v,u,h₁,h₂,h₃]
  have stepI (j : ℕ) (t : Mem) (h : I j t) : Safe W t ∧ t.index (a+5)=j ∧ t.index R.count=n :=
    ⟨h.1,h.2.1,(h.2.2.2.2.2.2 _ hmem.countFree).trans hmem.count⟩
  have body (j : ℕ) (hj : j < n) (t : Mem) (h : I j t) :
      ∃ z ticks, ticks ≤ 7*K+12 ∧ Eval W (row R) t ticks z ∧ I (j+1) (z.putIndex (a+5) (z.index (a+5)+1)) := by
    let i : Fin n := ⟨j,hj⟩
    let hd := header R m j
    let base := head R m j
    let xs := (p i).map r
    obtain ⟨hs,hcnt,hdir,hout,written,df,af⟩ := h
    have dirFree : AddrOutside a (di+j) := hmem.dirFree i
    have hdrFree : AddrOutside a hd := hmem.headerFree i
    have lenFree : AddrOutside a (hd+1) := hmem.lengthFree i
    have hdi : t.index (di+j)=hd := af _ dirFree
    have hbase : t.index hd=base := af _ hdrFree
    have hlen : t.index (hd+1)=xs.length := (af _ lenFree).trans (by simpa [xs,hd] using hmem.length i)
    obtain ⟨x,rx,xb,xl,xd,xi⟩ := prepare_correct t hs hdir hdi hbase hlen dirFree hdrFree lenFree
    have xf (j' : ℕ) (hA : AddrOutside a j') : x.index j'=m.index j' :=
      (xi _ (apart hA (by omega) (by omega)) (apart hA (by omega) (by omega))
        (apart hA (by omega) (by omega))).trans (af _ hA)
    have hfdata (e : Fin D) : x.data (enc e) = r e := by
      rw [show x.data (enc e) = t.data (enc e) from congrFun xd _]
      have hHi : s+5 < enc e := hmem.factorHigh e
      exact (df _ (by omega) (by omega) (outside_mono hj.le (hmem.factorFree e))).trans (hmem.factors e)
    have above : a+8 < base := hmem.headHigh i
    have sparse : V5SignProductRAM.Sparse s a a (a+1) xs x := by
      refine ⟨xl,by rw [xb]; omega,?_⟩
      intro k hk
      have hkl : k < (p i).length := by simpa [xs] using hk
      have he : x.index (x.index a+k) = enc (p i)[k] := by
        rw [xb,xf _ (.inr (by omega))]
        exact hmem.names i ⟨k,hkl⟩
      rw [he]
      exact ⟨hmem.factorHigh _,by simpa [xs] using hfdata ((p i)[k])⟩
    have hlenK : xs.length ≤ K := by simpa [xs] using hl i
    have sw : 3+2*(H*xs.length) ≤ W :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H hlenK)) 3).trans wide
    have sf : ∀ v ∈ xs, Height H v := by
      intro v hv
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
      exact small e
    obtain ⟨y,ry,yval,yd,yi⟩ := V5SignProductRAM.product_correct s a s a (a+1) H W xs x
      (.inl rfl) (by omega) (by omega) rx.safe_end sparse sf sw
    have yi' (b : ℕ) (h₀ : b ≠ a) (h₁ : b ≠ a+1) (h₂ : b ≠ a+2)
        (lo : b<a+6 ∨ a+8<b) : y.index b=t.index b := (yi _ lo).trans (xi _ h₀ h₁ h₂)
    have ydir : y.index (a+3)=di+j := (yi' _ (by omega) (by omega) (by omega) (.inl (by omega))).trans hdir
    have yo : y.index (a+4)=o+j := (yi' _ (by omega) (by omega) (by omega) (.inl (by omega))).trans hout
    have ycnt : y.index (a+5)=j := (yi' _ (by omega) (by omega) (by omega) (.inl (by omega))).trans hcnt
    let y₁ := y.putData (o+j) xs.prod
    let y₂ := y₁.putIndex (a+3) (di+j+1)
    let z := y₂.putIndex (a+4) (o+j+1)
    have sy : Safe W y := ry.safe_end
    have sy₁ : Safe W y₁ := fun k => by
      by_cases h : k = o+j
      · subst k; simpa only [y₁,Memory.putData_same,yval] using sy s
      · simpa only [y₁,Memory.putData_ne _ h] using sy k
    have rstore : Eval W (.op (.store (a+4) s)) y 1 y₁ := by
      simpa only [y₁,yo,yval] using op_store (safe := Safe W) y (a+4) s sy
        (show Safe W (y.putData (y.index (a+4)) (y.data s)) by rw [yo,yval]; exact sy₁)
    have e₂ : y₁.index (a+3)+1 = di+j+1 := by simp [y₁,ydir]
    have ridx₁ : Eval W (.op (.incr (a+3) (a+3))) y₁ 1 y₂ := by
      simpa only [y₂,e₂] using op_incr (safe := Safe W) y₁ (a+3) (a+3) sy₁ sy₁
    have e₃ : y₂.index (a+4)+1 = o+j+1 := by simp [y₂,y₁,yo]
    have ridx₂ : Eval W (.op (.incr (a+4) (a+4))) y₂ 1 z := by
      simpa only [z,e₃] using op_incr (safe := Safe W) y₂ (a+4) (a+4) sy₁ sy₁
    have finishRun : Eval W (finish s a) y 3 z := rstore.seq (ridx₁.seq (ridx₂.seq (.skip sy₁)))
    refine ⟨z,5+((7*xs.length+4)+3),by omega,rx.seq (ry.seq finishRun),sy₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
      rw [show z.index (a+5)=j by
        simp [z,y₂,y₁,ycnt]]
    · simp [z,y₂,Nat.add_assoc]
    · simp [z,Nat.add_assoc]
    · intro i' hi'
      by_cases he : i'.val=j
      · have ee : i'=i := Fin.ext he
        subst i'
        simp [z,y₂,y₁,i,xs]
      · have ne : o+i'.val≠o+j := by omega
        have ho : s+5 < o := hmem.outHigh
        change y₁.data (o+i'.val) = _
        rw [Memory.putData_ne _ ne,yd _ (by omega) (by omega),show x.data (o+i'.val)=t.data (o+i'.val) from congrFun xd _]
        exact written _ (by omega)
    · intro b h₀ h₂ hOut
      have hp : b≠o+j := by rcases hOut with h | h <;> omega
      change y₁.data b = _
      rw [Memory.putData_ne _ hp,yd _ h₀ h₂,show x.data b=t.data b from congrFun xd _]
      exact df _ h₀ h₂ (outside_mono (Nat.le_succ j) hOut)
    · intro b ho
      have r5 : b≠a+5 := apart ho (by omega) (by omega)
      have r4 : b≠a+4 := apart ho (by omega) (by omega)
      have r3 : b≠a+3 := apart ho (by omega) (by omega)
      have lo : b<a+6 ∨ a+8<b := by rcases ho with h | h; exact .inl (by omega); exact .inr h
      simpa [z,y₂,y₁,r5,r4,r3] using (yi' _ (apart ho (by omega) (by omega))
        (apart ho (by omega) (by omega)) (apart ho (by omega) (by omega)) lo).trans (af _ ho)
  obtain ⟨t,k,hk,run,ht⟩ := forRange_invariant (safe := Safe W) (body := row R)
    (a+5) R.count n (7*K+12) I v safe hI₀ stepI body
  obtain ⟨_,_,_,_,res,df,af⟩ := ht
  have hk' : k ≤ n*(7*K+15)+2 := by simpa only [Nat.add_assoc] using hk
  exact ⟨t,2+k,by unfold cost; omega,init.seq run,⟨fun i => res i i.isLt,df,af⟩⟩

theorem empty_output {n D : ℕ} {R : Ports} {s t : Mem} {p : Fin n → List (Fin D)} {r : Fin D → ℚ}
    (h : Output R s t p r) (i : Fin n) (he : p i = []) : t.data (s.index R.output+i.val) = 1 := by
  simp [h.values i,he]

theorem fixedAccess (R : Ports) : Fragment.FixedAccess (fragment R) := by
  unfold fragment
  infer_instance

theorem cost_bound (n D : ℕ) : cost n n ≤ RAM.polyBound 26 2 (n+D) := by
  have h : n^2 ≤ (n+D)^2 := Nat.pow_le_pow_left (by omega) _
  have e : (n+D+1)^2 = (n+D)^2+2*(n+D)+1 := by ring
  unfold cost RAM.polyBound
  rw [e]
  have b : n*(7*n+15) = 7*n^2+15*n := by ring
  rw [b]
  omega

theorem width_ceiling {K X : ℕ} (h : K ≤ X) :
    width (V5CeilingSize.size X) K ≤ 3+256*X^6 := by
  unfold width V5CeilingSize.size
  calc
    _ ≤ 3 + 2 * (128 * X^5 * X) := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _
    _ = _ := by ring

theorem run_of_bits {n D B W : ℕ} (R : Ports) (m : Mem) (p : Fin n → List (Fin D))
    (enc : Fin D → ℕ) (r : Fin D → ℚ) (hmem : Resident R m enc p r) (safe : Safe W m)
    (hl : ∀ i, (p i).length ≤ n) (small : ∀ e, ratBits (r e) ≤ B) (wide : width B n ≤ W) :
    ∃ t, (fragment R).Run (fun q => ratBits q ≤ W) m (RAM.polyBound 26 2 (n+D)) t ∧ Output R m t p r := by
  obtain ⟨t,k,hk,rr,ho⟩ := block_correct R m p enc r hmem safe hl (fun e => height_of_ratBits (small e)) wide
  exact ⟨t,(Fragment.Run.ofBlock rr).mono (hk.trans (cost_bound n D)),ho⟩

theorem grid_leaf_bits {I : Instance} {D B : ℕ} {f : V5Forest.Factors I} {T X Y : I.Agent → ℚ}
    (h : V5CeilingSize.Scalars B f T X Y) (decode : Fin D → V5Grid.Solver.Primitive I) :
    ∀ e, ratBits (V5Grid.Solver.primitiveValue I (V5CeilingSize.center f T) f.phi (decode e)) ≤ B :=
  fun e => h.gridLeaves (decode e)

theorem decision_leaf_bits {I : Instance} {D B : ℕ} {f : V5Forest.Factors I} {T X Y : I.Agent → ℚ}
    (h : V5CeilingSize.Scalars B f T X Y) (r : Fin D → ℚ)
    (primitive : ∀ e, V5CeilingSize.DecisionPrimitive f (r e)) : ∀ e, ratBits (r e) ≤ B :=
  fun e => h.ordinaryLeaves (r e) (primitive e)

theorem run_replay {n D B W : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (R : Ports) (m : Mem) (p : Fin n → List (Fin D)) (enc : Fin D → ℕ) (r short : Fin D → ℚ)
    (hmem : Resident R m enc p r) (safe : Safe W m) (hl : ∀ i, (p i).length ≤ n)
    (small : ∀ e, ratBits (r e) ≤ B) (wide : width B n ≤ W) (positive : ∀ e, 0 < r e)
    (trial : G.Greatest (fun e => (short e : ℝ)) (V5SolverLimit.pathSums p (fun e => (short e : ℝ))))
    (agrees : ∀ a, V5SignSearch.Bounded (2*n+2) a →
      V5SignSearch.sign r a = compare 0 (V5SignSearch.rationalDot a short)) :
    ∃ t, (fragment R).Run (fun q => ratBits q ≤ W) m (RAM.polyBound 26 2 (n+D)) t ∧
      Output R m t p r ∧
      G.Greatest (V5SignSearch.logs r) (V5SolverLimit.pathSums p (V5SignSearch.logs r)) ∧
      ∀ i : Fin n, (t.data (m.index R.output+i.val) : ℝ) =
        Real.exp (V5SolverLimit.pathSums p (V5SignSearch.logs r) i) := by
  obtain ⟨t,rr,hout⟩ := run_of_bits R m p enc r hmem safe hl small wide
  obtain ⟨great,exp⟩ := V5ExactReplay.exact_of_symbolic_replay G p n r short positive hl trial agrees
  refine ⟨t,rr,hout,great,fun i => ?_⟩
  rw [hout.values i]
  exact (exp i).symm

theorem run_accepted {n D B W : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (R : Ports) (m : Mem) (enc : Fin D → ℕ) (r : Fin D → ℚ) (out : V5Exact.Output n D)
    (correct : V5Exact.Correct G r out) (hmem : Resident R m enc out.paths r)
    (safe : Safe W m) (small : ∀ e, ratBits (r e) ≤ B) (wide : width B n ≤ W) :
    ∃ t, (fragment R).Run (fun q => ratBits q ≤ W) m (RAM.polyBound 26 2 (n+D)) t ∧
      Output R m t out.paths r ∧
      (∀ i : Fin n, t.data (m.index R.output+i.val) = out.products i) ∧
      G.Greatest (V5SignSearch.logs r) (V5SolverLimit.pathSums out.paths (V5SignSearch.logs r)) ∧
      ∀ i : Fin n, (t.data (m.index R.output+i.val) : ℝ) =
        Real.exp (V5SolverLimit.pathSums out.paths (V5SignSearch.logs r) i) := by
  obtain ⟨t,rr,ho⟩ := run_of_bits R m out.paths enc r hmem safe correct.pathLength small wide
  have eq (i : Fin n) := (ho.values i).trans (correct.product_eq i).symm
  exact ⟨t,rr,ho,eq,correct.greatest,fun i => by rw [eq i]; exact (correct.exp_eq i).symm⟩

end EF1FPO.V5ExactPathProductsRAM
