import EF1FPO.StronglyPolynomial.RoundLeafDriverRAM
import EF1FPO.StronglyPolynomial.RoundLeafABI

/-! Concrete native leaf passes, using the independently audited scanner and updater. -/
set_option autoImplicit false

namespace EF1FPO.V5RoundLeafDriverNative

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open RoundData (Packed)
open RoundKernel (Roster owner start leafOutput)
open V5RoundLeafDriverRAM

structure Room (d : Packed) (W : ℕ) : Prop where
  zero : ratBits 0 ≤ W
  one : ratBits 1 ≤ W
  label : ∀ i ≤ d.agents, ratBits (i : ℚ) ≤ W
  spending : ∀ (xs : List ℕ) (i k : ℕ), k ≤ d.goods →
    ratBits (V5RoundLeafUpdateRAM.spentPrefix d xs i k) ≤ W

def selector (upper : Bool) : Fragment :=
  if upper then V5RoundLeafScanRAM.fragment false
  else (V5RoundLeafScanRAM.fragment true).seq
    ((Fragment.ofBlock (.op (.addrConst 63 1))).seq
      (Fragment.branch (.addrLT 25 63) (V5RoundLeafScanRAM.fragment false) (Fragment.ofBlock .skip)))

def selectCost (d : Packed) : ℕ := V5RoundLeafScanRAM.cost true d + V5RoundLeafScanRAM.cost false d + 3

def leafCode (upper : Bool) : Fragment := (selector upper).seq (V5RoundLeafUpdateRAM.fragment upper)
def stepCost (d : Packed) : ℕ := selectCost d + V5RoundLeafUpdateRAM.cost d.agents d.goods

def fragment : Fragment := both (V5RoundLeafUpdateRAM.initFragment false) (leafCode false)
  (V5RoundLeafUpdateRAM.initFragment true) (leafCode true)

def cost (d : Packed) : ℕ :=
  bothCost d (V5RoundLeafUpdateRAM.initCost d.agents d.goods) (stepCost d)
    (V5RoundLeafUpdateRAM.initCost d.agents d.goods) (stepCost d)

def PriceBase (d : Packed) (b : Bases) : Prop :=
  b.repair.prices = V5RoundPriceRAM.priceAddr d.agents d.goods 0


local instance (upper : Bool) : (V5RoundLeafUpdateRAM.fragment upper).FixedAccess := by
  unfold V5RoundLeafUpdateRAM.fragment
  infer_instance
local instance (upper : Bool) : (V5RoundLeafUpdateRAM.initFragment upper).FixedAccess := by
  unfold V5RoundLeafUpdateRAM.initFragment
  infer_instance

instance (upper : Bool) : (selector upper).FixedAccess := by cases upper <;> simp [selector] <;> infer_instance
instance (upper : Bool) : (leafCode upper).FixedAccess := by unfold leafCode; infer_instance
instance : fragment.FixedAccess := by unfold fragment; infer_instance

private theorem prefix_eq (d : Packed) (xs : List ℕ) (i k : ℕ) :
    V5RoundLeafUpdateRAM.spentPrefix d xs i k = V5RoundRepairRAM.prefixSpend d xs i k := by
  change ((List.range k).map (fun g => if owner d xs g = i then RoundData.price d g else 0)).sum = _
  induction k with
  | zero => simp [V5RoundRepairRAM.prefixSpend]
  | succ j ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [V5RoundRepairRAM.prefixSpend, Finset.sum_range_succ]

theorem room_of_repair (d : Packed) (W : ℕ) (h : V5RoundRepairRAM.Room d W)
    (sentinel : ratBits (d.agents : ℚ) ≤ W) : Room d W := by
  refine ⟨h.1,h.2.1,?_,fun xs i k hk => by rw [prefix_eq]; exact h.2.2 xs i k hk⟩
  intro i hi
  apply le_trans _ sentinel
  have hl : i.log2 ≤ d.agents.log2 := by
    by_cases hi0 : i = 0
    · simp [hi0]
    · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hi0).2 (hi.trans_lt Nat.lt_log2_self))
  simpa only [ratBits,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast] using
    Nat.add_le_add_right (Nat.add_le_add_left hl 3) (Nat.log2 1)

private theorem active_high {d : Packed} {b : Bases} (g : Geometry d b) : 4 ≤ b.active := by
  have := g.priceHigh; have := g.priceEnd; omega

private theorem owner_high {d : Packed} {b : Bases} (g : Geometry d b) (upper : Bool) :
    b.active + d.agents ≤ current b upper := by
  have := g.activeEnd; have := g.coverEnd
  cases upper <;> dsimp [current] <;> omega

private theorem update_protected (j : ℕ) (h : Protected j) : j < 56 ∨ 64 ≤ j := by
  unfold Protected at h; rcases h with h | h | h <;> omega

private theorem scan_protected (j : ℕ) (h : Protected j) : V5RoundLeafScanRAM.protectedIndex j := by
  unfold Protected at h; unfold V5RoundLeafScanRAM.protectedIndex
  rcases h with h | h | h <;> omega

private theorem update_layout {d : Packed} {b : Bases} {upper : Bool} {s : Memory ℚ}
    (hbase : PriceBase d b) (g : Geometry d b) (h : Header d b upper s) :
    V5RoundLeafUpdateRAM.Layout d s := by
  have he : V5RoundLeafUpdateRAM.dataEnd d = markCell d d.agents 0 := rfl
  refine ⟨h.agents,h.goods,h.prices.trans hbase,?_,?_,?_⟩
  · rw [h.active,he]; exact g.markEnd
  · rw [h.owner,he]; exact g.markEnd.trans (Nat.le_trans (Nat.le_add_right ..) (owner_high g upper))
  · rw [h.active,h.owner]; exact .inl (owner_high g upper)

private theorem roster_as_update {d : Packed} {b : Bases} {upper : Bool} {r : Roster} {s : Memory ℚ}
    (h : Header d b upper s) (hr : RosterAt d b upper r s) : V5RoundLeafUpdateRAM.RosterInput d r s := by
  constructor
  · intro i hi; rw [h.active]; exact hr.1 i hi
  · intro j hj; rw [h.owner]; exact hr.2 j hj

private theorem roster_from_update {d : Packed} {b : Bases} {upper : Bool} {r : Roster} {s : Memory ℚ}
    (ha : s.index 52 = b.active) (ho : s.index 54 = current b upper)
    (hr : V5RoundLeafUpdateRAM.RosterInput d r s) : RosterAt d b upper r s := by
  constructor
  · intro i hi; rw [← ha]; exact hr.1 i hi
  · intro j hj; rw [← ho]; exact hr.2 j hj

theorem startSpec (upper : Bool) (d : Packed) (b : Bases) (W : ℕ) (hBase : PriceBase d b)
    (room : Room d W) : StartSpec upper d b (fun q => ratBits q ≤ W)
      (V5RoundLeafUpdateRAM.initFragment upper) (V5RoundLeafUpdateRAM.initCost d.agents d.goods) := by
  intro s g h _ safe seeds
  have seed (hu : upper = true) : ∀ i < d.goods,
      s.data (s.index 54+i) = (owner d (start true d).2 i : ℚ) := by
    intro i hi
    rw [h.owner, hu]
    exact seeds hu i hi
  obtain ⟨t,run,hro,indices,sent,frame⟩ := V5RoundLeafUpdateRAM.run_start_framed upper d s
    (fun q => ratBits q ≤ W) safe (update_layout hBase g h) room.one room.label seed
  refine ⟨t,run,roster_from_update ((indices 52 (.inl (by decide))).trans h.active)
    ((indices 54 (.inl (by decide))).trans h.owner) hro,sent,?_,fun i hi => indices i (update_protected i hi)⟩
  intro j hj ha ho
  exact frame j hj (by simpa only [h.active,Outside] using ha) (by simpa only [h.owner,Outside] using ho)

private theorem scan_input {d : Packed} {b : Bases} {upper : Bool} {r : Roster} {s : Memory ℚ}
    (g : Geometry d b) (h : Header d b upper s) (p : Payload d b s) (hr : RosterAt d b upper r s)
    (sen : s.data 0 = (d.agents : ℚ)) : V5RoundLeafScanRAM.Input d r s := by
  refine ⟨h.agents,h.goods,h.marks,sen,?_,?_,?_,?_,?_⟩
  · simpa only [h.active] using active_high g
  · rw [h.owner]; exact (active_high g).trans ((Nat.le_add_right ..).trans (owner_high g upper))
  · intro i hi; rw [h.active]; exact hr.1 i hi
  · intro j hj; rw [h.owner]; exact hr.2 j hj
  · exact p.2

private theorem scan_transport {d : Packed} {r : Roster} {s t : Memory ℚ}
    (h : V5RoundLeafScanRAM.Input d r s) (hd : ∀ j, V5RoundLeafScanRAM.protectedData j → t.data j = s.data j)
    (hi : IndexFrame s t) : V5RoundLeafScanRAM.Input d r t := by
  refine ⟨(hi 8 (by simp [Protected])).trans h.rows,(hi 9 (by simp [Protected])).trans h.cols,
    (hi 13 (by simp [Protected])).trans h.markBase,(hd 0 (.inl rfl)).trans h.sentinel,
    ?_,?_,?_,?_,?_⟩
  · simpa [hi 52 (by simp [Protected])] using h.activeHigh
  · simpa [hi 54 (by simp [Protected])] using h.ownerHigh
  · intro i il
    rw [hi 52 (by simp [Protected]), hd _ (.inr (by have := h.activeHigh; omega))]
    exact h.active i il
  · intro j jl
    rw [hi 54 (by simp [Protected]), hd _ (.inr (by have := h.ownerHigh; omega))]
    exact h.owners j jl
  · intro i il j jl
    rw [hd _ (.inr (by unfold V5RoundLeafScanRAM.markAddr; omega))]
    exact h.marks i il j jl

set_option maxHeartbeats 1000000 in
private theorem selector_correct (upper : Bool) (d : Packed) (r : Roster) (W : ℕ) (s : Memory ℚ)
    (safe : s.AllData (fun q => ratBits q ≤ W)) (h0 : ratBits 0 ≤ W)
    (input : V5RoundLeafScanRAM.Input d r s) :
    ∃ t, (selector upper).Run (fun q => ratBits q ≤ W) s (selectCost d) t ∧
      V5RoundLeafUpdateRAM.candidateABI (V5RoundLeafUpdateRAM.expected upper d r) t ∧
      (∀ j, V5RoundLeafScanRAM.protectedData j → t.data j = s.data j) ∧ IndexFrame s t := by
  cases upper with
  | true =>
    obtain ⟨t,run,abi,df,ix⟩ := V5RoundLeafABI.scan_candidate false (fun q => ratBits q ≤ W) safe h0 input
    refine ⟨t,run.mono (by unfold selectCost; omega),?_,df,fun j hj => ix j (scan_protected j hj)⟩
    rw [← V5RoundLeafABI.selection true d r]
    exact abi
  | false =>
    obtain ⟨u,runU,abiU,dfU,ixU⟩ := V5RoundLeafABI.scan_candidate true (fun q => ratBits q ≤ W) safe h0 input
    let v := u.putIndex 63 1
    have sv : v.AllData (fun q => ratBits q ≤ W) := runU.safe_end
    have prep := Fragment.Run.ofBlock (P := fun q => ratBits q ≤ W)
      (Block.Eval.op_addrConst u 63 1 runU.safe_end sv)
    have ixV : IndexFrame s v := by
      intro j hj
      have hj63 : j ≠ 63 := by intro h; subst j; simp [Protected] at hj
      exact (Memory.putIndex_ne u hj63 _).trans (ixU j (scan_protected j hj))
    have dv : ∀ j, V5RoundLeafScanRAM.protectedData j → v.data j = s.data j := dfU
    let cond := Cond.addrLT 25 63
    cases found : V5RoundLeafScanRAM.expected true d r with
    | none =>
      have tag : u.index 25 = 0 := by simpa [found,V5RoundLeafABI.ofScan,V5RoundLeafUpdateRAM.candidateABI] using abiU
      have test : cond.test v = true := by simp [cond,Cond.test,v,tag]
      obtain ⟨t,runA,abiA,dfA,ixA⟩ := V5RoundLeafABI.scan_candidate false (fun q => ratBits q ≤ W) sv h0
        (scan_transport input dv ixV)
      refine ⟨t,(runU.seq (prep.seq (Fragment.Run.branchTrue test runA (.ofBlock .skip)))).mono
        (by unfold selectCost; omega),?_,fun j hj => (dfA j hj).trans (dv j hj),
        fun j hj => (ixA j (scan_protected j hj)).trans (ixV j hj)⟩
      rw [← V5RoundLeafABI.selection false d r]
      simpa [found] using abiA
    | some p =>
      rcases p with ⟨i,j⟩
      have tag : u.index 25 = 1 := by
        have h := abiU
        rw [found] at h
        exact h.1
      have test : cond.test v = false := by simp [cond,Cond.test,v,tag]
      have skip : (Fragment.ofBlock .skip).Run (fun q => ratBits q ≤ W) v 0 v :=
        Fragment.Run.ofBlock (.skip sv)
      refine ⟨v,(runU.seq (prep.seq (Fragment.Run.branchFalse test (V5RoundLeafScanRAM.fragment false) skip))).mono
        (by unfold selectCost; omega),?_,dv,ixV⟩
      rw [← V5RoundLeafABI.selection false d r]
      rw [found] at abiU
      simpa [found,V5RoundLeafABI.ofScan,V5RoundLeafUpdateRAM.candidateABI,v] using abiU

theorem stepSpec (upper : Bool) (d : Packed) (b : Bases) (W : ℕ) (hBase : PriceBase d b)
    (room : Room d W) : StepSpec upper d b (fun q => ratBits q ≤ W) (leafCode upper) (stepCost d) := by
  intro r s g ht p safe ro sz sen
  obtain ⟨u,run,abi,df,ix⟩ := selector_correct upper d r W s safe room.zero (scan_input g ht p ro sen)
  have h52 := (ix 52 (by simp [Protected])).trans ht.active
  have h54 := (ix 54 (by simp [Protected])).trans ht.owner
  have uh : Header d b upper u :=
    ⟨(ix 8 (by simp [Protected])).trans ht.agents,(ix 9 (by simp [Protected])).trans ht.goods,
      (ix 12 (by simp [Protected])).trans ht.prices,(ix 13 (by simp [Protected])).trans ht.marks,
      h52,(ix 53 (by simp [Protected])).trans ht.lower,h54⟩
  have up : V5RoundLeafUpdateRAM.PriceInput d u := by
    intro j jl; rw [uh.prices, df _ (.inr (by have := g.priceHigh; omega))]; exact p.1 j jl
  have uro : RosterAt d b upper r u := by
    constructor
    · intro i hi; rw [df _ (.inr (by have := active_high g; omega))]; exact ro.1 i hi
    · intro j hj
      rw [df _ (.inr (by have := active_high g; have := owner_high g upper; omega))]
      exact ro.2 j hj
  obtain ⟨t,upd,rr,ui,ud⟩ := V5RoundLeafUpdateRAM.run_candidate upper d r _ u (fun q => ratBits q ≤ W) run.safe_end
    (update_layout hBase g uh) up (roster_as_update uh uro) sz abi (V5RoundLeafUpdateRAM.expected_valid ..)
    room.zero room.one room.label (fun i _ k hk => room.spending r.2 i k hk)
  have hr : V5RoundLeafUpdateRAM.RosterInput d (RoundKernel.leafStep upper d r) t :=
    V5RoundLeafUpdateRAM.result_expected upper d r ▸ rr
  refine ⟨t,run.seq upd,roster_from_update ((ui 52 (.inl (by decide))).trans h52)
    ((ui 54 (.inl (by decide))).trans h54) hr,?_,?_,?_⟩
  · rw [ud 0 (.inl rfl) (.inl (by rw [h52]; have := active_high g; omega))
      (.inl (by rw [h54]; have := active_high g; have := owner_high g upper; omega)), df 0 (.inl rfl)]
    exact sen
  · intro j high outsideActive outsideOwner
    exact (ud j (.inr high) (by simpa only [h52, Outside] using outsideActive)
      (by simpa only [h54, Outside] using outsideOwner)).trans (df j (.inr high))
  · intro j hj; exact (ui j (update_protected j hj)).trans (ix j hj)

theorem native_correct (d : Packed) (b : Bases) (W : ℕ) (s : Memory ℚ)
    (hBase : PriceBase d b) (room : Room d W) (g : Geometry d b) (h : Header d b true s)
    (p : Payload d b s) (safe : s.AllData (fun q => ratBits q ≤ W)) (seed : Seed d b s) :
    ∃ t, fragment.Run (fun q => ratBits q ≤ W) s (cost d) t ∧
      Header d b true t ∧ Payload d b t ∧ V5RoundRepairRAM.Layout d b.repair t ∧
      V5RoundRepairRAM.OwnersAt d b.repair.cover (leafOutput false d).2 t ∧
      V5RoundRepairRAM.OwnersAt d b.repair.owners (leafOutput true d).2 t ∧
      BothDataFrame d b s t ∧ BothIndexFrame s t :=
  both_correct d b _ _ _ _ _ _ _ _ _ s g h p safe seed
    (startSpec false d b W hBase room) (stepSpec false d b W hBase room)
    (startSpec true d b W hBase room) (stepSpec true d b W hBase room)


/-- Bound the actual phase clock in the augmented dimensions. -/
theorem cost_bound (d : Packed) : cost d ≤ RAM.polyBound 600 4 (d.agents+d.goods) := by
  let n := d.agents
  let m := d.goods
  let N := n + m + 1
  have hp : 0 < N := by dsimp [N]; omega
  have hN3 : N ≤ N^3 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
  have hN4 : N ≤ N^4 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 4 by decide)
  have h1 : 1 ≤ N^3 := Nat.one_le_pow 3 _ hp
  have h1' : 1 ≤ N^4 := Nat.one_le_pow 4 _ hp
  have hd : n+m ≤ N := by dsimp [N]; omega
  have hx : V5RoundLeafScanRAM.cost true d ≤ 100*N^3 := V5RoundLeafScanRAM.cost_bound true d
  have hy : V5RoundLeafScanRAM.cost false d ≤ 100*N^3 := V5RoundLeafScanRAM.cost_bound false d
  have hu : V5RoundLeafUpdateRAM.cost n m ≤ 52*N^3 := by unfold V5RoundLeafUpdateRAM.cost; omega
  have hstep : stepCost d + 3 ≤ 258*N^3 := by
    change V5RoundLeafScanRAM.cost true d + V5RoundLeafScanRAM.cost false d + 3 +
      V5RoundLeafUpdateRAM.cost n m + 3 ≤ 258*N^3
    omega
  have hi : V5RoundLeafUpdateRAM.initCost n m ≤ 25*N^4 := by unfold V5RoundLeafUpdateRAM.initCost; omega
  have hloop : (n+m)*(stepCost d+3) ≤ 258*N^4 := calc
    _ ≤ N*(258*N^3) := Nat.mul_le_mul hd hstep
    _ = _ := by ring
  unfold cost bothCost passCost loopCost RAM.polyBound
  change 4*n+4 + (1 + ((V5RoundLeafUpdateRAM.initCost n m + ((n+m)*(stepCost d+3)+2)) +
    (1 + (V5RoundLeafUpdateRAM.initCost n m + ((n+m)*(stepCost d+3)+2))))) ≤ 600*N^4
  omega

/-- Prepared goods are at most n+m. This is the budget used by the original-instance producer. -/
theorem cost_bound_original (d : Packed) (n m : ℕ) (hn : d.agents = n) (hm : d.goods ≤ n+m) :
    cost d ≤ RAM.polyBound 9600 4 (n+m) := by
  apply (cost_bound d).trans
  unfold RAM.polyBound
  have h : d.agents+d.goods+1 ≤ 2*(n+m+1) := by omega
  calc
    _ ≤ 600*(2*(n+m+1))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by ring

end EF1FPO.V5RoundLeafDriverNative
