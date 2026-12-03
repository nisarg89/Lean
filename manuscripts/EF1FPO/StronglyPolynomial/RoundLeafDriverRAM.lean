import EF1FPO.StronglyPolynomial.RoundRepairRAM

/-! Native lower and upper leaf drivers, parametrized by exact native start/step proofs. -/
set_option autoImplicit false

namespace EF1FPO.V5RoundLeafDriverRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open RoundKernel (Roster owner start leafStep leafOutput Sized)
open RoundData (Packed)

structure Bases where
  repair : V5RoundRepairRAM.Bases
  active : ℕ

def current (b : Bases) (upper : Bool) : ℕ := if upper then b.repair.owners else b.repair.cover

def markCell (d : Packed) (i g : ℕ) : ℕ := 4 + d.agents*d.goods + d.agents + d.goods + i*d.goods+g

def flag (x : Bool) : ℚ := if x then 1 else 0

def Outside (base len r : ℕ) : Prop := r < base ∨ base+len ≤ r

structure Geometry (d : Packed) (b : Bases) : Prop where
  priceHigh : 4 ≤ b.repair.prices
  priceEnd : b.repair.prices + d.goods ≤ b.active
  markEnd : markCell d d.agents 0 ≤ b.active
  activeEnd : b.active + d.agents ≤ b.repair.cover
  coverEnd : b.repair.cover + d.goods ≤ b.repair.owners

structure Header (d : Packed) (b : Bases) (upper : Bool) (s : Memory ℚ) : Prop where
  agents : s.index 8 = d.agents
  goods : s.index 9 = d.goods
  prices : s.index 12 = b.repair.prices
  marks : s.index 13 = markCell d 0 0
  active : s.index 52 = b.active
  lower : s.index 53 = b.repair.cover
  owner : s.index 54 = current b upper

def Payload (d : Packed) (b : Bases) (s : Memory ℚ) : Prop :=
  V5RoundRepairRAM.PricesAt d b.repair s ∧
    ∀ i < d.agents, ∀ g < d.goods, s.data (markCell d i g) = flag (RoundData.marked d i g)

def RosterAt (d : Packed) (b : Bases) (upper : Bool) (r : Roster) (s : Memory ℚ) : Prop :=
  (∀ i < d.agents, s.data (b.active+i) = flag (PreparationMatrixWire.readCell false r.1 i)) ∧
  V5RoundRepairRAM.OwnersAt d (current b upper) r.2 s

def Seed (d : Packed) (b : Bases) (s : Memory ℚ) : Prop :=
  V5RoundRepairRAM.OwnersAt d b.repair.owners (start true d).2 s

/-- Scanner scratch is 16..29; update scratch is 56..63. -/
def Protected (r : ℕ) : Prop := r < 16 ∨ (30 ≤ r ∧ r < 56) ∨ 64 ≤ r

def DataFrame (d : Packed) (b : Bases) (upper : Bool) (s t : Memory ℚ) : Prop :=
  ∀ r, 4 ≤ r → Outside b.active d.agents r → Outside (current b upper) d.goods r → t.data r = s.data r

def IndexFrame (s t : Memory ℚ) : Prop := ∀ r, Protected r → t.index r = s.index r

def LoopIndexFrame (s t : Memory ℚ) : Prop := ∀ r, Protected r → r ≠ 51 → t.index r = s.index r

def BothIndexFrame (s t : Memory ℚ) : Prop := ∀ r, Protected r → r ≠ 50 → r ≠ 51 → r ≠ 55 → t.index r = s.index r

def BothDataFrame (d : Packed) (b : Bases) (s t : Memory ℚ) : Prop :=
  ∀ r, 4 ≤ r → Outside b.active d.agents r → Outside b.repair.cover d.goods r →
    Outside b.repair.owners d.goods r → t.data r = s.data r

def StartSpec (upper : Bool) (d : Packed) (b : Bases) (P : ℚ → Prop) (f : Fragment) (C : ℕ) : Prop :=
  ∀ s : Memory ℚ, Geometry d b → Header d b upper s → Payload d b s → s.AllData P →
    (upper = true → Seed d b s) →
    ∃ t, f.Run P s C t ∧ RosterAt d b upper (start upper d) t ∧
      t.data 0 = (d.agents : ℚ) ∧ DataFrame d b upper s t ∧ IndexFrame s t

def StepSpec (upper : Bool) (d : Packed) (b : Bases) (P : ℚ → Prop) (f : Fragment) (C : ℕ) : Prop :=
  ∀ (r : Roster) (s : Memory ℚ), Geometry d b → Header d b upper s → Payload d b s → s.AllData P →
    RosterAt d b upper r s → Sized d r → s.data 0 = (d.agents : ℚ) →
    ∃ t, f.Run P s C t ∧ RosterAt d b upper (leafStep upper d r) t ∧
      t.data 0 = (d.agents : ℚ) ∧ DataFrame d b upper s t ∧ IndexFrame s t

def setup : Fragment := .ofBlock (.seq (.op (.addrCopy 55 54))
  (.seq (.op (.addrCopy 50 9)) (.forRange 51 8 (.op (.incr 50 50)))))
def route (upper : Bool) : Fragment := .ofBlock (.op (.addrCopy 54 (if upper then 55 else 53)))
def loop (step : Fragment) : Fragment := Fragment.forRange 51 50 step
def pass (initial step : Fragment) : Fragment := initial.seq (loop step)
def both (lowerStart lowerStep upperStart upperStep : Fragment) : Fragment :=
  setup.seq ((route false).seq ((pass lowerStart lowerStep).seq ((route true).seq (pass upperStart upperStep))))
def loopCost (d : Packed) (c : ℕ) : ℕ := (d.agents+d.goods)*(c+3)+2
def passCost (d : Packed) (a c : ℕ) : ℕ := a + loopCost d c
def bothCost (d : Packed) (a c b e : ℕ) : ℕ := 4*d.agents+4 + (1 + (passCost d a c + (1 + passCost d b e)))


instance : setup.FixedAccess := by unfold setup; infer_instance
instance (upper : Bool) : (route upper).FixedAccess := by unfold route; infer_instance
instance (step : Fragment) [step.FixedAccess] : (loop step).FixedAccess := by unfold loop; infer_instance
instance (a c : Fragment) [a.FixedAccess] [c.FixedAccess] : (pass a c).FixedAccess := by unfold pass; infer_instance
instance (a c b e : Fragment) [a.FixedAccess] [c.FixedAccess] [b.FixedAccess] [e.FixedAccess] :
    (both a c b e).FixedAccess := by unfold both; infer_instance

private theorem header_transport {d : Packed} {b : Bases} {upper : Bool} {s t : Memory ℚ}
    (h : Header d b upper s) (f : ∀ r, Protected r → r ≠ 51 → t.index r = s.index r) :
    Header d b upper t :=
  ⟨(f 8 (by simp [Protected]) (by decide)).trans h.agents,
    (f 9 (by simp [Protected]) (by decide)).trans h.goods,
    (f 12 (by simp [Protected]) (by decide)).trans h.prices,
    (f 13 (by simp [Protected]) (by decide)).trans h.marks,
    (f 52 (by simp [Protected]) (by decide)).trans h.active,
    (f 53 (by simp [Protected]) (by decide)).trans h.lower,
    (f 54 (by simp [Protected]) (by decide)).trans h.owner⟩

private theorem current_high (d : Packed) (b : Bases) (geom : Geometry d b) (upper : Bool) :
    b.active ≤ current b upper := by
  have ha := geom.activeEnd; have hc := geom.coverEnd
  cases upper <;> dsimp [current] <;> omega

private theorem payload_transport {d : Packed} {b : Bases} {upper : Bool} {s t : Memory ℚ}
    (g : Geometry d b) (p : Payload d b s) (f : DataFrame d b upper s t) : Payload d b t := by
  have hc := current_high d b g upper
  constructor
  · intro j hj
    have lo := g.priceHigh
    have hi := g.priceEnd
    exact (f _ (by omega) (.inl (by omega)) (.inl (by omega))).trans (p.1 j hj)
  · intro i hi j hj
    have hr := Nat.mul_le_mul_right d.goods (show i+1 ≤ d.agents by omega)
    rw [Nat.add_mul, Nat.one_mul] at hr
    have hend := g.markEnd
    unfold markCell at hend
    have below : markCell d i j < b.active := by unfold markCell; omega
    exact (f _ (by unfold markCell; omega) (.inl below) (.inl (below.trans_le hc))).trans
      (p.2 i hi j hj)

private theorem outside_other {d : Packed} {b : Bases} (g : Geometry d b) (upper : Bool)
    (j : ℕ) (hj : j < d.goods) :
    4 ≤ current b (!upper) + j ∧ Outside b.active d.agents (current b (!upper)+j) ∧
      Outside (current b upper) d.goods (current b (!upper)+j) := by
  have h0 := g.priceHigh; have h1 := g.priceEnd; have h2 := g.activeEnd; have h3 := g.coverEnd
  cases upper <;> dsimp [current, Outside] <;> exact ⟨by omega,.inr (by omega),by omega⟩

private theorem keep_other {d : Packed} {b : Bases} {upper : Bool} {s t : Memory ℚ}
    (g : Geometry d b) (f : DataFrame d b upper s t) (xs : List ℕ)
    (h : V5RoundRepairRAM.OwnersAt d (current b (!upper)) xs s) :
    V5RoundRepairRAM.OwnersAt d (current b (!upper)) xs t := by
  intro j hj
  obtain ⟨h0,h1,h2⟩ := outside_other g upper j hj
  exact (f _ h0 h1 h2).trans (h j hj)

private theorem frame_trans {d : Packed} {b : Bases} {upper : Bool} {s t u : Memory ℚ}
    (f : DataFrame d b upper s t) (g : DataFrame d b upper t u) : DataFrame d b upper s u :=
  fun r h0 h1 h2 => (g r h0 h1 h2).trans (f r h0 h1 h2)

private theorem sized_iter {d : Packed} (upper : Bool) (r : Roster) (h : Sized d r) (j : ℕ) :
    Sized d ((leafStep upper d)^[j] r) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact RoundKernel.leaf_step_sized upper d _ ih

theorem leafOutput_sized (d : Packed) (upper : Bool) : Sized d (leafOutput upper d) :=
  sized_iter upper _ (RoundKernel.start_sized upper d) _

private theorem counter_setup (d : Packed) (b : Bases) (P : ℚ → Prop) (s : Memory ℚ)
    (h : Header d b true s) (hs : s.AllData P) :
    ∃ t, setup.Run P s (4*d.agents+4) t ∧ t.index 50 = d.agents+d.goods ∧
      t.index 55 = b.repair.owners ∧ t.data = s.data ∧
      (∀ r, r ≠ 50 → r ≠ 51 → r ≠ 55 → t.index r = s.index r) := by
  let a := s.putIndex 55 (s.index 54)
  let v := a.putIndex 50 (a.index 9)
  let I (i : ℕ) (t : Memory ℚ) := t.AllData P ∧ t.index 51 = i ∧ t.index 50 = d.goods+i ∧
    t.index 55 = b.repair.owners ∧ t.data = s.data ∧
    ∀ r, r ≠ 50 → r ≠ 51 → r ≠ 55 → t.index r = s.index r
  have init : I 0 (v.putIndex 51 0) := by
    refine ⟨hs,by simp,by simp [v,a,h.goods],by simp [v,a,h.owner,current],rfl,?_⟩
    intro r h50 h51 h55
    simp [v,a,h50,h51,h55]
  obtain ⟨t, run, hf⟩ := Block.Eval.forRange_invariant_exact (safe := Memory.AllData P)
      (body := .op (.incr 50 50)) 51 8 d.agents 1 I v hs init (by
        intro i u hu
        exact ⟨hu.1,hu.2.1,(hu.2.2.2.2.2 8 (by decide) (by decide) (by decide)).trans h.agents⟩) (by
        intro i _ u hu
        obtain ⟨huS,h51,h50,h55,hd,hf⟩ := hu
        let z := u.putIndex 50 (u.index 50 + 1)
        refine ⟨z,op_incr u 50 50 huS huS,⟨huS,?_,?_,?_,hd,?_⟩⟩
        · simp [z,h51]
        · simp [z,h50,Nat.add_assoc]
        · simp [z,h55]
        · intro r hr50 hr51 hr55; simp [z,hr50,hr51,hf r hr50 hr51 hr55])
  have e1 := op_addrCopy s 55 54 hs (hs.putIndex 55 (s.index 54))
  have e2 := op_addrCopy a 50 9 (hs.putIndex 55 (s.index 54))
    ((hs.putIndex 55 (s.index 54)).putIndex 50 (a.index 9))
  have hd := e1.seq (e2.seq run)
  have hn : 1 + (1 + (d.agents*(1+3)+2)) ≤ 4*d.agents+4 := by
    rw [show 1+3=4 by decide, Nat.mul_comm d.agents 4]
    omega
  exact ⟨t,(Fragment.Run.ofBlock hd).mono hn,by simpa [Nat.add_comm] using hf.2.2.1,
    hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2⟩

private theorem route_correct (d : Packed) (b : Bases) (P : ℚ → Prop) (s : Memory ℚ)
    (fromUpper upper : Bool) (hs : s.AllData P) (h : Header d b fromUpper s)
    (saved : s.index 55 = b.repair.owners) :
    ∃ t, (route upper).Run P s 1 t ∧ Header d b upper t ∧ t.data = s.data ∧
      ∀ r, r ≠ 54 → t.index r = s.index r := by
  let r := if upper then 55 else 53
  let t := s.putIndex 54 (s.index r)
  have own : s.index r = current b upper := by cases upper <;> simp [r,current,h.lower,saved]
  refine ⟨t,Fragment.Run.ofBlock (op_addrCopy s 54 r hs (hs.putIndex 54 _)),
    ⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  · simpa [t] using h.agents
  · simpa [t] using h.goods
  · simpa [t] using h.prices
  · simpa [t] using h.marks
  · simpa [t] using h.active
  · simpa [t] using h.lower
  · simpa [t] using own
  · intro j hj; exact Memory.putIndex_ne s hj _

private structure LoopInv (d : Packed) (b : Bases) (upper : Bool) (P : ℚ → Prop)
    (r : Roster) (s : Memory ℚ) (i : ℕ) (t : Memory ℚ) : Prop where
  safe : t.AllData P
  header : Header d b upper t
  count : t.index 51 = i
  limit : t.index 50 = d.agents+d.goods
  payload : Payload d b t
  roster : RosterAt d b upper ((leafStep upper d)^[i] r) t
  sentinel : t.data 0 = (d.agents : ℚ)
  dataFrame : DataFrame d b upper s t
  indexFrame : LoopIndexFrame s t

theorem loop_correct (upper : Bool) (d : Packed) (b : Bases) (P : ℚ → Prop)
    (stepCode : Fragment) (C : ℕ) (stepSpec : StepSpec upper d b P stepCode C)
    (s : Memory ℚ) (r : Roster) (g : Geometry d b) (h : Header d b upper s)
    (p : Payload d b s) (hs : s.AllData P) (roster : RosterAt d b upper r s) (sz : Sized d r)
    (sentinel : s.data 0 = (d.agents : ℚ)) (count : s.index 50 = d.agents+d.goods) :
    ∃ t, (loop stepCode).Run P s (loopCost d C) t ∧ Header d b upper t ∧ Payload d b t ∧
      RosterAt d b upper ((leafStep upper d)^[d.agents+d.goods] r) t ∧
      DataFrame d b upper s t ∧ LoopIndexFrame s t := by
  let I := LoopInv d b upper P r s
  let v := s.putIndex 51 0
  have init : I 0 v := by
    refine ⟨hs,header_transport h (fun j _ hj => Memory.putIndex_ne s hj _),by simp [v],
      by simpa [v] using count,p,roster,sentinel,fun _ _ _ _ => rfl,?_⟩
    intro j _ hj; exact Memory.putIndex_ne s hj _
  obtain ⟨t,run,ht⟩ := Fragment.Run.forRange_invariant 51 50 (d.agents+d.goods) C stepCode I s hs init
    (by intro i u hi; exact ⟨hi.safe,hi.count,hi.limit⟩) (by
      intro i _ u hi
      obtain ⟨z,run,hr,hSent,hD,hI⟩ := stepSpec _ u g hi.header hi.payload hi.safe
        hi.roster (sized_iter upper r sz i) hi.sentinel
      let w := z.putIndex 51 (z.index 51+1)
      refine ⟨z,run,run.safe_end,?_,?_,?_,payload_transport g hi.payload hD,?_,hSent,
        frame_trans hi.dataFrame hD,?_⟩
      · exact header_transport hi.header (fun j hj hne => (Memory.putIndex_ne z hne _).trans (hI j hj))
      · simp [hI 51 (by simp [Protected]),hi.count]
      · simpa [hI 50 (by simp [Protected])] using hi.limit
      · rw [Function.iterate_succ_apply']
        exact hr
      · intro j hj hne
        exact (Memory.putIndex_ne z hne _).trans ((hI j hj).trans (hi.indexFrame j hj hne)))
  exact ⟨t,run,ht.header,ht.payload,ht.roster,ht.dataFrame,ht.indexFrame⟩

/-- The initializer and its exact step supplier each execute their own native code;
    the loop always executes n+m′ steps, even after no leaf can be selected. -/
theorem pass_correct (upper : Bool) (d : Packed) (b : Bases) (P : ℚ → Prop)
    (init stepCode : Fragment) (A C : ℕ) (hInit : StartSpec upper d b P init A)
    (hStep : StepSpec upper d b P stepCode C) (s : Memory ℚ) (g : Geometry d b)
    (h : Header d b upper s) (p : Payload d b s) (hs : s.AllData P)
    (hSeed : upper = true → Seed d b s) (count : s.index 50 = d.agents+d.goods) :
    ∃ t, (pass init stepCode).Run P s (passCost d A C) t ∧ Header d b upper t ∧ Payload d b t ∧
      RosterAt d b upper (leafOutput upper d) t ∧ DataFrame d b upper s t ∧ LoopIndexFrame s t := by
  obtain ⟨u,r,ro,sen,dF,iF⟩ := hInit s g h p hs hSeed
  obtain ⟨t,rt,ht,pt,ot,dt,it⟩ := loop_correct upper d b P stepCode C hStep u _ g
    (header_transport h (fun j hj _ => iF j hj)) (payload_transport g p dF) r.safe_end ro
    (RoundKernel.start_sized upper d) sen ((iF 50 (by simp [Protected])).trans count)
  exact ⟨t,r.seq rt,ht,pt,ot,frame_trans dF dt,fun j hj hn => (it j hj hn).trans (iF j hj)⟩


/-- Route the lower pass to the cover-owner window, then restore the upper base.
    Each pass runs exactly its kernel's prescribed number of iterations. -/
theorem both_correct (d : Packed) (b : Bases) (P : ℚ → Prop)
    (ls ll us ul : Fragment) (a c e f : ℕ) (s : Memory ℚ) (g : Geometry d b)
    (h : Header d b true s) (payload : Payload d b s) (hs : s.AllData P) (seed : Seed d b s)
    (hLS : StartSpec false d b P ls a) (hLL : StepSpec false d b P ll c)
    (hUS : StartSpec true d b P us e) (hUL : StepSpec true d b P ul f) :
    ∃ t, (both ls ll us ul).Run P s (bothCost d a c e f) t ∧ Header d b true t ∧
      Payload d b t ∧ V5RoundRepairRAM.Layout d b.repair t ∧
      V5RoundRepairRAM.OwnersAt d b.repair.cover (leafOutput false d).2 t ∧
      V5RoundRepairRAM.OwnersAt d b.repair.owners (leafOutput true d).2 t ∧
      BothDataFrame d b s t ∧ BothIndexFrame s t := by
  obtain ⟨u,eu,uc,uu,ud,ui⟩ := counter_setup d b P s h hs
  have uh : Header d b true u :=
    ⟨(ui 8 (by decide) (by decide) (by decide)).trans h.agents,
      (ui 9 (by decide) (by decide) (by decide)).trans h.goods,
      (ui 12 (by decide) (by decide) (by decide)).trans h.prices,
      (ui 13 (by decide) (by decide) (by decide)).trans h.marks,
      (ui 52 (by decide) (by decide) (by decide)).trans h.active,
      (ui 53 (by decide) (by decide) (by decide)).trans h.lower,
      (ui 54 (by decide) (by decide) (by decide)).trans h.owner⟩
  obtain ⟨l,el,lh,ld,li⟩ := route_correct d b P u true false eu.safe_end uh uu
  have lp : Payload d b l := by unfold Payload V5RoundRepairRAM.PricesAt; rw [ld,ud]; exact payload
  have lseed : Seed d b l := by unfold Seed V5RoundRepairRAM.OwnersAt; rw [ld,ud]; exact seed
  obtain ⟨o,eo,oh,op,oo,od,oi⟩ := pass_correct false d b P ls ll a c hLS hLL l g lh lp el.safe_end
    (fun contra => by cases contra) ((li 50 (by decide)).trans uc)
  have oseed : Seed d b o := keep_other g od _ lseed
  have osaved : o.index 55 = b.repair.owners :=
    (oi 55 (by simp [Protected]) (by decide)).trans ((li 55 (by decide)).trans uu)
  obtain ⟨v,ev,vh,vd,vi⟩ := route_correct d b P o false true eo.safe_end oh osaved
  have vp : Payload d b v := by unfold Payload V5RoundRepairRAM.PricesAt; rw [vd]; exact op
  have vseed : Seed d b v := by unfold Seed V5RoundRepairRAM.OwnersAt; rw [vd]; exact oseed
  have vcover : V5RoundRepairRAM.OwnersAt d b.repair.cover (leafOutput false d).2 v := by
    intro j hj
    rw [vd]
    exact oo.2 j hj
  obtain ⟨t,et,th,tp,towners,td,ti⟩ := pass_correct true d b P us ul e f hUS hUL v g vh vp ev.safe_end
    (fun _ => vseed) ((vi 50 (by decide)).trans ((oi 50 (by simp [Protected]) (by decide)).trans
      ((li 50 (by decide)).trans uc)))
  have hpEnd := g.priceEnd; have haEnd := g.activeEnd
  refine ⟨t,eu.seq (el.seq (eo.seq (ev.seq et))),th,tp,
    ⟨th.goods,th.prices,th.lower,th.owner,g.priceHigh,by omega,g.coverEnd⟩,
    keep_other g td _ vcover,towners.2,?_,?_⟩
  · intro r hr hA hC hO
    exact (td r hr hA hO).trans ((congrFun vd r).trans ((od r hr hA hC).trans
      ((congrFun ld r).trans (congrFun ud r))))
  · intro r hr h50 h51 h55
    by_cases h54 : r = 54
    · subst r; exact th.owner.trans h.owner.symm
    · exact (ti r hr h51).trans ((vi r h54).trans ((oi r hr h51).trans ((li r h54).trans
        (ui r h50 h51 h55))))

end EF1FPO.V5RoundLeafDriverRAM
