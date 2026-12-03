import EF1FPO.Core.RoundKernel
import EF1FPO.StronglyPolynomial.RoundPriceRAM
import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.ArrayFill

/-! Roster writes and the lower agent-leaf spending test, using a supplied candidate. -/

set_option autoImplicit false

namespace EF1FPO.V5RoundLeafUpdateRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open RoundKernel (Roster)
open V5RamSize (Height)

inductive Candidate where
  | none
  | good (i g : ℕ)
  | agent (i g : ℕ)
  deriving Repr, DecidableEq

def candidateABI (c : Candidate) (s : Memory ℚ) : Prop :=
  match c with
  | .none => s.index 25 = 0
  | .good i g => s.index 25 = 1 ∧ s.index 26 = i ∧ s.index 27 = g
  | .agent i g => s.index 25 = 2 ∧ s.index 26 = i ∧ s.index 27 = g

/-- The exact packet expected from the external selector; no selector runs in this fragment. -/
def expected (upper : Bool) (d : RoundData.Packed) (r : Roster) : Candidate :=
  let gl := RoundKernel.goodLeaves d r
  let al := RoundKernel.agentLeaves d r
  if !upper && !gl.isEmpty then
    let g := gl.headD 0
    .good ((RoundKernel.bidders d r.1 g).headD 0) g
  else if !al.isEmpty then
    let i := al.headD 0
    .agent i ((RoundKernel.neighbors d r i).headD 0)
  else .none

def valid (upper : Bool) (d : RoundData.Packed) : Candidate → Prop
  | .none => True
  | .good i g => upper = false ∧ i < d.agents ∧ g < d.goods
  | .agent i g => i < d.agents ∧ g < d.goods

def result (upper : Bool) (d : RoundData.Packed) (r : Roster) : Candidate → Roster
  | .none => r
  | .good i g => (r.1, r.2.set g i)
  | .agent i g => (r.1.set i false,
      if upper || decide (RoundKernel.spent d r.2 i < 1) then r.2.set g i else r.2)

theorem result_expected (upper : Bool) (d : RoundData.Packed) (r : Roster) :
    result upper d r (expected upper d r) = RoundKernel.leafStep upper d r := by
  by_cases hg : (!upper && !(RoundKernel.goodLeaves d r).isEmpty) = true
  · simp [expected,RoundKernel.leafStep,hg,result]
  · by_cases ha : (!(RoundKernel.agentLeaves d r).isEmpty) = true <;>
      simp [expected,RoundKernel.leafStep,hg,ha,result]
    split <;> rfl

private def activeValue (b : Bool) : ℚ := if b then 1 else 0

def dataEnd (d : RoundData.Packed) : ℕ :=
  V5RoundPriceRAM.markAddr d.agents d.goods d.agents 0

/-- The writable dense roster windows are disjoint and follow the immutable price/support packet. -/
structure Layout (d : RoundData.Packed) (s : Memory ℚ) : Prop where
  agents : s.index 8 = d.agents
  goods : s.index 9 = d.goods
  prices : s.index 12 = V5RoundPriceRAM.priceAddr d.agents d.goods 0
  active : dataEnd d ≤ s.index 52
  owners : dataEnd d ≤ s.index 54
  separate : s.index 52 + d.agents ≤ s.index 54 ∨ s.index 54 + d.goods ≤ s.index 52

def PriceInput (d : RoundData.Packed) (s : Memory ℚ) : Prop :=
  ∀ g < d.goods, s.data (s.index 12 + g) = RoundData.price d g

def RosterInput (d : RoundData.Packed) (r : Roster) (s : Memory ℚ) : Prop :=
  (∀ i < d.agents, s.data (s.index 52 + i) =
    activeValue (PreparationMatrixWire.readCell false r.1 i)) ∧
  ∀ g < d.goods, s.data (s.index 54 + g) = (RoundKernel.owner d r.2 g : ℚ)

def IndexFrame (s t : Memory ℚ) : Prop :=
  ∀ j, j < 56 ∨ 64 ≤ j → t.index j = s.index j

private abbrev Safe (P : ℚ → Prop) (s : Memory ℚ) : Prop := ∀ j, P (s.data j)

private theorem putSafe {P : ℚ → Prop} {s : Memory ℚ} (hs : Safe P s) (a : ℕ)
    {x : ℚ} (hx : P x) : Safe P (s.putData a x) := by
  intro j
  by_cases h : j = a
  · subst j; simpa using hx
  · simpa [h] using hs j

private def labelBlock (out size : ℕ) : Block :=
  .seq (.straight [.const 2 1, .const out 0]) (.forRange 58 size (.op (.add out out 2)))

private theorem label_run {P : ℚ → Prop} (s : Memory ℚ) (out size n : ℕ)
    (hout : out ≠ 2) (hsize : size ≠ 58) (hn : s.index size = n) (hs : Safe P s)
    (hone : P 1) (hNat : ∀ j ≤ n, P (j : ℚ)) :
    ∃ t, Block.Eval (Safe P) (labelBlock out size) s (4*n+4) t ∧ t.data out = (n : ℚ) ∧
      (∀ j, j ≠ out → j ≠ 2 → t.data j = s.data j) ∧
      ∀ j, j ≠ 58 → t.index j = s.index j := by
  let a := s.putData 2 1
  let b := a.putData out 0
  have ha : Safe P a := putSafe hs 2 hone
  have hb : Safe P b := putSafe ha out (by simpa using hNat 0 (Nat.zero_le n))
  let Inv (k : ℕ) (z : Memory ℚ) := Safe P z ∧ z.index 58 = k ∧
    z.data out = (k : ℚ) ∧ z.data 2 = 1 ∧
    (∀ j, j ≠ out → j ≠ 2 → z.data j = s.data j) ∧ ∀ j, j ≠ 58 → z.index j = s.index j
  have ih0 : Inv 0 (b.putIndex 58 0) := by
    refine ⟨hb,by simp,by simp [b],by simp [b,a,hout.symm],?_,?_⟩
    · intro j hj hj'; simp [b,a,hj,hj']
    · intro j hj; simp [b,a,hj]
  have step : ∀ k < n, ∀ z, Inv k z → ∃ u,
      Block.Eval (Safe P) (.op (.add out out 2)) z 1 u ∧
        Inv (k+1) (u.putIndex 58 (u.index 58+1)) := by
    intro k hk z ⟨hz,hk',ho,h1,hfd,hfi⟩
    let u := z.putData out (z.data out + z.data 2)
    have he : z.data out + z.data 2 = ((k+1 : ℕ) : ℚ) := by rw [ho,h1]; simp
    have hu : Safe P u := putSafe hz out (he.symm ▸ hNat (k+1) (by omega))
    refine ⟨u,op_add z out out 2 hz hu,hu,by simp [u,hk'],by simp [u,he],?_,?_,?_⟩
    · simp [u,hout.symm,h1]
    · intro j hj hj'; simp [u,hj,hfd j hj hj']
    · intro j hj; simp [u,hj,hfi j hj]
  obtain ⟨t,run,ht⟩ := forRange_invariant_exact (safe := Safe P) 58 size n 1 Inv b hb ih0
    (fun _ _ h => ⟨h.1,h.2.1,(h.2.2.2.2.2 size hsize).trans hn⟩) step
  have pre : Block.Eval (Safe P) (.straight [.const 2 1, .const out 0]) s 2 b :=
    (op_const s 2 1 hs ha).seq ((op_const a out 0 ha hb).seq (.skip hb))
  exact ⟨t,by simpa only [labelBlock, show 2+(n*(1+3)+2) = 4*n+4 by omega] using pre.seq run,
    ht.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2⟩

private def spendTerm (d : RoundData.Packed) (owners : List ℕ) (i g : ℕ) : ℚ :=
  if RoundKernel.owner d owners g = i then RoundData.price d g else 0

def spentPrefix (d : RoundData.Packed) (owners : List ℕ) (i k : ℕ) : ℚ :=
  ((List.range k).map (spendTerm d owners i)).sum

private theorem spentPrefix_succ (d : RoundData.Packed) (owners : List ℕ) (i k : ℕ) :
    spentPrefix d owners i (k+1) = spentPrefix d owners i k + spendTerm d owners i k := by
  simp [spentPrefix, List.range_succ, List.sum_append]

private def sumBlock : Block := .seq (.op (.load 3 60)) (.op (.add 2 2 3))
private def countPrice : Block := .branch (.scalarLT 3 1) .skip
  (.branch (.scalarLT 1 3) .skip sumBlock)
private def spendCell : Block := .seq (.op (.load 3 59)) countPrice
private def spendStep : Block := .seq spendCell (.straight [.incr 59 59, .incr 60 60])
private def spendBlock : Block :=
  .seq (.straight [.const 2 0, .addrCopy 59 54, .addrCopy 60 12]) (.forRange 61 9 spendStep)

/-- The standalone lower-spending scan preserves all buffered data and candidate metadata. -/
def spendFragment : Fragment := .ofBlock spendBlock

def spendCost (m : ℕ) : ℕ := 10*m+5

private theorem spendCell_run {P : ℚ → Prop} (s : Memory ℚ) (hs : Safe P s) (hp : 4 ≤ s.index 60)
    (hP : P (s.data 2 + if s.data (s.index 59) = s.data 1 then s.data (s.index 60) else 0)) :
    ∃ t k, k ≤ 5 ∧ Block.Eval (Safe P) spendCell s k t ∧ t.index = s.index ∧
      t.data 2 = s.data 2 + (if s.data (s.index 59) = s.data 1 then s.data (s.index 60) else 0) ∧
      ∀ j, j ≠ 2 → j ≠ 3 → t.data j = s.data j := by
  let o := s.data (s.index 59)
  let x := s.data 1
  let u := s.putData 3 o
  have hu : Safe P u := putSafe hs 3 (hs _)
  have e : Block.Eval (Safe P) (.op (.load 3 59)) s 1 u := op_load s 3 59 hs hu
  have l₁ : (Cond.scalarLT 3 1).test u = decide (o < x) := by simp [Cond.test,u,x]
  have l₂ : (Cond.scalarLT 1 3).test u = decide (x < o) := by simp [Cond.test,u,x]
  rcases lt_trichotomy o x with h | h | h
  · exact ⟨u,3,by decide,e.seq (.branchTrue (by simp [l₁,h]) (.skip hu)),rfl,
      by simp [u,o,x,h.ne],fun j _ hj => by simp [u,hj]⟩
  · let v := u.putData 3 (u.data (u.index 60))
    let t := v.putData 2 (v.data 2+v.data 3)
    have hv : Safe P v := putSafe hu 3 (hu _)
    have hread : u.data (u.index 60) = s.data (s.index 60) := by
      simp [u,show s.index 60 ≠ 3 by omega]
    have hsum : v.data 2+v.data 3 = s.data 2 + s.data (s.index 60) := by
      have e₂ : v.data 2 = s.data 2 := by simp [v,u]
      have e₃ : v.data 3 = s.data (s.index 60) := by simpa [v] using hread
      rw [e₂,e₃]
    have h' : s.data (s.index 59) = s.data 1 := h
    simp only [h', ↓reduceIte] at hP
    have ht : Safe P t := putSafe hv 2 (hsum.symm ▸ hP)
    have ev := (op_load u 3 60 hu hv).seq (op_add v 2 2 3 hv ht)
    refine ⟨t,5,le_rfl,e.seq (.branchFalse (by simp [l₁,h]) (.branchFalse (by simp [l₂,h]) ev)),
      rfl,?_,?_⟩
    · have h' : s.data (s.index 59) = s.data 1 := h
      simp [t,hsum,h']
    · intro j hj hj'; simp [t,v,u,hj,hj']
  · exact ⟨u,4,by decide,e.seq (.branchFalse (by simp [l₁,h.not_gt])
      (.branchTrue (by simp [l₂,h]) (.skip hu))),rfl,
      by simp [u,o,x,h.ne'],fun j _ hj => by simp [u,hj]⟩

private theorem spend_run {P : ℚ → Prop} (d : RoundData.Packed) (owners : List ℕ) (i : ℕ)
    (s : Memory ℚ) (hs : Safe P s) (hm : s.index 9 = d.goods) (hpBase : 4 ≤ s.index 12)
    (hp : PriceInput d s) (ho : ∀ g < d.goods, s.data (s.index 54+g) = (RoundKernel.owner d owners g : ℚ))
    (hBase : 4 ≤ s.index 54) (hi : s.data 1 = (i : ℚ))
    (hPrefix : ∀ k ≤ d.goods, P (spentPrefix d owners i k)) :
    ∃ t k, k ≤ spendCost d.goods ∧ Block.Eval (Safe P) spendBlock s k t ∧
      t.data 2 = RoundKernel.spent d owners i ∧ (∀ j, j < 59 ∨ 62 ≤ j → t.index j = s.index j) ∧
      ∀ j, j ≠ 2 → j ≠ 3 → t.data j = s.data j := by
  let a := s.putData 2 0
  let b := a.putIndex 59 (a.index 54)
  let c := b.putIndex 60 (b.index 12)
  have ha : Safe P a := putSafe hs 2 (by simpa [spentPrefix] using hPrefix 0 (Nat.zero_le _))
  have pre : Block.Eval (Safe P) (.straight [.const 2 0, .addrCopy 59 54, .addrCopy 60 12]) s 3 c :=
    (op_const s 2 0 hs ha).seq ((op_addrCopy a 59 54 ha ha).seq
      ((op_addrCopy b 60 12 ha ha).seq (.skip ha)))
  let Inv (j : ℕ) (z : Memory ℚ) := Safe P z ∧ z.index 61 = j ∧
    z.index 59 = s.index 54+j ∧ z.index 60 = s.index 12+j ∧
    z.data 2 = spentPrefix d owners i j ∧ (∀ a, a < 59 ∨ 62 ≤ a → z.index a = s.index a) ∧
    ∀ v, v ≠ 2 → v ≠ 3 → z.data v = s.data v
  have init : Inv 0 (c.putIndex 61 0) := by
    refine ⟨ha,by simp,by simp [c,b,a],by simp [c,b,a],by simp [c,b,a,spentPrefix],?_,?_⟩
    · intro j hj
      simp [c,b,a,show j ≠ 61 by omega,show j ≠ 60 by omega,show j ≠ 59 by omega]
    · intro j hj _; simp [c,b,a,hj]
  have step : ∀ j < d.goods, ∀ z, Inv j z → ∃ t k, k ≤ 7 ∧
      Block.Eval (Safe P) spendStep z k t ∧ Inv (j+1) (t.putIndex 61 (t.index 61+1)) := by
    intro j hj z ⟨hz,hidx,howner,hprice,hsp,hfi,hfd⟩
    have hown : z.data (z.index 59) = (RoundKernel.owner d owners j : ℚ) := by
      rw [howner, hfd _ (by omega) (by omega)]
      exact ho j hj
    have hpr : z.data (z.index 60) = RoundData.price d j := by
      rw [hprice, hfd _ (by omega) (by omega)]
      exact hp j hj
    have hlabel : z.data 1 = (i : ℚ) := (hfd 1 (by decide) (by decide)).trans hi
    have he : z.data 2 + (if z.data (z.index 59) = z.data 1 then z.data (z.index 60) else 0) =
        spentPrefix d owners i (j+1) := by
      rw [hsp,hown,hpr,hlabel,spentPrefix_succ]
      simp [spendTerm]
    obtain ⟨u,k,hk,run,huIdx,huVal,huData⟩ := spendCell_run z hz (by rw [hprice]; omega)
      (he.symm ▸ hPrefix (j+1) (by omega))
    let v := u.putIndex 59 (u.index 59+1)
    let w := v.putIndex 60 (v.index 60+1)
    have hu := run.safe_end
    have ev : Block.Eval (Safe P) (.straight [.incr 59 59, .incr 60 60]) u 2 w :=
      (op_incr u 59 59 hu hu).seq ((op_incr v 60 60 hu hu).seq (.skip hu))
    refine ⟨w,k+2,by omega,run.seq ev,hu,?_,?_,?_,?_,?_,?_⟩
    · simp [w,v,huIdx,hidx]
    · simp [w,v,huIdx,howner,Nat.add_assoc]
    · simp [w,v,huIdx,hprice,Nat.add_assoc]
    · exact huVal.trans he
    · intro a ha
      simp [w,v,huIdx,show a ≠ 61 by omega,show a ≠ 60 by omega,show a ≠ 59 by omega,hfi a ha]
    · intro a ha ha'; exact (huData a ha ha').trans (hfd a ha ha')
  obtain ⟨t,k,hk,run,ht⟩ := forRange_invariant (safe := Safe P) 61 9 d.goods 7 Inv c ha init
    (fun _ z h => ⟨h.1,h.2.1,(h.2.2.2.2.2.1 9 (by decide)).trans hm⟩) step
  exact ⟨t,3+k,by unfold spendCost; omega,pre.seq run,
    ht.2.2.2.2.1,ht.2.2.2.2.2.1,ht.2.2.2.2.2.2⟩

/-- The price part of the previous RAM stage can be consumed without copying it. -/
theorem priceInput_readPacked (n m : ℕ) (s : Memory ℚ)
    (h : s.index 12 = V5RoundPriceRAM.priceAddr n m 0) :
    PriceInput (V5RoundPriceRAM.readPacked n m s) s := by
  intro g hg
  change g < m at hg
  change s.data (s.index 12 + g) = PreparationMatrixWire.readCell 0
    ((List.range m).map (fun j => s.data (V5RoundPriceRAM.priceAddr n m j))) g
  rw [PreparationMatrixWire.readCell, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_eq_getElem (by simpa using hg)]
  simp [h,V5RoundPriceRAM.priceAddr,Nat.add_assoc]

private def keptScalar (j : ℕ) : Prop := j = 0 ∨ 4 ≤ j

theorem IndexFrame.trans {s t u : Memory ℚ} (h : IndexFrame s t) (h' : IndexFrame t u) :
    IndexFrame s u := fun j hj => (h' j hj).trans (h j hj)

theorem Layout.transport {d : RoundData.Packed} {s t : Memory ℚ} (h : Layout d s)
    (f : IndexFrame s t) : Layout d t := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [f 8 (by decide), f 9 (by decide), f 12 (by decide), f 52 (by decide),
      f 54 (by decide)]
  · exact h.agents
  · exact h.goods
  · exact h.prices
  · exact h.active
  · exact h.owners
  · exact h.separate

private theorem Layout.activeHigh {d : RoundData.Packed} {s : Memory ℚ} (h : Layout d s) :
    4 ≤ s.index 52 := by
  have H := h.active
  unfold dataEnd V5RoundPriceRAM.markAddr at H
  omega

private theorem Layout.ownerHigh {d : RoundData.Packed} {s : Memory ℚ} (h : Layout d s) :
    4 ≤ s.index 54 := by
  have H := h.owners
  unfold dataEnd V5RoundPriceRAM.markAddr at H
  omega

private theorem Layout.priceHigh {d : RoundData.Packed} {s : Memory ℚ} (h : Layout d s) :
    4 ≤ s.index 12 := by rw [h.prices]; unfold V5RoundPriceRAM.priceAddr; omega

private theorem Layout.priceBelow {d : RoundData.Packed} {s : Memory ℚ} (h : Layout d s)
    {g : ℕ} (hg : g < d.goods) : s.index 12+g < dataEnd d := by
  rw [h.prices]
  unfold dataEnd V5RoundPriceRAM.priceAddr V5RoundPriceRAM.markAddr
  omega

/-- Standalone exact spending trace on a loaded owner and price vector. -/
theorem run_spent (d : RoundData.Packed) (r : Roster) (i : ℕ) (s : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ j, P (s.data j)) (hL : Layout d s) (hp : PriceInput d s) (ho : RosterInput d r s)
    (hi : s.data 1 = (i : ℚ)) (hPrefix : ∀ k ≤ d.goods, P (spentPrefix d r.2 i k)) :
    ∃ t, spendFragment.Run P s (spendCost d.goods) t ∧
      t.data 2 = RoundKernel.spent d r.2 i ∧
      (∀ j, j < 59 ∨ 62 ≤ j → t.index j = s.index j) ∧
      ∀ j, j ≠ 2 → j ≠ 3 → t.data j = s.data j := by
  obtain ⟨t,k,hk,ev,hSpent,hIdx,hData⟩ := spend_run d r.2 i s hs hL.goods hL.priceHigh
    hp ho.2 hL.ownerHigh hi hPrefix
  exact ⟨t,(Fragment.Run.ofBlock ev).mono hk,hSpent,hIdx,hData⟩

private def prepareBlock : Block := .seq (seekBlock 52 56 58 26)
  (.seq (seekBlock 54 57 58 27) (labelBlock 1 26))

private theorem prepare_run {P : ℚ → Prop} (s : Memory ℚ) (i g : ℕ) (hs : Safe P s)
    (hi : s.index 26 = i) (hg : s.index 27 = g) (h1 : P 1) (hNat : ∀ j ≤ i, P (j : ℚ)) :
    ∃ t, Block.Eval (Safe P) prepareBlock s (8*i+4*g+10) t ∧
      t.index 56 = s.index 52+i ∧ t.index 57 = s.index 54+g ∧ t.data 1 = (i : ℚ) ∧
      IndexFrame s t ∧ ∀ j, keptScalar j → t.data j = s.data j := by
  obtain ⟨u,eu,hud,_,huPtr,huIdx⟩ := seekBlock_correct P s 52 56 58 26 i
    (by decide) (by decide) (by decide) hi hs
  have gu : u.index 27 = g := (huIdx 27 (by decide) (by decide)).trans hg
  obtain ⟨v,ev,hvd,_,hvPtr,hvIdx⟩ := seekBlock_correct P u 54 57 58 27 g
    (by decide) (by decide) (by decide) gu eu.safe_end
  have iv : v.index 26 = i := (hvIdx 26 (by decide) (by decide)).trans
    ((huIdx 26 (by decide) (by decide)).trans hi)
  obtain ⟨t,et,htLab,htData,htIdx⟩ := label_run v 1 26 i (by decide) (by decide) iv ev.safe_end h1 hNat
  have eall := eu.seq (ev.seq et)
  have count : (4*i+3) + ((4*g+3)+(4*i+4)) = 8*i+4*g+10 := by omega
  refine ⟨t,by simpa only [prepareBlock,count] using eall,?_,?_,htLab,?_,?_⟩
  · exact (htIdx 56 (by decide)).trans ((hvIdx 56 (by decide) (by decide)).trans huPtr)
  · rw [htIdx 57 (by decide),hvPtr,huIdx 54 (by decide) (by decide)]
  · intro j hj
    rw [htIdx j (by omega),hvIdx j (by omega) (by omega),huIdx j (by omega) (by omega)]
  · intro j hj
    unfold keptScalar at hj
    rw [htData j (by omega) (by omega),hvd,hud]

private def written (drop give : Bool) (a b : ℕ) (label : ℚ) (data : ℕ → ℚ) (j : ℕ) : ℚ :=
  if give = true ∧ j = b then label else if drop = true ∧ j = a then 0 else data j

private def mutate (drop give : Bool) : Block :=
  .seq (if drop then .straight [.const 3 0, .store 56 3] else .skip)
    (if give then .op (.store 57 1) else .skip)

private theorem mutate_run {P : ℚ → Prop} (drop give : Bool) (s : Memory ℚ) (hs : Safe P s)
    (h0 : P 0) (ha : 4 ≤ s.index 56) :
    ∃ t k, k ≤ 3 ∧ Block.Eval (Safe P) (mutate drop give) s k t ∧ t.index = s.index ∧
      ∀ j, keptScalar j → t.data j = written drop give (s.index 56) (s.index 57) (s.data 1) s.data j := by
  let u := if drop then (s.putData 3 0).putData (s.index 56) 0 else s
  have hu : ∃ k ≤ 2, Block.Eval (Safe P)
      (if drop then .straight [.const 3 0, .store 56 3] else .skip) s k u := by
    cases drop
    · exact ⟨0,by decide,.skip hs⟩
    · let a := s.putData 3 0
      have hs' := putSafe hs 3 h0
      have ha' : Safe P (a.putData (a.index 56) (a.data 3)) := putSafe hs' _ (hs' 3)
      have e := (op_const s 3 0 hs hs').seq ((op_store a 56 3 hs' ha').seq (.skip ha'))
      simpa [a,u] using (show ∃ k ≤ 2, Block.Eval (Safe P)
        (.straight [.const 3 0, .store 56 3]) s k (a.putData (a.index 56) (a.data 3)) from
        ⟨2,le_rfl,e⟩)
  obtain ⟨k,hk,eu⟩ := hu
  have hui : u.index = s.index := by cases drop <;> rfl
  have hul : u.data 1 = s.data 1 := by
    cases drop <;> simp [u,show 1 ≠ s.index 56 by omega]
  have hud (j : ℕ) (hj : keptScalar j) :
      u.data j = if drop = true ∧ j = s.index 56 then 0 else s.data j := by
    have h3 : j ≠ 3 := by unfold keptScalar at hj; omega
    cases drop <;> simp [u,Memory.putData,Function.update_apply,h3]
  cases give
  · exact ⟨u,k+0,by omega,eu.seq (.skip eu.safe_end),hui,fun j hj => by
      simpa [written] using hud j hj⟩
  · let t := u.putData (u.index 57) (u.data 1)
    have hs' := eu.safe_end
    refine ⟨t,k+1,by omega,eu.seq (op_store u 57 1 hs' (putSafe hs' _ (hs' 1))),hui,?_⟩
    intro j hj
    simp [t,written,Memory.putData,Function.update_apply,hui,hul,hud j hj]

private def lowerCode : Block := .seq spendBlock (.seq (.op (.const 3 1))
  (.branch (.scalarLT 2 3) (mutate true true) (mutate true false)))

private theorem lower_run {P : ℚ → Prop} (d : RoundData.Packed) (owners : List ℕ) (i : ℕ)
    (s : Memory ℚ) (hs : Safe P s) (hL : Layout d s) (hp : PriceInput d s)
    (ho : ∀ g < d.goods, s.data (s.index 54+g) = (RoundKernel.owner d owners g : ℚ))
    (hi : s.data 1 = (i : ℚ)) (ha : 4 ≤ s.index 56) (h0 : P 0) (h1 : P 1)
    (hPrefix : ∀ k ≤ d.goods, P (spentPrefix d owners i k)) :
    ∃ t k, k ≤ spendCost d.goods+6 ∧ Block.Eval (Safe P) lowerCode s k t ∧ IndexFrame s t ∧
      (∀ j, keptScalar j → t.data j = written true (decide (RoundKernel.spent d owners i < 1))
         (s.index 56) (s.index 57) (i : ℚ) s.data j) := by
  obtain ⟨u,k,hk,eu,huSum,huIdx,huData⟩ := spend_run d owners i s hs hL.goods hL.priceHigh hp ho
    hL.ownerHigh hi hPrefix
  -- The spending scan also leaves the two prepared write pointers untouched.
  have hPtr : u.index 56 = s.index 56 ∧ u.index 57 = s.index 57 :=
    ⟨huIdx 56 (by decide), huIdx 57 (by decide)⟩
  let v := u.putData 3 1
  have hv : Safe P v := putSafe eu.safe_end 3 h1
  have ev : Block.Eval (Safe P) (.op (.const 3 1)) u 1 v := op_const u 3 1 eu.safe_end hv
  have htag : (Cond.scalarLT 2 3).test v = decide (RoundKernel.spent d owners i < 1) := by
    simp [Cond.test,v,huSum]
  have hLab : u.data 1 = (i : ℚ) := (huData 1 (by decide) (by decide)).trans hi
  have dataFrame (j : ℕ) (hj : keptScalar j) : v.data j = s.data j := by
    unfold keptScalar at hj
    simp [v,show j ≠ 3 by omega,huData j (by omega) (by omega)]
  by_cases h : RoundKernel.spent d owners i < 1
  · obtain ⟨t,l,hl,et,hti,htd⟩ := mutate_run true true v hv h0 (by simpa [v,hPtr.1] using ha)
    have test : (Cond.scalarLT 2 3).test v = true := by simp [htag,h]
    refine ⟨t,k+(1+(1+l+1)),by omega,eu.seq (ev.seq (.branchTrue test et)),?_,?_⟩
    · intro j hj; simpa [hti,v] using huIdx j (by omega : j < 59 ∨ 62 ≤ j)
    · intro j hj; simpa [h,hLab,v,hPtr.1,hPtr.2,dataFrame j hj,written] using htd j hj
  · obtain ⟨t,l,hl,et,hti,htd⟩ := mutate_run true false v hv h0 (by simpa [v,hPtr.1] using ha)
    have test : (Cond.scalarLT 2 3).test v = false := by simp [htag,h]
    refine ⟨t,k+(1+(1+l)),by omega,eu.seq (ev.seq (.branchFalse test et)),?_,?_⟩
    · intro j hj; simpa [hti,v] using huIdx j (by omega : j < 59 ∨ 62 ≤ j)
    · intro j hj; simpa [h,hLab,v,hPtr.1,hPtr.2,dataFrame j hj,written] using htd j hj

private def modeCode (upper : Bool) : Block :=
  if upper then mutate true true else
    .seq (.op (.addrConst 63 2))
      (.branch (.addrLT 25 63) (mutate false true) lowerCode)

/-- The fragment never calls a leaf selector. Candidates use tag/agent/good at 25/26/27. -/
def block (upper : Bool) : Block := .seq (.op (.addrConst 62 1))
  (.branch (.addrLT 25 62) .skip (.seq prepareBlock (modeCode upper)))

def fragment (upper : Bool) : Fragment := .ofBlock (block upper)
def cost (n m : ℕ) : ℕ := 8*n+14*m+30

private def gives (upper agent : Bool) (d : RoundData.Packed) (r : Roster) (i : ℕ) : Bool :=
  !agent || upper || decide (RoundKernel.spent d r.2 i < 1)

private theorem mode_run {P : ℚ → Prop} (upper agent : Bool) (d : RoundData.Packed)
    (r : Roster) (i : ℕ) (s : Memory ℚ) (hs : Safe P s) (hL : Layout d s)
    (hp : PriceInput d s) (ho : RosterInput d r s) (ha : 4 ≤ s.index 56)
    (hTag : s.index 25 = if agent then 2 else 1) (hupper : upper = true → agent = true)
    (hi : s.data 1 = (i : ℚ)) (h0 : P 0) (h1 : P 1)
    (hPrefix : ∀ k ≤ d.goods, P (spentPrefix d r.2 i k)) :
    ∃ t k, k ≤ spendCost d.goods+9 ∧ Block.Eval (Safe P) (modeCode upper) s k t ∧ IndexFrame s t ∧
      (∀ j, keptScalar j → t.data j = written agent (gives upper agent d r i)
        (s.index 56) (s.index 57) (i : ℚ) s.data j) := by
  cases upper
  · let z := s.putIndex 63 2
    have hz : Safe P z := hs
    have ez := op_addrConst s 63 2 hs hz
    have hzIdx : IndexFrame s z := fun j hj => by simp [z,show j ≠ 63 by omega]
    have hzTag : z.index 25 = if agent then 2 else 1 := by simpa [z] using hTag
    cases agent
    · have hc : (Cond.addrLT 25 63).test z = true := by simp [Cond.test,z,hTag]
      obtain ⟨t,k,hk,et,htIdx,htd⟩ := mutate_run false true z hz h0 (by simpa [z] using ha)
      refine ⟨t,1+(1+k+1),by unfold spendCost; omega,ez.seq (.branchTrue hc et),?_,?_⟩
      · intro j hj; rw [htIdx,hzIdx j hj]
      · intro j hj; simpa [gives,z,hi] using htd j hj
    · have hc : (Cond.addrLT 25 63).test z = false := by simp [Cond.test,z,hTag]
      have hzp : PriceInput d z := by intro j hj; simpa [z] using hp j hj
      have hzo : ∀ j < d.goods, z.data (z.index 54+j) = (RoundKernel.owner d r.2 j : ℚ) := by
        intro j hj; simpa [z] using ho.2 j hj
      obtain ⟨t,k,hk,et,htIdx,htd⟩ := lower_run d r.2 i z hz (hL.transport hzIdx) hzp hzo hi
        (by simpa [z] using ha) h0 h1 hPrefix
      refine ⟨t,1+(1+k),by omega,ez.seq (.branchFalse hc et),hzIdx.trans htIdx,?_⟩
      · intro j hj; simpa [gives,z] using htd j hj
  · have h : agent = true := hupper rfl
    subst agent
    obtain ⟨t,k,hk,ev,hidx,hd⟩ := mutate_run true true s hs h0 ha
    refine ⟨t,k,by unfold spendCost; omega,ev,?_,?_⟩
    · intro j _; rw [hidx]
    · intro j hj; simpa [gives,hi] using hd j hj

private theorem nonempty_run {P : ℚ → Prop} (upper agent : Bool) (d : RoundData.Packed)
    (r : Roster) (i g : ℕ) (s : Memory ℚ) (hs : Safe P s) (hL : Layout d s)
    (hp : PriceInput d s) (ho : RosterInput d r s) (hTag : s.index 25 = if agent then 2 else 1)
    (hi : s.index 26 = i) (hg : s.index 27 = g) (hupper : upper = true → agent = true)
    (h0 : P 0) (h1 : P 1) (hNat : ∀ j ≤ i, P (j : ℚ))
    (hPrefix : ∀ k ≤ d.goods, P (spentPrefix d r.2 i k)) :
    ∃ t k, k ≤ 8*i+4*g+spendCost d.goods+19 ∧
      Block.Eval (Safe P) (.seq prepareBlock (modeCode upper)) s k t ∧ IndexFrame s t ∧
      ∀ j, keptScalar j → t.data j = written agent (gives upper agent d r i)
        (s.index 52+i) (s.index 54+g) (i : ℚ) s.data j := by
  obtain ⟨z,ez,za,zb,zi,zidx,zd⟩ := prepare_run s i g hs hi hg h1 hNat
  have hp' : PriceInput d z := by
    intro j hj
    rw [zidx 12 (by decide),zd _ (Or.inr (by have := hL.priceHigh; omega))]
    exact hp j hj
  have ho' : RosterInput d r z := by
    constructor
    · intro j hj
      rw [zidx 52 (by decide),zd _ (Or.inr (by have := hL.activeHigh; omega))]
      exact ho.1 j hj
    · intro j hj
      rw [zidx 54 (by decide),zd _ (Or.inr (by have := hL.ownerHigh; omega))]
      exact ho.2 j hj
  obtain ⟨t,k,hk,ev,ti,td⟩ := mode_run upper agent d r i z ez.safe_end (hL.transport zidx) hp' ho'
    (by rw [za]; have := hL.activeHigh; omega) ((zidx 25 (by decide)).trans hTag) hupper zi h0 h1 hPrefix
  refine ⟨t,(8*i+4*g+10)+k,by omega,ez.seq ev,zidx.trans ti,?_⟩
  intro j hj
  simpa [written,za,zb,zd j hj] using td j hj

private theorem read_set {α : Type} (z : α) (xs : List α) (x : α) (i j : ℕ)
    (hj : j < xs.length) : PreparationMatrixWire.readCell z (xs.set i x) j =
      if j = i then x else PreparationMatrixWire.readCell z xs j := by
  rw [PreparationMatrixWire.readCell, PreparationMatrixWire.readCell,
    List.headD_eq_head?_getD, List.headD_eq_head?_getD, List.head?_drop, List.head?_drop,
    List.getElem?_eq_getElem (by simpa using hj), List.getElem?_eq_getElem hj]
  simp [List.getElem_set,eq_comm]

private theorem roster_written (d : RoundData.Packed) (r : Roster) {s t : Memory ℚ}
    (hs : Layout d s) (h : RosterInput d r s) (sz : RoundKernel.Sized d r)
    (fr : IndexFrame s t) (a b : Bool) (i g : ℕ) (hi : i < d.agents) (hg : g < d.goods)
    (hd : ∀ j, keptScalar j → t.data j = written a b (s.index 52+i) (s.index 54+g)
      (i : ℚ) s.data j) :
    RosterInput d (if a then r.1.set i false else r.1, if b then r.2.set g i else r.2) t := by
  constructor
  · intro j hj
    have hne : s.index 52+j ≠ s.index 54+g := by rcases hs.separate with H|H <;> omega
    rw [fr 52 (by decide),hd _ (Or.inr (by have := hs.activeHigh; omega))]
    have hj' : j < r.1.length := by rwa [sz.1]
    by_cases e : j = i
    · subst j
      cases a <;> simp [written,hne,read_set _ _ _ _ _ hj',activeValue,h.1 i hj]
    · cases a <;> simp [written,hne,e,read_set _ _ _ _ _ hj',h.1 j hj]
  · intro j hj
    have hne : s.index 54+j ≠ s.index 52+i := by rcases hs.separate with H|H <;> omega
    rw [fr 54 (by decide),hd _ (Or.inr (by have := hs.ownerHigh; omega))]
    have hj' : j < r.2.length := by rwa [sz.2.1]
    by_cases e : j = g
    · subst j
      cases b <;> simp [written,hne,RoundKernel.owner,read_set _ _ _ _ _ hj',h.2 g hj]
    · cases b <;> simp [written,hne,e,RoundKernel.owner,read_set _ _ _ _ _ hj',h.2 j hj]

/-- Unmodified scalar cells include the sentinel, the full price/support payload, and
any cells outside the two roster windows. -/
def DataFrame (d : RoundData.Packed) (s t : Memory ℚ) : Prop :=
  ∀ j, (j = 0 ∨ 4 ≤ j) → (j < s.index 52 ∨ s.index 52+d.agents ≤ j) →
    (j < s.index 54 ∨ s.index 54+d.goods ≤ j) → t.data j = s.data j

private theorem head_mem (xs : List ℕ) (h : xs.isEmpty = false) : xs.headD 0 ∈ xs := by
  cases xs <;> simp_all

private theorem expected_good_valid (d : RoundData.Packed) (r : Roster)
    (h : (RoundKernel.goodLeaves d r).isEmpty = false) :
    let g := (RoundKernel.goodLeaves d r).headD 0
    (RoundKernel.bidders d r.1 g).headD 0 < d.agents ∧ g < d.goods := by
  let g := (RoundKernel.goodLeaves d r).headD 0
  have hg : g ∈ RoundKernel.goodLeaves d r := head_mem _ h
  have H := List.mem_filter.mp (show g ∈ _ from hg)
  have hlen : (RoundKernel.bidders d r.1 g).length = 1 := by
    simpa using (Bool.and_eq_true_iff.mp H.2).2
  have hne : (RoundKernel.bidders d r.1 g).isEmpty = false := by
    cases he : RoundKernel.bidders d r.1 g with
    | nil => simp [he] at hlen
    | cons a as => rfl
  have hi := head_mem _ hne
  exact ⟨List.mem_range.mp (List.mem_filter.mp (show _ ∈ _ from hi)).1,List.mem_range.mp H.1⟩

private theorem expected_agent_valid (d : RoundData.Packed) (r : Roster)
    (h : (RoundKernel.agentLeaves d r).isEmpty = false) :
    let i := (RoundKernel.agentLeaves d r).headD 0
    i < d.agents ∧ (RoundKernel.neighbors d r i).headD 0 < d.goods := by
  let i := (RoundKernel.agentLeaves d r).headD 0
  have hi : i ∈ RoundKernel.agentLeaves d r := head_mem _ h
  have H := List.mem_filter.mp (show i ∈ _ from hi)
  have hlen : (RoundKernel.neighbors d r i).length = 1 := by
    simpa using (Bool.and_eq_true_iff.mp H.2).2
  have hne : (RoundKernel.neighbors d r i).isEmpty = false := by
    cases he : RoundKernel.neighbors d r i with
    | nil => simp [he] at hlen
    | cons a as => rfl
  have hg := head_mem _ hne
  exact ⟨List.mem_range.mp H.1,List.mem_range.mp (List.mem_filter.mp (show _ ∈ _ from hg)).1⟩

theorem expected_valid (upper : Bool) (d : RoundData.Packed) (r : Roster) :
    valid upper d (expected upper d r) := by
  cases upper <;> cases hg : (RoundKernel.goodLeaves d r).isEmpty <;>
    cases ha : (RoundKernel.agentLeaves d r).isEmpty <;> simp [expected,valid,hg,ha] <;>
    first
    | simpa only [List.headD_eq_head?_getD] using expected_good_valid d r hg
    | simpa only [List.headD_eq_head?_getD] using expected_agent_valid d r ha

/-- The local roster writes preserve every price supplied by the previous stage. -/
theorem PriceInput.transport {d : RoundData.Packed} {s t : Memory ℚ} (hp : PriceInput d s)
    (hL : Layout d s) (hi : IndexFrame s t) (hd : DataFrame d s t) : PriceInput d t := by
  intro g hg
  have hBelow := hL.priceBelow hg
  rw [hi 12 (by decide),hd _ (Or.inr (by have := hL.priceHigh; omega))
    (Or.inl (hBelow.trans_le hL.active)) (Or.inl (hBelow.trans_le hL.owners))]
  exact hp g hg

/-- Execution of a candidate packet. The `expected`/`result_expected` adapter discharges
`RoundKernel.leafStep` without re-running the external selector. -/
theorem run_candidate (upper : Bool) (d : RoundData.Packed) (r : Roster) (c : Candidate)
    (s : Memory ℚ) (P : ℚ → Prop) (hs : ∀ j, P (s.data j)) (hL : Layout d s)
    (hp : PriceInput d s) (ho : RosterInput d r s) (hsz : RoundKernel.Sized d r)
    (hABI : candidateABI c s) (hc : valid upper d c) (h0 : P 0) (h1 : P 1)
    (hNat : ∀ j ≤ d.agents, P (j : ℚ))
    (hPrefix : ∀ i < d.agents, ∀ k ≤ d.goods, P (spentPrefix d r.2 i k)) :
    ∃ t, (fragment upper).Run P s (cost d.agents d.goods) t ∧
      RosterInput d (result upper d r c) t ∧ IndexFrame s t ∧ DataFrame d s t := by
  let z := s.putIndex 62 1
  have ez : Block.Eval (Safe P) (.op (.addrConst 62 1)) s 1 z := op_addrConst s 62 1 hs hs
  have zi : IndexFrame s z := fun j hj => by simp [z,show j ≠ 62 by omega]
  have step (agent : Bool) (i g : ℕ) (hi : i < d.agents) (hg : g < d.goods)
      (htag : s.index 25 = if agent then 2 else 1) (hai : s.index 26 = i) (hag : s.index 27 = g)
      (hu : upper = true → agent = true) :
      ∃ t, (fragment upper).Run P s (cost d.agents d.goods) t ∧
        RosterInput d (if agent then r.1.set i false else r.1,
          if gives upper agent d r i then r.2.set g i else r.2) t ∧
          IndexFrame s t ∧ DataFrame d s t := by
    have tag : (Cond.addrLT 25 62).test z = false := by cases agent <;> simp [Cond.test,z,htag]
    have hzp : PriceInput d z := by intro j hj; simpa [z] using hp j hj
    have hzo : RosterInput d r z := by simpa [RosterInput,z] using ho
    obtain ⟨t,k,hk,et,ti,td⟩ := nonempty_run upper agent d r i g z hs (hL.transport zi) hzp hzo
      (by simpa [z] using htag) (by simpa [z] using hai) (by simpa [z] using hag) hu h0 h1
      (fun j hj => hNat j (hj.trans hi.le)) (hPrefix i hi)
    have fi := zi.trans ti
    have hd : ∀ j, keptScalar j → t.data j = written agent (gives upper agent d r i)
        (s.index 52+i) (s.index 54+g) (i : ℚ) s.data j := by
      intro j hj; simpa [z] using td j hj
    have run := ez.seq (.branchFalse tag et : Block.Eval (Safe P)
      (.branch (.addrLT 25 62) .skip (.seq prepareBlock (modeCode upper))) z (1+k) t)
    refine ⟨t,(Fragment.Run.ofBlock run).mono (by unfold cost spendCost at *; omega),
      roster_written d r hL ho hsz fi agent _ i g hi hg hd,fi,?_⟩
    intro j hJ ha hb
    simpa [written,show j ≠ s.index 52+i by omega,show j ≠ s.index 54+g by omega] using hd j hJ
  cases c with
  | none =>
    have tag : (Cond.addrLT 25 62).test z = true := by simpa [candidateABI,Cond.test,z] using hABI
    have run := ez.seq (.branchTrue tag (.skip hs) : Block.Eval (Safe P)
      (.branch (.addrLT 25 62) .skip (.seq prepareBlock (modeCode upper))) z 2 z)
    exact ⟨z,(Fragment.Run.ofBlock run).mono (by unfold cost; omega),
      by simpa [RosterInput,z,result] using ho,zi,fun _ _ _ _ => rfl⟩
  | good i g =>
    rcases hc with ⟨hu,hi,hg⟩
    rcases hABI with ⟨ht,hai,hag⟩
    simpa [result,gives] using step false i g hi hg ht hai hag (by simp [hu])
  | agent i g =>
    rcases hc with ⟨hi,hg⟩
    rcases hABI with ⟨ht,hai,hag⟩
    simpa [result,gives] using step true i g hi hg ht hai hag (fun _ => rfl)

/-- A linear height bound for every prefix of the exact spending sum. -/
theorem spentPrefix_height (d : RoundData.Packed) (owners : List ℕ) (i L k : ℕ)
    (h : ∀ g < d.goods, Height L (RoundData.price d g)) (hk : k ≤ d.goods) :
    Height (1+(L+1)*k) (spentPrefix d owners i k) := by
  have hzero (E : ℕ) : Height E 0 := by simp [Height,Nat.one_le_two_pow]
  induction k with
  | zero => simp [spentPrefix, hzero]
  | succ j ih =>
    have ht : Height L (spendTerm d owners i j) := by
      unfold spendTerm
      split
      · exact h j (by omega)
      · exact hzero L
    rw [spentPrefix_succ]
    have eq : 1+(L+1)*(j+1) = (1+(L+1)*j)+L+1 := by rw [Nat.mul_succ]; omega
    rw [eq]
    exact (ih (by omega)).add ht

private theorem natHeight (n j : ℕ) (hj : j ≤ n) : Height (n+1) (j : ℚ) := by
  have hn : j ≤ 2^(n+1) := hj.trans ((Nat.le_succ n).trans Nat.lt_two_pow_self.le)
  simpa [Height] using (And.intro hn (Nat.one_le_two_pow (n := n+1)))

def budget (d : RoundData.Packed) (L : ℕ) : ℕ := max (d.agents+1) (1+(L+1)*d.goods)

/-- Exact bounded scalar trace for one lower or upper `leafStep`, conditional on the
selector delivering the prescribed candidate. -/
theorem run_leafStep (upper : Bool) (d : RoundData.Packed) (r : Roster) (s : Memory ℚ) (L : ℕ)
    (hs : ∀ j, Height (budget d L) (s.data j)) (hL : Layout d s) (hp : PriceInput d s)
    (ho : RosterInput d r s) (hsz : RoundKernel.Sized d r) (hABI : candidateABI (expected upper d r) s)
    (hPrice : ∀ g < d.goods, Height L (RoundData.price d g)) :
    ∃ t, (fragment upper).Run (Height (budget d L)) s (cost d.agents d.goods) t ∧
      RosterInput d (RoundKernel.leafStep upper d r) t ∧ IndexFrame s t ∧ DataFrame d s t := by
  have hNat (j : ℕ) (hj : j ≤ d.agents) : Height (budget d L) (j : ℚ) :=
    (natHeight d.agents j hj).mono (le_max_left ..)
  have h0 : Height (budget d L) (0 : ℚ) := by simp [Height,Nat.one_le_two_pow]
  have h1 : Height (budget d L) (1 : ℚ) := by simp [Height,Nat.one_le_two_pow]
  obtain ⟨t,run,hr,hi,hd⟩ := run_candidate upper d r _ s _ hs hL hp ho hsz hABI
    (expected_valid upper d r) h0 h1 hNat (fun i _ k hk =>
      (spentPrefix_height d r.2 i L k hPrice hk).mono
        ((Nat.add_le_add_left (Nat.mul_le_mul_left (L+1) hk) 1).trans (le_max_right ..)))
  exact ⟨t,run,result_expected upper d r ▸ hr,hi,hd⟩

private def initActive : Block := .seq (labelBlock 0 8)
  (.seq (.op (.const 3 1)) (fillBlock 3 52 56 58 8))

private def initOwners : Block := fillBlock 0 54 57 58 9

/-- Upper mode keeps the supplied singleton-owner seeds; lower mode fills all owners with `n`. -/
def initBlock (upper : Bool) : Block := .seq initActive (if upper then .skip else initOwners)

def initFragment (upper : Bool) : Fragment := .ofBlock (initBlock upper)

def initCost (n m : ℕ) : ℕ := 9*n+5*m+11

private theorem active_seed {P : ℚ → Prop} (d : RoundData.Packed) (s : Memory ℚ)
    (h : Layout d s) (hs : Safe P s) (h1 : P 1) (hNat : ∀ j ≤ d.agents, P (j : ℚ)) :
    ∃ t, Block.Eval (Safe P) initActive s (9*d.agents+8) t ∧ IndexFrame s t ∧
      t.data 0 = (d.agents : ℚ) ∧ (∀ i < d.agents, t.data (t.index 52+i) = 1) ∧
      ∀ j, 4 ≤ j → (j < s.index 52 ∨ s.index 52+d.agents ≤ j) → t.data j = s.data j := by
  obtain ⟨u,eu,hNum,hud,hui⟩ := label_run s 0 8 d.agents (by decide) (by decide) h.agents hs h1 hNat
  let v := u.putData 3 1
  have hv : Safe P v := putSafe eu.safe_end 3 h1
  have ev := op_const u 3 1 eu.safe_end hv
  have hvi : IndexFrame s v := fun j hj => hui j (by omega)
  have hLv := h.transport hvi
  obtain ⟨t,et,ha,hdf,_,_,hif⟩ := fillBlock_correct P v 3 52 56 58 8 d.agents
    (by decide) (by decide) (by decide) hLv.agents (by have := hLv.activeHigh; omega) hv
  have hti : IndexFrame s t := fun j hj => (hif j (by omega) (by omega)).trans (hvi j hj)
  have run := eu.seq (ev.seq et)
  have count : (4*d.agents+4) + (1+(5*d.agents+3)) = 9*d.agents+8 := by omega
  refine ⟨t,by simpa only [initActive,count] using run,hti,?_,?_,?_⟩
  · rw [hdf 0 (Or.inl (by have := hLv.activeHigh; omega))]
    simpa [v] using hNum
  · intro i hi
    rw [hif 52 (by decide) (by decide), ha i hi]; simp [v]
  · intro j hj hOut
    have hvBase : v.index 52 = s.index 52 := hvi 52 (by decide)
    rw [hdf j (by simpa only [hvBase] using hOut)]
    simp [v,show j ≠ 3 by omega,hud j (by omega) (by omega)]

private theorem start_active (upper : Bool) (d : RoundData.Packed) (i : ℕ) (hi : i < d.agents) :
    PreparationMatrixWire.readCell false (RoundKernel.start upper d).1 i = true := by
  change PreparationMatrixWire.readCell false (List.replicate d.agents true) i = true
  rw [PreparationMatrixWire.readCell, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_eq_getElem (by simpa using hi)]
  simp

/-- Exact singleton seed for either initial roster, stated as a cell formula. -/
theorem start_owner (upper : Bool) (d : RoundData.Packed) (g : ℕ) (hg : g < d.goods) :
    RoundKernel.owner d (RoundKernel.start upper d).2 g =
      let bs := RoundKernel.bidders d (List.replicate d.agents true) g
      if upper && decide (bs.length = 1) then bs.headD d.agents else d.agents := by
  unfold RoundKernel.owner RoundKernel.start
  dsimp only
  rw [PreparationMatrixWire.readCell, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_eq_getElem (by simpa using hg)]
  simp

/-- Initialization may reset scalar 0; all other non-scratch cells outside the roster are framed. -/
def StartDataFrame (d : RoundData.Packed) (s t : Memory ℚ) : Prop :=
  ∀ j, 4 ≤ j → (j < s.index 52 ∨ s.index 52+d.agents ≤ j) →
    (j < s.index 54 ∨ s.index 54+d.goods ≤ j) → t.data j = s.data j

/-- Native initialization: both modes reset the sentinel and active flags. For upper mode,
`upperSeeds` supplies the original singleton owners in the owner window; this fragment never
runs the singleton selector. -/
theorem run_start_framed (upper : Bool) (d : RoundData.Packed) (s : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ j, P (s.data j)) (hL : Layout d s) (h1 : P 1)
    (hNat : ∀ j ≤ d.agents, P (j : ℚ))
    (upperSeeds : upper = true → ∀ g < d.goods,
      s.data (s.index 54+g) = (RoundKernel.owner d (RoundKernel.start true d).2 g : ℚ)) :
    ∃ t, (initFragment upper).Run P s (initCost d.agents d.goods) t ∧
      RosterInput d (RoundKernel.start upper d) t ∧ IndexFrame s t ∧ t.data 0 = (d.agents : ℚ) ∧
      StartDataFrame d s t := by
  obtain ⟨u,eu,hui,hSent,hAct,hfr⟩ := active_seed d s hL hs h1 hNat
  have hLu := hL.transport hui
  cases upper
  · obtain ⟨t,et,hown,hdf,_,_,hif⟩ := fillBlock_correct P u 0 54 57 58 9 d.goods
      (by decide) (by decide) (by decide) hLu.goods (by have := hLu.ownerHigh; omega) eu.safe_end
    have it : IndexFrame s t := fun j hj => (hif j (by omega) (by omega)).trans (hui j hj)
    refine ⟨t,(Fragment.Run.ofBlock (eu.seq et)).mono (by unfold initCost; omega),?_,it,?_,?_⟩
    · constructor
      · intro i hi
        rw [start_active false d i hi,hif 52 (by decide) (by decide)]
        rw [hdf _ (by rcases hLu.separate with H|H <;> omega)]
        exact hAct i hi
      · intro g hg
        simp [start_owner false d g hg,hif 54 (by decide) (by decide),hown g hg,hSent]
    · exact (hdf 0 (Or.inl (by have := hLu.ownerHigh; omega))).trans hSent
    · intro j hj ha ho
      have he : u.index 54 = s.index 54 := hui 54 (by decide)
      exact (hdf j (by simpa only [he] using ho)).trans (hfr j hj ha)
  · refine ⟨u,(Fragment.Run.ofBlock (eu.seq (.skip eu.safe_end))).mono (by unfold initCost; omega),
      ?_,hui,hSent,fun j hj ha _ => hfr j hj ha⟩
    constructor
    · intro i hi; rw [start_active true d i hi]; exact hAct i hi
    · intro g hg
      rw [hui 54 (by decide),hfr _ (by have := hL.ownerHigh; omega)
        (by rcases hL.separate with H|H <;> omega)]
      exact upperSeeds rfl g hg

/-- Native initialization: both modes reset the sentinel and active flags. For upper mode,
`upperSeeds` supplies the original singleton owners in the owner window; this fragment never
runs the singleton selector. -/
theorem run_start (upper : Bool) (d : RoundData.Packed) (s : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ j, P (s.data j)) (hL : Layout d s) (h1 : P 1)
    (hNat : ∀ j ≤ d.agents, P (j : ℚ))
    (upperSeeds : upper = true → ∀ g < d.goods,
      s.data (s.index 54+g) = (RoundKernel.owner d (RoundKernel.start true d).2 g : ℚ)) :
    ∃ t, (initFragment upper).Run P s (initCost d.agents d.goods) t ∧
      RosterInput d (RoundKernel.start upper d) t ∧ IndexFrame s t ∧ t.data 0 = (d.agents : ℚ) ∧
      ∀ j, 4 ≤ j → j < dataEnd d → t.data j = s.data j := by
  obtain ⟨t,run,hr,hi,hSent,hFrame⟩ := run_start_framed upper d s P hs hL h1 hNat upperSeeds
  refine ⟨t,run,hr,hi,hSent,?_⟩
  intro j hj hEnd
  exact hFrame j hj (Or.inl (hEnd.trans_le hL.active)) (Or.inl (hEnd.trans_le hL.owners))

end EF1FPO.V5RoundLeafUpdateRAM
