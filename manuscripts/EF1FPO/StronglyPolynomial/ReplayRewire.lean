import EF1FPO.StronglyPolynomial.NativeSearchSetup
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Reuse native `primitiveBlock` and `pathBlock` to reinstall dense index
links after BitRAM. The frame supported by BitRAM covers even aliases, and
this bridge converts those preserved aliases back to the dense replay layout. -/
set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.ReplayRewire

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup

structure Entry (D n F : ℕ) (m : Mem) : Prop where
  dim : m.index 320=D
  signed : m.index 324=(layout D).a
  center : m.index 328=(layout D).c
  count : m.index 76=n
  factor : m.index 236=F
  names : m.index 666=primitive F D
  left : m.index 612=dir F D n false
  right : m.index 614=dir F D n true
  headerLeft : m.index 600=hdr F D n false 0
  headerRight : m.index 602=hdr F D n true 0
  rowLeft : m.index 616=head F D n false 0
  rowRight : m.index 618=head F D n true 0

def initOps : List Boot.AddressOp :=
  [.copy 0 320,.copy 4 324,.copy 6 328,.incr 84 76,
   .copy 141 666,.copy 142 612,.copy 143 614,.copy 144 600,.copy 145 602,.copy 146 616,.copy 147 618]

def block : Block := .seq (Boot.program initOps) (.seq primitiveBlock
  (.seq (pathBlock 142 144 146) (.seq (pathBlock 143 145 147) (.straight [.const 310 0,.const 311 0]))))

def fragment : Fragment := Fragment.ofBlock block

def clock (D n : ℕ) : ℕ := 19+10*D+2*pathCost n

structure Ready (D n F : ℕ) (m : Mem) : Prop where
  names : ∀ i < D, m.index (primitive F D+i)=factor F i
  signedHop : ∀ i < D, m.index (factor F i)=(layout D).a+i
  centerHop : ∀ i < D, m.index ((layout D).a+i)=(layout D).c+i
  directory : ∀ side i, i < n → m.index (dir F D n side+i)=hdr F D n side i
  heads : ∀ side i, i < n → m.index (hdr F D n side i)=head F D n side i
  empty : ∀ side i, i < n → m.index (hdr F D n side i+1)=0
  latch : m.data 310=0
  zero : m.data 311=0

instance : Fragment.FixedAccess fragment := by unfold fragment; infer_instance

set_option maxHeartbeats 1200000 in
theorem fragment_correct (D n F W : ℕ) (m : Mem) (safe : Safe W m)
    (separation : (layout D).a+D ≤ F) (entry : Entry D n F m) :
    ∃ t, fragment.Run (fun q : ℚ => ratBits q ≤ W) m (clock D n) t ∧ Ready D n F t ∧
      (∀ i, i ≠ 310 → i ≠ 311 → t.data i=m.data i) ∧
      (∀ i < 141, i ≠ 0 → i ≠ 4 → i ≠ 6 → i ≠ 84 → t.index i=m.index i) ∧
      (∀ i, ¬indexWritten D n F i → t.index i=m.index i) := by
  let A := (layout D).a
  let C := (layout D).c
  let dl := dir F D n false
  let dr := dir F D n true
  let hl := hdr F D n false 0
  let hr := hdr F D n true 0
  let pl := head F D n false 0
  let pr := head F D n true 0
  have highA : 232 ≤ A := by simp [A,layout,matrixOrigin]; omega
  have geom : F+2*D=dl ∧ dl+n=dr ∧ dr+n=hl ∧ hl+2*n=hr ∧ hr+2*n=pl ∧
      pl+n*(n+1)=pr ∧ pr+n*(n+1)=endAddr F D n := by
    simp [dl,dr,hl,hr,pl,pr,dir,hdr,head,endAddr]
    repeat' constructor
    all_goals ring
  obtain ⟨g1,g2,g3,g4,g5,g6,g7⟩ := geom
  let r := Boot.applyOps initOps m
  have init : Block.Eval (Safe W) (Boot.program initOps) m 11 r :=
    Boot.ops_spec (fun q : ℚ => ratBits q ≤ W) initOps m safe
  have ra : r.index 4 = A := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.signed,A]
  have rc : r.index 6 = C := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.center,C]
  have r0 : r.index 0 = D := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.dim]
  have r76 : r.index 76 = n := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.count]
  have r84 : r.index 84 = n+1 := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.count]
  have r236 : r.index 236 = F := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.factor]
  have r141 : r.index 141 = primitive F D := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.names]
  have r142 : r.index 142 = dl := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.left,dl]
  have r143 : r.index 143 = dr := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.right,dr]
  have r144 : r.index 144 = hl := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.headerLeft,hl]
  have r145 : r.index 145 = hr := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.headerRight,hr]
  have r146 : r.index 146 = pl := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.rowLeft,pl]
  have r147 : r.index 147 = pr := by simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,entry.rowRight,pr]
  obtain ⟨b,primRun,bData,bMap,bFrame⟩ := primitive_correct D F A C W r init.safe_end r0 r236 r141 ra rc highA separation
  have bLow (i : ℕ) (hi : i < 156) : b.index i = r.index i := bFrame i (.inl hi) (by omega) (by omega)
  obtain ⟨l,lRun,lData,lPaths,lFrame⟩ := path_correct 142 144 146 n dl hl pl W b primRun.safe_end
    (by decide) (by decide) (by decide) ((bLow 76 (by decide)).trans r76) ((bLow 84 (by decide)).trans r84)
    ((bLow 142 (by decide)).trans r142) ((bLow 144 (by decide)).trans r144) ((bLow 146 (by decide)).trans r146)
    (by omega) (by omega)
  have lLow (i : ℕ) (hi : i < 156) : l.index i = r.index i :=
    (lFrame i (.inl (by omega)) (by omega) (by omega)).trans (bLow i hi)
  obtain ⟨h,hRun,hData,hPaths,hFrame⟩ := path_correct 143 145 147 n dr hr pr W l lRun.safe_end
    (by decide) (by decide) (by decide) ((lLow 76 (by decide)).trans r76) ((lLow 84 (by decide)).trans r84)
    ((lLow 143 (by decide)).trans r143) ((lLow 145 (by decide)).trans r145) ((lLow 147 (by decide)).trans r147)
    (by omega) (by omega)
  have hLow (i : ℕ) (hi : i < 156) : h.index i = r.index i :=
    (hFrame i (.inl (by omega)) (by omega) (by omega)).trans (lLow i hi)
  have safeZero : ratBits (0:ℚ) ≤ W := by
    have h := safe 0
    unfold ratBits at h
    change 3 ≤ W
    omega
  let h₁ := h.putData 310 0
  let t := h₁.putData 311 0
  have sh₁ : Safe W h₁ := Memory.AllData.putData (P := fun q : ℚ => ratBits q ≤ W) hRun.safe_end 310 safeZero
  have st : Safe W t := Memory.AllData.putData (P := fun q : ℚ => ratBits q ≤ W) sh₁ 311 safeZero
  have zRun : Block.Eval (Safe W) (Block.straight [.const 310 0,.const 311 0]) h 2 t :=
    (Block.Eval.op_const h 310 0 hRun.safe_end sh₁).seq ((Block.Eval.op_const h₁ 311 0 sh₁ st).seq (.skip st))
  have fIdx (i : ℕ) : t.index i = h.index i := rfl
  have dict (side : Bool) (i : ℕ) (hi : i<n) : t.index (dir F D n side+i)=hdr F D n side i ∧
      t.index (hdr F D n side i)=head F D n side i ∧ t.index (hdr F D n side i+1)=0 := by
    cases side
    · obtain ⟨a,b,c⟩ := lPaths i hi
      have key (j : ℕ) (range : (dl ≤ j ∧ j < dl+n) ∨ (hl ≤ j ∧ j < hl+2*n)) : t.index j = l.index j :=
        (fIdx j).trans (hFrame j (.inr (by omega)) (by omega) (by omega))
      have hd : hdr F D n false i = hl+2*i := by simp [hl,hdr]
      have hp : head F D n false i = pl+(n+1)*i := by simp [pl,head]
      rw [hd,hp]
      exact ⟨(key _ (by exact .inl ⟨by omega,by omega⟩)).trans a,
        (key _ (by exact .inr ⟨by omega,by omega⟩)).trans b,
        (key _ (by exact .inr ⟨by omega,by omega⟩)).trans c⟩
    · obtain ⟨a,b,c⟩ := hPaths i hi
      have hd : hdr F D n true i = hr+2*i := by simp [hr,hdr]
      have hp : head F D n true i = pr+(n+1)*i := by simp [pr,head]
      rw [hd,hp]
      exact ⟨(fIdx _).trans a,
        (fIdx _).trans b,(fIdx _).trans c⟩
  have keepMap (j : ℕ) (hs : (A≤j ∧ j<A+D) ∨ (F≤j ∧ j<F+2*D)) : t.index j = b.index j :=
    (fIdx j).trans ((hFrame j (.inr (by omega)) (by omega) (by omega)).trans
      (lFrame j (.inr (by omega)) (by omega) (by omega)))
  have full : fragment.Run (fun q : ℚ => ratBits q ≤ W) m
      (11 + (10*D+6 + (pathCost n + (pathCost n + 2)))) t :=
    Fragment.Run.ofBlock (init.seq (primRun.seq (lRun.seq (hRun.seq zRun))))
  have dat : h.data = m.data := hData.trans (lData.trans (bData.trans (Boot.ops_data initOps m)))
  refine ⟨t,full.mono (by unfold clock; omega),?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,fun side i hi => (dict side i hi).1,fun side i hi => (dict side i hi).2.1,
      fun side i hi => (dict side i hi).2.2,by simp [t,h₁],by simp [t]⟩
    · intro i hi
      exact (keepMap _ (.inr (by simp [primitive]; omega))).trans (bMap i hi).1
    · intro i hi
      exact (keepMap _ (.inr (by simp [factor]; omega))).trans (bMap i hi).2.1
    · intro i hi
      exact (keepMap _ (.inl (by change A ≤ A+i ∧ A+i < A+D; omega))).trans (bMap i hi).2.2
  · intro i h310 h311
    simpa [t,h₁,h310,h311] using congrFun dat i
  · intro i hi h0 h4 h6 h84
    have h141 : i ≠ 141 ∧ i ≠ 142 ∧ i ≠ 143 ∧ i ≠ 144 ∧ i ≠ 145 ∧ i ≠ 146 ∧ i ≠ 147 := by omega
    obtain ⟨x1,x2,x3,x4,x5,x6,x7⟩ := h141
    exact (hLow i (by omega)).trans (by
      simp [r,initOps,Boot.applyOps,Boot.AddressOp.apply,h0,h4,h6,h84,x1,x2,x3,x4,x5,x6,x7])
  · intro i hi
    have h0 : 232 ≤ i := by
      by_contra no
      exact hi (Or.inl (by omega))
    have h1 : i < A ∨ A+D ≤ i := by
      by_contra no
      exact hi (Or.inr (Or.inl (by change A ≤ i ∧ i < A + D; omega)))
    have h2 : i < F ∨ endAddr F D n ≤ i := by
      by_contra no
      exact hi (Or.inr (Or.inr (by omega)))
    have tail : r.index i = m.index i := init.index_frame (R := 232) (by decide) h0
    exact (hFrame i (.inr (by omega)) (by omega) (by omega)).trans
      ((lFrame i (.inr (by omega)) (by omega) (by omega)).trans
        ((bFrame i (.inr (by omega)) h1 (by omega)).trans tail))

end EF1FPO.StronglyPolynomial.ReplayRewire
