import EF1FPO.StronglyPolynomial.RecoverOwnersRAM
import EF1FPO.StronglyPolynomial.RoundPriceRAM
import EF1FPO.StronglyPolynomial.RoundRepairRAM
import EF1FPO.StronglyPolynomial.RoundLeafDriverRAM
import OAI.Optimization.LinearProgramming.RAM.StrideCopy
import OAI.Optimization.LinearProgramming.RAM.RAMIndex

/-! Stage immutable valuations and the aligned weight slice for the native
rounder, relocating retained keys before the dense price bank can overwrite
them. `roundSound_native` links the audited price, repair and recovery
fragments, and accepts a narrow native leaf run plus the incoming layout and
scalar-width receipt. The checked semantic rounding theorem supplies the
prepared allocation and its support and spending bands. -/

set_option autoImplicit false

namespace EF1FPO.V5ProducerRound

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape
open V5ProducerComposition (Stage Safe Width RoundSound Table)
open V5RoundPriceRAM (valAddr weightAddr priceAddr markAddr)
open RoundData

abbrev Mem := Memory ℚ
abbrev Prepared := V5ProducerScale.StaticAt
abbrev outputLayout : V5OwnerOutputRAM.Layout := ⟨70⟩

/-- A region at index 50 is reserved for the round scratch and output, above all
four price banks and the source buffers. Weight index 45 is a readable slice,
not a claim that an arbitrary function of indices is a native address expression. -/
structure Seed {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ)
    (stride : ℕ) (s : Mem) : Prop where
  stat : Prepared (V5PrepareTableRAM.ports (fun _ => 0)) Q s
  immHigh : 4 ≤ s.index 43
  keysHigh : 4 ≤ s.index 44
  weightsHigh : 4 ≤ s.index 45
  immRoom : s.index 43 + I.n * Q.prepared.m ≤ s.index 50
  keysRoom : s.index 44 + Q.keptCount ≤ s.index 50
  weightsRoom : s.index 45 + stride * I.n + 1 ≤ s.index 50
  seedHigh : max 17 I.m ≤ s.index 50
  lowRoom : markAddr I.n Q.prepared.m I.n 0 ≤ s.index 50
  weights : ∀ i : Q.prepared.Agent, s.data (s.index 45 + stride * i.val) = q i

def descriptors : List ℕ := [8, 9, 10, 11, 12, 13, 38, 41, 42, 44, 52, 53, 54, 70]

def Hold {I : Instance} (Q : Preparation I true) (s t : Mem) : Prop :=
  (∀ r ∈ descriptors, t.index r = s.index r) ∧
  ∀ j : Fin Q.keptCount, t.data (s.index 44 + j.val) = s.data (s.index 44 + j.val)

structure Banks {I : Instance} (Q : Preparation I true) (s : Mem) : Prop where
  price : V5RoundPriceRAM.Banks I.n Q.prepared.m s
  original : s.index 42 = I.m
  kept : s.index 38 = Q.keptCount
  keyHigh : 17 ≤ s.index 44
  keyAbovePrice : markAddr I.n Q.prepared.m I.n 0 ≤ s.index 44
  keyBeforeActive : s.index 44 + Q.keptCount ≤ s.index 52
  activeBeforeCover : s.index 52 + I.n ≤ s.index 53
  coverBeforeOwner : s.index 53 + Q.prepared.m ≤ s.index 54
  ownerBeforeOut : s.index 54 + Q.prepared.m ≤ s.index outputLayout.base
  outHigh : I.m ≤ s.index outputLayout.base
  keys : V5RecoverOwnersRAM.KeysAt .scalar Q s

structure PriceAt {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ)
    (s : Mem) : Prop where
  banks : Banks Q s
  prices : ∀ g < Q.prepared.m,
    s.data (s.index 12 + g) = RoundData.price (V5Round.packet Q q).pack g
  marks : ∀ i < I.n, ∀ g < Q.prepared.m,
    s.data (markAddr I.n Q.prepared.m i g) = if RoundData.marked (V5Round.packet Q q).pack i g then 1 else 0

def OwnersAt (d : Packed) (base : ℕ) (xs : List ℕ) (s : Mem) : Prop :=
  ∀ g < d.goods, s.data (base + g) = (RoundKernel.owner d xs g : ℚ)

structure LeafAt {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (s : Mem) : Prop where
  prices : PriceAt Q q s
  cover : OwnersAt (V5Round.packet Q q).pack (s.index 53)
    (RoundKernel.leafOutput false (V5Round.packet Q q).pack).2 s
  owners : OwnersAt (V5Round.packet Q q).pack (s.index 54)
    (RoundKernel.leafOutput true (V5Round.packet Q q).pack).2 s

structure RepairAt {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (s : Mem) : Prop where
  banks : Banks Q s
  owners : OwnersAt (V5Round.packet Q q).pack (s.index 54) (V5Round.preparedOwners Q q) s

/-- Replay only the known price fragment; the result includes its protected frame. -/
def PriceRun : Prop := ∀ {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ)
    (W : ℕ) (s : Mem), Safe W s → Banks Q s → V5RoundPriceRAM.Input (V5Round.packet Q q) s →
    ratBits (0 : ℚ) ≤ W → ratBits (1 : ℚ) ≤ W → (∀ i g, ratBits (q i * Q.prepared.v i g) ≤ W) →
    ∃ t, V5RoundPriceRAM.fragment.Run (fun x => ratBits x ≤ W) s (V5RoundPriceRAM.cost I.n Q.prepared.m) t ∧
      PriceAt Q q t

def LeafRun (leaf : Fragment) (C E : ℕ) : Prop :=
  ∀ {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (W : ℕ) (s : Mem),
    Q.IsPreparation → Safe W s → ratBits (I.n : ℚ) ≤ W →
    V5RoundRepairRAM.Room (V5Round.packet Q q).pack W → PriceAt Q q s → ∃ t, leaf.Run (fun x => ratBits x ≤ W) s
      (RAM.polyBound C E (I.n + I.m)) t ∧ LeafAt Q q t

def RepairRun (repair : Fragment) (C E : ℕ) : Prop :=
  ∀ {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (W : ℕ) (s : Mem),
    Q.IsPreparation → Safe W s → V5RoundRepairRAM.Room (V5Round.packet Q q).pack W → LeafAt Q q s → ∃ t, repair.Run (fun x => ratBits x ≤ W) s
      (RAM.polyBound C E (I.n + I.m)) t ∧ RepairAt Q q t

def InputReceipt (R : V5ProducerComposition.Representation) (stride : ℕ) (S : Polynomial ℕ) : Prop :=
  ∀ {n m : ℕ} (hn : 0 < n) (a b : Table n m) (W : ℕ) (s : Mem)
    (Q : Preparation (V5Preparation.integral hn a b) true) (q : Q.prepared.Agent → ℚ),
    Width S a b ≤ W → Safe W s → Q.IsPreparation →
    Q.prepared.IsGreatestFeasible Q.prepared.cap (fun i => (q i : ℝ)) → R.weighted Q q s →
    Seed Q q stride s ∧ (∀ i g, ratBits (q i * Q.prepared.v i g) ≤ W) ∧
      V5RoundRepairRAM.Room (V5Round.packet Q q).pack W

def nTerm : AddressTerm 71 := .reg 41
def kTerm : AddressTerm 71 := .reg 38
def goodsTerm : AddressTerm 71 := kTerm + nTerm
def cellsTerm : AddressTerm 71 := nTerm * goodsTerm
def weightsTerm : AddressTerm 71 := 4 + cellsTerm
def pricesTerm : AddressTerm 71 := weightsTerm + nTerm
def marksTerm : AddressTerm 71 := pricesTerm + goodsTerm
def tempTerm : AddressTerm 71 := .reg 50 + kTerm
def activeTerm : AddressTerm 71 := tempTerm + nTerm
def coverTerm : AddressTerm 71 := activeTerm + nTerm
def ownerTerm : AddressTerm 71 := coverTerm + goodsTerm
def outputTerm : AddressTerm 71 := ownerTerm + goodsTerm

def plan : List (ℕ × AddressTerm 71) :=
  [(8,nTerm), (9,goodsTerm), (10,4), (11,weightsTerm), (12,pricesTerm), (13,marksTerm),
    (49,cellsTerm), (51,tempTerm), (52,activeTerm), (53,coverTerm), (54,ownerTerm), (70,outputTerm)]

def install (base : ℕ) (op : ℕ × AddressTerm 71) : Block :=
  .seq (op.2.code base) (.op (.addrCopy op.1 base))

def installs (base : ℕ) : List (ℕ × AddressTerm 71) → Block
  | [] => .skip
  | cmd :: rest => .seq (install base cmd) (installs base rest)

def copy (src dst len stride : ℕ) : Block := .seq
  (Block.straight [.addrCopy 74 src, .addrCopy 75 dst])
  (StrideCopy.block false 74 75 76 len 0 stride 1)

def setup (stride : ℕ) : Block := .seq (installs 80 plan) <|
  .seq (copy 44 50 38 1) <| .seq (copy 45 51 8 stride) <| .seq (copy 43 10 49 1) <|
  .seq (copy 51 11 8 1) (.op (.addrCopy 44 50))

def setupFragment (stride : ℕ) : Fragment := .ofBlock (setup stride)

def fragment (stride : ℕ) (leaf repair : Fragment) : Fragment :=
  ((((setupFragment stride).seq V5RoundPriceRAM.fragment).seq leaf).seq repair).seq
    (V5RecoverOwnersRAM.fragment .scalar outputLayout 1)

instance (stride : ℕ) : (setupFragment stride).FixedAccess := by
  unfold setupFragment
  infer_instance

private abbrev Eval (P : ℚ → Prop) := Block.Eval (Memory.AllData P)
private abbrev Cmd := ℕ × AddressTerm 71
private abbrev env (s : Mem) : Fin 71 → ℕ := fun j => s.index j.val

private def reads : AddressTerm 71 → Prop
  | .val _ => 0 = (0 : ℕ)
  | .reg v => v.val ∈ ([38,41,50] : List ℕ)
  | .binary _ a b => reads a ∧ reads b

private theorem term_frame (e : AddressTerm 71) (he : reads e) (s t : Mem)
    (hold : ∀ r ∈ ([38,41,50] : List ℕ), t.index r = s.index r) :
    e.value (env t) = e.value (env s) ∧ e.cost (env t) = e.cost (env s) := by
  induction e with
  | val _ => exact ⟨rfl,rfl⟩
  | reg i => exact ⟨hold _ he,rfl⟩
  | binary o l r ihl ihr =>
    obtain ⟨hvl,hcl⟩ := ihl he.1
    obtain ⟨hvr,hcr⟩ := ihr he.2
    simp [AddressTerm.value, AddressTerm.cost, hvl,hcl,hvr,hcr]

private theorem install_one (p : Cmd) (s : Mem) (P : ℚ → Prop) (safe : s.AllData P) :
    ∃ t c, c ≤ p.2.cost (env s) + 1 ∧ Eval P (install 80 p) s c t ∧
      t.data = s.data ∧ t.index p.1 = p.2.value (env s) ∧
      (∀ q < 80, q ≠ p.1 → t.index q = s.index q) := by
  obtain ⟨k,u,run,hk,hd,hf,hv⟩ := AddressTerm.correct (P := P) p.2 (env s)
    80 s (by decide) (fun _ => rfl) safe
  let t := u.putIndex p.1 (u.index 80)
  have su : u.AllData P := run.safe_end
  exact ⟨t,k+1,Nat.add_le_add_right hk _,run.seq (Block.Eval.op_addrCopy u p.1 80 su (su.putIndex _ _)),
    hd,by simpa [t] using hv,fun q hq hn => (Memory.putIndex_ne _ hn _).trans (hf _ hq)⟩

private def headerCost (s : Mem) (os : List Cmd) := (os.map fun p => p.2.cost (env s) + 1).sum

private theorem install_many (os : List Cmd) (s : Mem) (P : ℚ → Prop) (safe : s.AllData P)
    (nod : (os.map Prod.fst).Nodup)
    (valid : ∀ p ∈ os, p.1 < 80 ∧ p.1 ∉ ([38,41,50] : List ℕ) ∧ reads p.2) :
    ∃ t c, c ≤ headerCost s os ∧ Eval P (installs 80 os) s c t ∧ t.data = s.data ∧
      (∀ p ∈ os, t.index p.1 = p.2.value (env s)) ∧
      ∀ q < 80, (∀ p ∈ os, q ≠ p.1) → t.index q = s.index q := by
  induction os generalizing s with
  | nil => exact ⟨s,0,le_rfl,.skip safe,rfl,by simp,fun _ _ _ => rfl⟩
  | cons p ps ih =>
    have pn := (List.nodup_cons.mp nod).1
    have tail := (List.nodup_cons.mp nod).2
    have hp := valid p (by simp)
    obtain ⟨u,k,hk,r,hd,hpval,hu⟩ := install_one p s P safe
    have kept (q : ℕ) (hq : q ∈ ([38,41,50] : List ℕ)) : u.index q = s.index q := by
      apply hu
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        omega
      · intro he
        exact hp.2.1 (he ▸ hq)
    have span : ∀ p' ∈ ps, p'.2.value (env u) = p'.2.value (env s) ∧
        p'.2.cost (env u) = p'.2.cost (env s) :=
      fun p' hm => term_frame _ (valid p' (by simp [hm])).2.2 s u kept
    obtain ⟨t,l,hl,rt,ht,hm,hf⟩ := ih u r.safe_end tail (fun p' hh => valid p' (by simp [hh]))
    have same : headerCost u ps = headerCost s ps := by
      unfold headerCost
      congr 1
      apply List.map_congr_left
      intro p' hh
      rw [(span p' hh).2]
    refine ⟨t,k+l,by simp only [headerCost,List.map_cons,List.sum_cons]; rw [same] at hl; exact Nat.add_le_add hk hl,
      r.seq rt,ht.trans hd,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hh
      · have hne : ∀ p' ∈ ps, z.1 ≠ p'.1 := fun p' hpp e => pn (List.mem_map.mpr ⟨p',hpp,e.symm⟩)
        exact (hf _ hp.1 hne).trans hpval
      · exact (hm z hh).trans (span z hh).1
    · intro z hz he
      exact (hf z hz (fun p' hh => he p' (by simp [hh]))).trans (hu z hz (he p (by simp)))

private theorem plan_nodup : (plan.map Prod.fst).Nodup := by decide

private theorem plan_valid : ∀ p ∈ plan, p.1 < 80 ∧ p.1 ∉ ([38,41,50] : List ℕ) ∧ reads p.2 := by
  intro p hp
  simp only [plan, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [weightsTerm, pricesTerm, marksTerm, ownerTerm, outputTerm, coverTerm, activeTerm, tempTerm,
      cellsTerm, goodsTerm, kTerm, nTerm, OfNat.ofNat, HAdd.hAdd, Add.add, HMul.hMul, Mul.mul, reads]

private structure Header {I : Instance} (Q : Preparation I true) (s t : Mem) : Prop where
  price : V5RoundPriceRAM.Banks I.n Q.prepared.m t
  kept : t.index 38 = Q.keptCount
  orig : t.index 42 = I.m
  imm : t.index 43 = s.index 43
  keys : t.index 44 = s.index 44
  inputWeights : t.index 45 = s.index 45
  cellCount : t.index 49 = I.n * Q.prepared.m
  seed : t.index 50 = s.index 50
  temp : t.index 51 = s.index 50 + Q.keptCount
  active : t.index 52 = s.index 50 + Q.keptCount + I.n
  cover : t.index 53 = s.index 50 + Q.keptCount + I.n + I.n
  owners : t.index 54 = s.index 50 + Q.keptCount + I.n + I.n + Q.prepared.m
  output : t.index 70 = s.index 50 + Q.keptCount + I.n + I.n + Q.prepared.m + Q.prepared.m

private theorem header_correct {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ)
    (stride : ℕ) (s : Mem) (P : ℚ → Prop) (safe : s.AllData P) (seed : Seed Q q stride s) :
    ∃ t c, c ≤ headerCost s plan ∧ Eval P (installs 80 plan) s c t ∧ t.data = s.data ∧ Header Q s t := by
  obtain ⟨t,c,hc,run,hd,ht,hf⟩ := install_many plan s P safe plan_nodup plan_valid
  have h38 : s.index 38 = Q.keptCount := seed.stat.2.2.1
  have h41 : s.index 41 = I.n := seed.stat.1
  have h42 : s.index 42 = I.m := seed.stat.2.1
  have reg (r : ℕ) (h : r < 80) (hn : r ∉ plan.map Prod.fst) : t.index r = s.index r :=
    hf r h (fun p hp e => hn (List.mem_map.mpr ⟨p,hp,e.symm⟩))
  have h8 := ht (8,nTerm) (by simp [plan])
  have h9 := ht (9,goodsTerm) (by simp [plan])
  have h10 := ht (10,4) (by simp [plan])
  have h11 := ht (11,weightsTerm) (by simp [plan])
  have h12 := ht (12,pricesTerm) (by simp [plan])
  have h13 := ht (13,marksTerm) (by simp [plan])
  have h49 := ht (49,cellsTerm) (by simp [plan])
  have h51 := ht (51,tempTerm) (by simp [plan])
  have h52 := ht (52,activeTerm) (by simp [plan])
  have h53 := ht (53,coverTerm) (by simp [plan])
  have h54 := ht (54,ownerTerm) (by simp [plan])
  have h70 := ht (70,outputTerm) (by simp [plan])
  change t.index 8 = s.index 41 at h8
  change t.index 9 = s.index 38 + s.index 41 at h9
  change t.index 10 = 4 at h10
  change t.index 11 = 4 + s.index 41 * (s.index 38 + s.index 41) at h11
  change t.index 12 = 4 + s.index 41 * (s.index 38 + s.index 41) + s.index 41 at h12
  change t.index 13 = 4 + s.index 41 * (s.index 38 + s.index 41) + s.index 41 + (s.index 38 + s.index 41) at h13
  change t.index 49 = s.index 41 * (s.index 38 + s.index 41) at h49
  change t.index 51 = s.index 50 + s.index 38 at h51
  change t.index 52 = s.index 50 + s.index 38 + s.index 41 at h52
  change t.index 53 = s.index 50 + s.index 38 + s.index 41 + s.index 41 at h53
  change t.index 54 = s.index 50 + s.index 38 + s.index 41 + s.index 41 + (s.index 38 + s.index 41) at h54
  change t.index 70 = s.index 50 + s.index 38 + s.index 41 + s.index 41 + (s.index 38 + s.index 41) +
    (s.index 38 + s.index 41) at h70
  rw [h38, h41] at h9 h11 h12 h13 h49 h52 h53 h54 h70
  rw [h38] at h51
  refine ⟨t,c,hc,run,hd,⟨⟨h8.trans h41,h9,?_,?_,?_,?_⟩,(reg 38 (by decide) (by decide)).trans h38,
    (reg 42 (by decide) (by decide)).trans h42,reg 43 (by decide) (by decide),
    reg 44 (by decide) (by decide),reg 45 (by decide) (by decide),h49,reg 50 (by decide) (by decide),
    h51,h52,h53,h54,h70⟩⟩
  · simpa [valAddr] using h10
  · simpa [weightAddr, Preparation.prepared] using h11
  · simpa [priceAddr, Preparation.prepared] using h12
  · simpa [markAddr, Preparation.prepared] using h13

private structure CopyAt (src dst len stride : ℕ) (s t : Mem) : Prop where
  read : ∀ j < s.index len, t.data (s.index dst + j) = s.data (s.index src + stride*j)
  frame : ∀ q, q ≠ 0 → (q < s.index dst ∨ s.index dst + s.index len ≤ q) → t.data q = s.data q
  index : ∀ r < 74, t.index r = s.index r

private theorem copy_correct (src dst len stride : ℕ) (s : Mem) (P : ℚ → Prop) (safe : s.AllData P)
    (hl : len < 74) (hd : dst < 74) (hsrc : 0 < s.index src) (hdst : 0 < s.index dst)
    (noClobber : ∀ i j, i < j → j < s.index len → s.index dst+i ≠ s.index src+stride*j) :
    ∃ t c, c ≤ s.index len * (stride+6) + 4 ∧ Eval P (copy src dst len stride) s c t ∧
      CopyAt src dst len stride s t := by
  let u := s.putIndex 74 (s.index src)
  let v := u.putIndex 75 (u.index dst)
  have su : u.AllData P := safe.putIndex _ _
  have sv : v.AllData P := su.putIndex _ _
  have destCase : dst ≠ 74 → v.index 75 = s.index dst := by
    intro h
    simp [v, u, h]
  have hv (r : ℕ) (hr : r < 74) : v.index r = s.index r := by simp [v,u,show r ≠ 74 by omega,show r ≠ 75 by omega]
  have sd : v.index 75 = s.index dst := destCase (by omega)
  have ss : v.index 74 = s.index src := by simp [v,u]
  have reg : [74,75,76,len].Nodup := by
    simp [show 74 ≠ len by omega, show 75 ≠ len by omega, show 76 ≠ len by omega]
  have e := (Block.Eval.op_addrCopy s 74 src safe su).seq
    ((Block.Eval.op_addrCopy u 75 dst su sv).seq (.skip sv))
  obtain ⟨t,run,read,fr,_,_,_,fi⟩ := StrideCopy.block_correct P v false 74 75 76 len 0 stride 1
    (s.index len) sv (hv len hl) reg (by decide) (by simp)
    (fun j _ => by simp [ss]; omega) (fun j _ => by simp [sd]; omega)
    (fun i j hij hj => by simpa [ss,sd] using noClobber i j hij hj)
  refine ⟨t,2+(s.index len*(stride+1+5)+2),by rw [show stride+1+5 = stride+6 by omega]; omega,e.seq run,?_,?_,?_⟩
  · intro j hj
    have eq := read j hj
    rw [StrideCopy.address_forward, StrideCopy.address_forward, ss,sd,Nat.one_mul] at eq
    exact eq
  · intro q hq hf
    have h := fr q hq (fun j hj => by simp [sd]; omega)
    simpa [v,u] using h
  · intro r hr
    exact (fi r (by omega) (by omega) (by omega)).trans (hv r hr)

private theorem Header.move {I : Instance} {Q : Preparation I true} {s u v : Mem}
    (hu : Header Q s u) (hf : ∀ r < 74, v.index r = u.index r) : Header Q s v := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [V5RoundPriceRAM.Banks, hf 8 (by decide), hf 9 (by decide), hf 10 (by decide), hf 11 (by decide),
      hf 12 (by decide), hf 13 (by decide)] using hu.price
  · exact (hf _ (by decide)).trans hu.kept
  · exact (hf _ (by decide)).trans hu.orig
  · exact (hf _ (by decide)).trans hu.imm
  · exact (hf _ (by decide)).trans hu.keys
  · exact (hf _ (by decide)).trans hu.inputWeights
  · exact (hf _ (by decide)).trans hu.cellCount
  · exact (hf _ (by decide)).trans hu.seed
  · exact (hf _ (by decide)).trans hu.temp
  · exact (hf _ (by decide)).trans hu.active
  · exact (hf _ (by decide)).trans hu.cover
  · exact (hf _ (by decide)).trans hu.owners
  · exact (hf _ (by decide)).trans hu.output

private theorem off_lt {n m : ℕ} (i : Fin n) (g : Fin m) : i.val*m+g.val < n*m := by
  have h := Nat.mul_le_mul_right m (show i.val+1 ≤ n from i.isLt)
  rw [Nat.add_mul, Nat.one_mul] at h
  have := g.isLt
  omega

theorem setup_correct {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ)
    (hQ : Q.IsPreparation) (stride W : ℕ) (s : Mem) (hs : Safe W s) (seed : Seed Q q stride s) :
    ∃ t, (setupFragment stride).Run (fun x => ratBits x ≤ W) s
      (RAM.polyBound (500 + stride) 2 (I.n + I.m)) t ∧
      Banks Q t ∧ V5RoundPriceRAM.Input (V5Round.packet Q q) t := by
  let P := fun x : ℚ => ratBits x ≤ W
  let n := I.n
  let m := I.m
  let k := Q.keptCount
  let b := Q.prepared.m
  let H := s.index 50
  have hk : k ≤ m := by simpa using Fintype.card_le_of_injective Q.keptGood hQ.1.injective
  have hb : b = k+n := rfl
  have high : 17 ≤ H := (le_max_left 17 I.m).trans seed.seedHigh
  have mhigh : m ≤ H := (le_max_right 17 I.m).trans seed.seedHigh
  have low : 4 + I.n*Q.prepared.m + I.n + Q.prepared.m + I.n*Q.prepared.m ≤ s.index 50 := by
    simpa [markAddr] using seed.lowRoom
  obtain ⟨u,cu,hcu,eu,ud,hu⟩ := header_correct Q q stride s P hs seed
  obtain ⟨v,cv,hcv,ev,fv⟩ := copy_correct 44 50 38 1 u P eu.safe_end (by decide) (by decide)
    (by rw [hu.keys]; have := seed.keysHigh; omega) (by rw [hu.seed]; omega) (by
      intro i j hij hj
      rw [hu.keys,hu.seed,Nat.one_mul]
      rw [hu.kept] at hj
      have h := seed.keysRoom
      change s.index 44 + k ≤ H at h
      omega)
  have hv := hu.move fv.index
  obtain ⟨w,cw,hcw,ew,fw⟩ := copy_correct 45 51 8 stride v P ev.safe_end (by decide) (by decide)
    (by rw [hv.inputWeights]; have := seed.weightsHigh; omega) (by rw [hv.temp]; omega) (by
      intro i j hij hj
      rw [hv.inputWeights,hv.temp]
      rw [hv.price.1] at hj
      have hmul := Nat.mul_le_mul_left stride hj.le
      have h := seed.weightsRoom
      omega)
  have hw := hv.move fw.index
  obtain ⟨x,cx,hcx,ex,fx⟩ := copy_correct 43 10 49 1 w P ew.safe_end (by decide) (by decide)
    (by rw [hw.imm]; have := seed.immHigh; omega)
    (by rw [hw.price.2.2.1]; simp [valAddr]) (by
      intro i j hij hj
      rw [hw.imm,hw.price.2.2.1,Nat.one_mul]
      have h := seed.immHigh
      simp only [valAddr, Nat.zero_mul, Nat.add_zero]
      omega)
  have hx := hw.move fx.index
  obtain ⟨y,cy,hcy,ey,fy⟩ := copy_correct 51 11 8 1 x P ex.safe_end (by decide) (by decide)
    (by rw [hx.temp]; omega) (by rw [hx.price.2.2.2.1]; simp [weightAddr]) (by
      intro i j hij hj
      rw [hx.price.2.2.2.1,hx.temp,Nat.one_mul]
      rw [hx.price.1] at hj
      simp only [weightAddr, Nat.add_zero]
      omega)
  have hy := hx.move fy.index
  let t := y.putIndex 44 (y.index 50)
  have et := Block.Eval.op_addrCopy y 44 50 ey.safe_end (ey.safe_end.putIndex _ _)
  have keys (j : Fin Q.keptCount) : t.data (H+j.val) = ((Q.keptGood j).val : ℚ) := by
    have hj := j.isLt
    have endKey : H+j.val < H+k := by omega
    have hV := fv.read j.val (by rw [hu.kept]; exact hj)
    rw [hu.seed, hu.keys, Nat.one_mul, ud] at hV
    change y.data (H+j.val) = _
    rw [fy.frame _ (by omega) (.inr (by rw [hx.price.2.2.2.1,hx.price.1]; simp [weightAddr]; omega)),
      fx.frame _ (by omega) (.inr (by rw [hw.price.2.2.1,hw.cellCount]; simp [valAddr]; omega)),
      fw.frame _ (by omega) (.inl (by rw [hv.temp]; omega))]
    exact hV.trans (seed.stat.2.2.2.2 j)
  have banks : Banks Q t := by
    have h44 : t.index 44 = H := hy.seed
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [t, V5RoundPriceRAM.Banks] using hy.price
    · simpa [t] using hy.orig
    · simpa [t] using hy.kept
    · simpa [h44] using high
    · simpa [h44] using seed.lowRoom
    · simp [t, hy.active, hy.seed]
    · simp [t, hy.active, hy.cover]
    · simp [t, hy.cover, hy.owners]
    · simp [t, V5OwnerOutputRAM.Layout.base, hy.owners, hy.output]
    · simp [t, V5OwnerOutputRAM.Layout.base, hy.output]; omega
    · intro j
      change t.data (t.index 44 + j.val) = _
      simpa only [h44] using keys j
  have hwidth (i : Q.prepared.Agent) : i.val < n := i.isLt
  have values : V5RoundPriceRAM.Input (V5Round.packet Q q) t := by
    constructor
    · intro i g
      let j := i.val*b+g.val
      have small : j < n*b := off_lt i g
      have hr := fx.read j (by rw [hw.cellCount]; exact small)
      rw [hw.price.2.2.1,hw.imm,Nat.one_mul] at hr
      simp only [valAddr, Nat.zero_mul, Nat.add_zero] at hr
      have h₁ := seed.immHigh
      have h₂ := seed.immRoom
      change s.index 43 + n*b ≤ H at h₂
      have hread : w.data (s.index 43 + j) = s.data (s.index 43 + j) := by
        rw [fw.frame _ (by omega) (.inl (by rw [hv.temp]; omega)),
          fv.frame _ (by omega) (.inl (by rw [hu.seed]; omega)), ud]
      rw [hread] at hr
      have hy : y.data (4+j) = x.data (4+j) :=
        fy.frame _ (by omega) (.inl (by rw [hx.price.2.2.2.1]; simp [weightAddr]; omega))
      have hi := seed.stat.2.2.2.1 i g
      change s.data (s.index 43 + i.val*b + g.val) = Q.prepared.v i g at hi
      have he := (hy.trans hr).trans (show s.data (s.index 43 + j) = _ by simpa [j, Nat.add_assoc] using hi)
      simpa [j, t, valAddr, V5Round.packet, Nat.add_assoc] using he
    · intro i
      have hh := hwidth i
      have hr := fy.read i.val (by rw [hx.price.1]; exact hh)
      rw [hx.price.2.2.2.1,hx.temp,Nat.one_mul] at hr
      have temp : x.data (H + k + i.val) = s.data (s.index 45 + stride*i.val) := by
        have htmp := fw.read i.val (by rw [hv.price.1]; exact hh)
        rw [hv.temp,hv.inputWeights] at htmp
        have hil : i.val ≤ I.n := hh.le
        have hmul := Nat.mul_le_mul_left stride hil
        have hEnd := seed.weightsRoom

        have hBeg := seed.weightsHigh
        rw [fx.frame _ (by omega) (.inr (by rw [hw.price.2.2.1,hw.cellCount]; simp [valAddr]; omega)), htmp,
          fv.frame _ (by omega) (.inl (by rw [hu.seed]; omega)), ud]
      change t.data (weightAddr I.n Q.prepared.m i.val) = q i
      simpa [t, weightAddr, Nat.add_assoc] using (hr.trans temp).trans (seed.weights i)
  have h38 : s.index 38 = k := seed.stat.2.2.1
  have h41 : s.index 41 = n := seed.stat.1
  have Hcost_eq : headerCost s plan = 134 + 72*n + 36*b + 20*k + 28*(n*b) := by
    simp only [headerCost, plan, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      nTerm, kTerm, goodsTerm, cellsTerm, weightsTerm, pricesTerm, marksTerm, tempTerm,
      activeTerm, coverTerm, ownerTerm, outputTerm, OfNat.ofNat, HAdd.hAdd, Add.add, HMul.hMul, Mul.mul,
      AddressTerm.cost, AddressOp.cost, AddressTerm.value, AddressOp.value]
    simp only [env, Fin.val_ofNat, show 38 % 71 = 38 by decide, show 41 % 71 = 41 by decide, h38, h41, hb]
    let cg := 1 + (1 + (2 + 4*n))
    let cc := 1 + (cg + (4 + (5+4*n)*(k+n)))
    let cw' := 1 + (cc + (2 + 4*(n*(k+n))))
    let cp := cw' + (1 + (2 + 4*n))
    let cm := cp + (cg + (2 + 4*(k+n)))
    let ct := 1 + (1 + (2 + 4*k))
    let ca := ct + (1 + (2 + 4*n))
    let ccover := ca + (1 + (2 + 4*n))
    let co := ccover + (cg + (2 + 4*(k+n)))
    let cb := co + (cg + (2 + 4*(k+n)))
    change ([1+1, cg+1, 1+1, cw'+1, cp+1, cm+1, cc+1, ct+1, ca+1, ccover+1, co+1, cb+1] : List ℕ).sum = 134 + 72*n + 36*(k+n) + 20*k + 28*(n*(k+n))
    simp only [List.sum_cons, List.sum_nil, cg, cc, cw', cp, cm, ct, ca, ccover, co, cb]
    ring
  have Hcost : headerCost s plan ≤ 250 + 100*n + 100*b + 100*(n*b) := by rw [Hcost_eq]; omega
  have cvb : cv ≤ 7*k+4 := by rw [hu.kept] at hcv; omega
  have cwb : cw ≤ n*(stride+6)+4 := by rw [hv.price.1] at hcw; exact hcw
  have cxb : cx ≤ 7*(n*b)+4 := by
    have he : w.index 49 = n*b := hw.cellCount
    rw [he] at hcx
    omega
  have cyb : cy ≤ 7*n+4 := by rw [hx.price.1] at hcy; omega
  let N := n+m+1
  have nN : n ≤ N := by dsimp [N]; omega
  have kN : k ≤ N := by dsimp [N]; omega
  have bN : b ≤ N := by dsimp [N]; omega
  have NN : 1 ≤ N := by dsimp [N]; omega
  have NN2 : N ≤ N^2 := by rw [pow_two]; simpa using Nat.mul_le_mul_left N NN
  have nB : n*b ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul nN bN
  have Kterm : n * stride ≤ stride * N^2 := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left stride (nN.trans NN2)
  have hc : cu + (cv + (cw + (cx + (cy+1)))) ≤ RAM.polyBound (500+stride) 2 (I.n+I.m) := by
    change _ ≤ (500+stride)*N^2
    rw [Nat.add_mul]
    rw [Nat.mul_add] at cwb
    have pos2 : 1 ≤ N^2 := NN.trans NN2
    have kn := kN.trans NN2
    have bn := bN.trans NN2
    have nn := nN.trans NN2
    omega
  exact ⟨t, (Fragment.Run.ofBlock (eu.seq (ev.seq (ew.seq (ex.seq (ey.seq et)))))).mono hc, banks, values⟩

private theorem readCell_eq_getD {α : Type} (x : α) (ys : List α) (j : ℕ) (h : j < ys.length) :
    PreparationMatrixWire.readCell x ys j = ys[j] := by
  induction j generalizing ys with
  | zero => cases ys <;> simp [PreparationMatrixWire.readCell] at h ⊢
  | succ j ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simpa [PreparationMatrixWire.readCell] using ih ys (by simpa using h)

theorem price_readout {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (s : Mem)
    (banks : Banks Q s)
    (packed : V5RoundPriceRAM.readPacked I.n Q.prepared.m s = (V5Round.packet Q q).pack)
    (marks : ∀ (i : Q.prepared.Agent) (g : Q.prepared.Good),
      s.data (markAddr I.n Q.prepared.m i.val g.val) =
        if RoundData.marked (V5Round.packet Q q).pack i.val g.val then 1 else 0) : PriceAt Q q s := by
  refine ⟨banks, ?_, fun i hi g hg => marks ⟨i,hi⟩ ⟨g,hg⟩⟩
  intro g hg
  rw [← packed, RoundData.price]
  change s.data (s.index 12 + g) = PreparationMatrixWire.readCell 0 (V5RoundPriceRAM.priceVector _ _ s) g
  rw [readCell_eq_getD _ _ _ (by simpa [V5RoundPriceRAM.priceVector] using hg)]
  simp only [V5RoundPriceRAM.priceVector, List.getElem_map, List.getElem_range]
  rw [banks.price.2.2.2.2.1]
  simp [priceAddr, Nat.add_assoc]

theorem recovery_entry {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ)
    (A : Q.prepared.Allocation) (s : Mem) (atRepair : RepairAt Q q s)
    (raw : V5Round.preparedOwners Q q = List.ofFn (fun g => (A g).val)) :
    V5RecoverOwnersRAM.Entry .scalar outputLayout 1 Q A s := by
  let h := atRepair.banks
  have ho : s.index 44 + Q.keptCount ≤ s.index 54 := by
    have h₁ := h.keyBeforeActive
    have h₂ := h.activeBeforeCover
    have h₃ := h.coverBeforeOwner
    omega
  have hEnd := h.ownerBeforeOut
  have h17 : 17 ≤ s.index 54 := by have := h.keyHigh; omega
  have hn := I.hn
  refine ⟨by decide, h.original, h.kept, h.outHigh, h.keyHigh, h17, by omega, ?_,
    (fun _ _ impossible => by cases impossible), h.keys, ?_⟩
  · change s.index 54 + (Q.keptCount + I.n) ≤ s.index outputLayout.base at hEnd
    omega
  · intro j
    have hRaw := atRepair.owners j.val (Q.originalColumn j).isLt
    rw [raw] at hRaw
    simp only [RoundKernel.owner] at hRaw
    rw [readCell_eq_getD _ _ _ (by simpa only [List.length_ofFn] using (show j.val < Q.prepared.m from (Q.originalColumn j).isLt)), List.getElem_ofFn] at hRaw
    rw [Nat.one_mul]
    exact hRaw

private theorem Banks.move {I : Instance} {Q : Preparation I true} {s t : Mem}
    (hs : Banks Q s) (frame : Hold Q s t) (hp : V5RoundPriceRAM.Banks I.n Q.prepared.m t) : Banks Q t := by
  have f38 := frame.1 38 (by simp [descriptors])
  have f42 := frame.1 42 (by simp [descriptors])
  have f44 := frame.1 44 (by simp [descriptors])
  have f52 := frame.1 52 (by simp [descriptors])
  have f53 := frame.1 53 (by simp [descriptors])
  have f54 := frame.1 54 (by simp [descriptors])
  have f70 : t.index outputLayout.base = s.index outputLayout.base := frame.1 70 (by simp [descriptors])
  refine ⟨hp, f42.trans hs.original, f38.trans hs.kept, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact f44.symm ▸ hs.keyHigh
  · exact f44.symm ▸ hs.keyAbovePrice
  · simpa only [f44, f52] using hs.keyBeforeActive
  · simpa only [f52, f53] using hs.activeBeforeCover
  · simpa only [f53, f54] using hs.coverBeforeOwner
  · simpa only [f54, f70] using hs.ownerBeforeOut
  · simpa only [f70] using hs.outHigh
  · intro j
    change t.data (t.index 44 + j.val) = _
    rw [f44]
    exact (frame.2 j).trans (hs.keys j)

noncomputable def stage (stride : ℕ) (leaf repair : Fragment) [leaf.FixedAccess] [repair.FixedAccess]
    (CL EL CR ER : ℕ) (S : Polynomial ℕ) : Stage := by
  letI : V5RoundPriceRAM.fragment.FixedAccess := by
    unfold V5RoundPriceRAM.fragment
    infer_instance
  exact ⟨fragment stride leaf repair, 500 + stride + 28 + CL + CR + 29,
    max (max (max (max 2 2) EL) ER) 1, S + V5ScalarEnvelope.Q, by unfold fragment; infer_instance⟩

private theorem label_room {n m W : ℕ} (a b : Table n m)
    (hw : V5ScalarEnvelope.width V5ScalarEnvelope.Q a b ≤ W) : ratBits (n : ℚ) ≤ W := by
  let N := V5ScalarEnvelope.inputSize a b
  have hn : n ≤ N := by unfold N V5ScalarEnvelope.inputSize; omega
  have hp : 0 < N := by unfold N V5ScalarEnvelope.inputSize; omega
  have hp3 : N ≤ N^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
  have hQ : 3 + 2*(16*N^3) ≤ W := (V5ScalarEnvelope.scalar_domination a b).2.2.2.1.trans hw
  have height : V5RamSize.Height N (n : ℚ) := by
    simp only [V5RamSize.Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨hn.trans Nat.lt_two_pow_self.le, Nat.one_le_pow N 2 (by decide)⟩
  exact height.ratBits.trans (by omega)

theorem roundSound {R : V5ProducerComposition.Representation} (stride : ℕ)
    (leaf repair : Fragment) [leaf.FixedAccess] [repair.FixedAccess] (CL EL CR ER : ℕ) (S : Polynomial ℕ)
    (entry : InputReceipt R stride S) (price : PriceRun)
    (hleaf : LeafRun leaf CL EL) (hrepair : RepairRun repair CR ER) :
    RoundSound R (stage stride leaf repair CL EL CR ER S) outputLayout 1 := by
  intro n m hn a b _ W s Q q width safe hQ hq weighted
  have wh : Width S a b + V5ScalarEnvelope.width V5ScalarEnvelope.Q a b ≤ W := by
    simpa only [stage, Width, V5PublicAssembly.scalarWidth, V5ScalarEnvelope.width, V5ScalarEnvelope.inputSize,
      V5ScalarEnvelope.inputBits, Polynomial.eval_add] using width
  have hwQ : V5ScalarEnvelope.width V5ScalarEnvelope.Q a b ≤ W := by omega
  obtain ⟨seed, arithmetic, repairRoom⟩ := entry hn a b W s Q q (by omega) safe hQ hq weighted
  obtain ⟨hzero,hroom⟩ := V5RecoverOwnersRAM.scalar_room (W := W) a b hwQ
  have hone : ratBits (1 : ℚ) ≤ W := hroom.1
  obtain ⟨s₁,r₁,b₁,in₁⟩ := setup_correct Q q hQ stride W s safe seed
  obtain ⟨s₂,r₂,pr⟩ := price Q q W s₁ r₁.safe_end b₁ in₁ hzero hone arithmetic
  obtain ⟨s₃,r₃,l₃⟩ := hleaf Q q W s₂ hQ r₂.safe_end (label_room a b hwQ) repairRoom pr
  obtain ⟨s₄,r₄,p₄⟩ := hrepair Q q W s₃ hQ r₃.safe_end repairRoom l₃
  obtain ⟨A,hraw,hsupp,hbands⟩ := V5Round.preparedOwners_correct Q hQ q hq
  obtain ⟨t,c,hc,ev,ho⟩ := V5RecoverOwnersRAM.block_correct .scalar outputLayout 1 Q hQ A s₄
    (fun x => ratBits x ≤ W) r₄.safe_end hzero hroom (recovery_entry Q q A s₄ p₄ hraw)
  have hpm : Q.prepared.m ≤ n+m := by
    have := V5Preparation.keptCount_le Q hQ
    change Q.keptCount + n ≤ n+m
    omega
  have hprice : V5RoundPriceRAM.cost n Q.prepared.m ≤ RAM.polyBound 28 2 (n+m) := by
    apply (V5RoundPriceRAM.cost_bound _ _).trans
    unfold RAM.polyBound
    rw [pow_two, mul_assoc]
    exact Nat.mul_le_mul_left 28 (Nat.mul_le_mul (by omega) (by omega))
  have hrec : c ≤ RAM.polyBound 29 1 (n+m) := by
    change c ≤ V5RecoverOwnersRAM.cost 1 m at hc
    apply hc.trans
    unfold V5RecoverOwnersRAM.cost RAM.polyBound
    rw [pow_one]
    omega
  have h₁₂ := (r₁.seq (r₂.mono hprice)).mono (V5RamSize.polyBound_add_le (500+stride) 28 2 2 (n+m))
  have h₃ := (h₁₂.seq r₃).mono (V5RamSize.polyBound_add_le _ CL _ EL (n+m))
  have h₄ := (h₃.seq r₄).mono (V5RamSize.polyBound_add_le _ CR _ ER (n+m))
  have h₅ := (h₄.seq ((Fragment.Run.ofBlock ev).mono hrec)).mono
    (V5RamSize.polyBound_add_le _ 29 _ 1 (n+m))
  exact ⟨t,A,V5RecoverOwnersRAM.recovered Q A,h₅,hsupp,hbands,
    V5RecoverOwnersRAM.recovered_correct Q hQ A,ho.1,ho.2.1,ho.2.2.2.1⟩

private theorem leaf_len (upper : Bool) (d : Packed) : (RoundKernel.leafOutput upper d).2.length = d.goods := by
  have inv (j : ℕ) : RoundKernel.Sized d (((RoundKernel.leafStep upper d)^[j]) (RoundKernel.start upper d)) := by
    induction j with
    | zero => exact RoundKernel.start_sized upper d
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact RoundKernel.leaf_step_sized upper d _ ih
  exact (inv (d.agents+d.goods)).2.1

/-- Concrete specialization using the independently audited repair driver. -/
theorem native_repair : RepairRun V5RoundRepairRAM.driverFragment 392 3 := by
  intro I Q q W s hQ hs room leaf
  let d := (V5Round.packet Q q).pack
  let b : V5RoundRepairRAM.Bases := ⟨s.index 12, s.index 53, s.index 54⟩
  have banks := leaf.prices.banks
  have layout : V5RoundRepairRAM.Layout d b s := by
    refine ⟨banks.price.2.1, rfl,rfl,rfl,?_,?_,banks.coverBeforeOwner⟩
    · change 4 ≤ s.index 12
      rw [banks.price.2.2.2.2.1]
      simp only [priceAddr,Nat.add_zero]
      omega
    · change s.index 12 + Q.prepared.m ≤ s.index 53
      rw [banks.price.2.2.2.2.1]
      have h₁ := banks.keyAbovePrice
      have h₂ := banks.keyBeforeActive
      have h₃ := banks.activeBeforeCover
      simp [markAddr,priceAddr] at h₁ ⊢
      omega
  obtain ⟨t,run,_,owners,df,fi⟩ := V5RoundRepairRAM.roundOwners_correct d b W s layout hs room
    leaf.prices.prices leaf.cover leaf.owners (leaf_len true d)
  have frame : Hold Q s t := by
    constructor
    · intro j hj
      apply fi
      simp only [descriptors, List.mem_cons, List.mem_nil_iff, or_false] at hj
      omega
    · intro j
      apply df
      · have hh := banks.keyHigh
        omega
      · left
        change s.index 44 + j.val < s.index 54
        have h₁ := banks.keyBeforeActive
        have h₂ := banks.activeBeforeCover
        have h₃ := banks.coverBeforeOwner
        have hj := j.isLt
        omega
  have pBanks : V5RoundPriceRAM.Banks I.n Q.prepared.m t := by
    simpa only [V5RoundPriceRAM.Banks, fi 8 (.inl (by decide)), fi 9 (.inl (by decide)), fi 10 (.inl (by decide)),
      fi 11 (.inl (by decide)), fi 12 (.inl (by decide)), fi 13 (.inl (by decide))] using banks.price
  have hKeep : Q.keptCount ≤ I.m := by simpa using Fintype.card_le_of_injective Q.keptGood hQ.1.injective
  have cost : V5RoundRepairRAM.driverCost d.goods ≤ RAM.polyBound 392 3 (I.n+I.m) := by
    have h : I.n + d.goods + 1 ≤ 2*(I.n+I.m+1) := by
      change I.n + (Q.keptCount+I.n) + 1 ≤ _
      omega
    refine (V5RoundRepairRAM.cost_bound I.n _).trans ?_
    calc
      RAM.polyBound 49 3 (I.n + d.goods) ≤ 49 * (2*(I.n+I.m+1))^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = _ := by unfold RAM.polyBound; ring
  refine ⟨t, run.mono cost, banks.move frame pBanks, ?_⟩
  unfold OwnersAt V5Round.preparedOwners
  rw [fi 54 (.inr (by decide))]
  exact owners

theorem native_price : PriceRun := by
  intro I Q q W s safe banks input zero one products
  obtain ⟨t, run, ht, _, packed, marks, hf⟩ := V5RoundPriceRAM.run_packet_framed (V5Round.packet Q q) s
    (fun x => ratBits x ≤ W) safe banks.price input zero one products
  have hframe : Hold Q s t := by
    constructor
    · intro r hr
      simp only [descriptors, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ht.1.trans banks.price.1.symm
      · exact ht.2.1.trans banks.price.2.1.symm
      · exact ht.2.2.1.trans banks.price.2.2.1.symm
      · exact ht.2.2.2.1.trans banks.price.2.2.2.1.symm
      · exact ht.2.2.2.2.1.trans banks.price.2.2.2.2.1.symm
      · exact ht.2.2.2.2.2.trans banks.price.2.2.2.2.2.symm
      all_goals exact hf.1 _ (by decide)
    · intro j
      exact hf.2 _ (banks.keyAbovePrice.trans (Nat.le_add_right _ _))
  exact ⟨t, run, price_readout Q q t (banks.move hframe ht) packed marks⟩

theorem roundSound_native {R : V5ProducerComposition.Representation} (stride : ℕ)
    (leaf : Fragment) [leaf.FixedAccess] (CL EL : ℕ) (S : Polynomial ℕ)
    (entry : InputReceipt R stride S) (hleaf : LeafRun leaf CL EL) :
    RoundSound R (stage stride leaf V5RoundRepairRAM.driverFragment CL EL 392 3 S) outputLayout 1 :=
  roundSound stride leaf V5RoundRepairRAM.driverFragment CL EL 392 3 S entry native_price hleaf native_repair

def leafBases (s : Mem) : V5RoundLeafDriverRAM.Bases := ⟨⟨s.index 12, s.index 53, s.index 54⟩, s.index 52⟩

def SeedRun (seed : Fragment) (C E : ℕ) : Prop :=
  ∀ {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (W : ℕ) (s : Mem),
    Q.IsPreparation → Safe W s → ratBits (I.n : ℚ) ≤ W → PriceAt Q q s →
    ∃ t, seed.Run (fun x => ratBits x ≤ W) s (RAM.polyBound C E (I.n+I.m)) t ∧ PriceAt Q q t ∧
      V5RoundLeafDriverRAM.Seed (V5Round.packet Q q).pack (leafBases t) t

def LeafCallbacks (ls ll us ul : Fragment) (C E : ℕ) : Prop :=
  ∀ {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (W : ℕ) (s : Mem),
    Q.IsPreparation → Safe W s → ratBits (I.n : ℚ) ≤ W →
    V5RoundRepairRAM.Room (V5Round.packet Q q).pack W → PriceAt Q q s →
    let d := (V5Round.packet Q q).pack
    let b := leafBases s
    let p := fun x : ℚ => ratBits x ≤ W
    let z := RAM.polyBound C E (I.n+I.m)
    V5RoundLeafDriverRAM.StartSpec false d b p ls z ∧ V5RoundLeafDriverRAM.StepSpec false d b p ll z ∧
    V5RoundLeafDriverRAM.StartSpec true d b p us z ∧ V5RoundLeafDriverRAM.StepSpec true d b p ul z

def leafFragment (seed ls ll us ul : Fragment) : Fragment :=
  seed.seq (V5RoundLeafDriverRAM.both ls ll us ul)

instance (seed ls ll us ul : Fragment) [seed.FixedAccess] [ls.FixedAccess] [ll.FixedAccess] [us.FixedAccess]
    [ul.FixedAccess] : (leafFragment seed ls ll us ul).FixedAccess := by
  unfold leafFragment
  infer_instance

private theorem leaf_driver_cost (d : Packed) (n m C E : ℕ) (hn : d.agents = n) (hb : d.goods ≤ n+m) :
    let z := RAM.polyBound C E (n+m)
    V5RoundLeafDriverRAM.bothCost d z z z z ≤ RAM.polyBound (6*C+30) (E+1) (n+m) := by
  let N := n+m+1
  let U := N^E
  let T := N^(E+1)
  have pos : 0 < N := by unfold N; omega
  have u₁ : 1 ≤ U := Nat.one_le_pow _ _ pos
  have uₜ : U ≤ T := Nat.pow_le_pow_right pos (by omega)
  have nₜ : n ≤ T := by
    have hN : n ≤ N := by unfold N; omega
    apply hN.trans
    simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ E+1 by omega)
  have t₁ : 1 ≤ T := Nat.one_le_pow _ _ pos
  have hsum : d.agents+d.goods ≤ 2*N := by unfold N; omega
  have hcost : C*U+3 ≤ (C+3)*U := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 3 u₁) _
  have hloop : (d.agents+d.goods)*(C*U+3) ≤ 2*(C+3)*T := by
    calc
      _ ≤ (2*N)*((C+3)*U) := Nat.mul_le_mul hsum hcost
      _ = _ := by unfold T U; rw [pow_succ]; ac_rfl
  have hup : C*U ≤ C*T := Nat.mul_le_mul_left _ uₜ
  unfold V5RoundLeafDriverRAM.bothCost V5RoundLeafDriverRAM.passCost V5RoundLeafDriverRAM.loopCost
  change 4*d.agents+4 + (1 + (C*U + ((d.agents+d.goods)*(C*U+3)+2) +
    (1 + (C*U + ((d.agents+d.goods)*(C*U+3)+2))))) ≤ (6*C+30)*T
  rw [hn] at hloop ⊢
  have f : (6*C+30)*T = 4*T + 14*T + 2*(C*T) + 2*(2*(C+3)*T) := by ring
  rw [f]
  omega

private theorem leaf_geometry {I : Instance} {Q : Preparation I true} {q : Q.prepared.Agent → ℚ}
    {s : Mem} (price : PriceAt Q q s) :
    let d := (V5Round.packet Q q).pack
    let b := leafBases s
    V5RoundLeafDriverRAM.Geometry d b ∧ V5RoundLeafDriverRAM.Header d b true s ∧
      V5RoundLeafDriverRAM.Payload d b s := by
  let d := (V5Round.packet Q q).pack
  let b := leafBases s
  have h := price.banks
  have key := h.keyBeforeActive
  have low := h.keyAbovePrice
  refine ⟨⟨?_,?_,?_,h.activeBeforeCover,h.coverBeforeOwner⟩,
    ⟨h.price.1,h.price.2.1,rfl,?_,rfl,rfl,rfl⟩,price.prices,price.marks⟩
  · change 4 ≤ s.index 12
    rw [h.price.2.2.2.2.1]
    simp only [priceAddr, Nat.add_zero]
    omega
  · change s.index 12 + Q.prepared.m ≤ s.index 52
    rw [h.price.2.2.2.2.1]
    simp only [priceAddr,markAddr,Nat.add_zero] at low ⊢
    omega
  · change markAddr I.n Q.prepared.m I.n 0 ≤ s.index 52
    omega
  · exact h.price.2.2.2.2.2

theorem native_leaf_driver (seed ls ll us ul : Fragment) (CS ES C E : ℕ)
    (seedRun : SeedRun seed CS ES) (callbacks : LeafCallbacks ls ll us ul C E) :
    LeafRun (leafFragment seed ls ll us ul) (CS + (6*C+30)) (max ES (E+1)) := by
  intro I Q q W s hQ safe label room prices
  obtain ⟨u,r₀,p₀,seed₀⟩ := seedRun Q q W s hQ safe label prices
  obtain ⟨geom,header,payload⟩ := leaf_geometry p₀
  obtain ⟨startL,stepL,startU,stepU⟩ := callbacks Q q W u hQ r₀.safe_end label room p₀
  obtain ⟨t,r₁,_,out,_,lo,up,df,fi⟩ := V5RoundLeafDriverRAM.both_correct (V5Round.packet Q q).pack (leafBases u)
    (fun x => ratBits x ≤ W) ls ll us ul _ _ _ _ u geom header payload r₀.safe_end seed₀ startL stepL startU stepU
  have hm : Q.prepared.m ≤ I.n+I.m := by
    have h := Fintype.card_le_of_injective Q.keptGood hQ.1.injective
    simp only [Fintype.card_fin] at h
    change Q.keptCount+I.n ≤ I.n+I.m
    omega
  have r₁' := r₁.mono (leaf_driver_cost (V5Round.packet Q q).pack I.n I.m C E rfl hm)
  have hold : Hold Q u t := by
    constructor
    · intro j hj
      simp only [descriptors, List.mem_cons, List.mem_nil_iff, or_false] at hj
      apply fi
      · unfold V5RoundLeafDriverRAM.Protected
        omega
      · omega
      · omega
      · omega
    · intro j
      have high := p₀.banks.keyHigh
      have ha := p₀.banks.keyBeforeActive
      have hc := p₀.banks.activeBeforeCover
      have ho := p₀.banks.coverBeforeOwner
      have hj := j.isLt
      apply df
      · omega
      · exact .inl (show u.index 44+j.val < u.index 52 by omega)
      · exact .inl (show u.index 44+j.val < u.index 53 by omega)
      · exact .inl (show u.index 44+j.val < u.index 54 by omega)
  have r8 := hold.1 8 (by simp [descriptors])
  have r9 := hold.1 9 (by simp [descriptors])
  have r10 := hold.1 10 (by simp [descriptors])
  have r11 := hold.1 11 (by simp [descriptors])
  have r12 := hold.1 12 (by simp [descriptors])
  have r13 := hold.1 13 (by simp [descriptors])
  have r53 := hold.1 53 (by simp [descriptors])
  have r54 := hold.1 54 (by simp [descriptors])
  have pb : V5RoundPriceRAM.Banks I.n Q.prepared.m t := by
    simpa only [V5RoundPriceRAM.Banks,r8,r9,r10,r11,r12,r13] using p₀.banks.price
  refine ⟨t,(r₀.seq r₁').mono (V5RamSize.polyBound_add_le CS _ ES _ _), ?_, ?_, ?_⟩
  · refine ⟨p₀.banks.move hold pb, ?_, ?_⟩
    · simp only [r12]
      exact out.1
    · exact out.2
  · rw [r53]
    exact lo
  · rw [r54]
    exact up

end EF1FPO.V5ProducerRound
