import EF1FPO.StronglyPolynomial.ProducerRound
import EF1FPO.StronglyPolynomial.RoundLeafDriverNative
import EF1FPO.StronglyPolynomial.RoundSeedsRAM
import EF1FPO.Core.Geometry

/-! Reserve native round scratch from the immutable table, retained keys and
readable weight slice. Then run the audited price, upper seed, leaf, repair and
recovery fragments. The scalar width follows from the manuscript’s bound on
greatest weights; no arithmetic or leaf-stage receipt is needed by
`roundSound_readable`. The legacy fixed-port representation still needs
a placement guarantee from the weight producer. -/

set_option autoImplicit false

namespace EF1FPO.V5ProducerRoundNative

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape
open V5ProducerComposition (Stage Safe Width RoundSound Table)
open V5ProducerRound (Banks Seed LeafRun)
open V5RamSize (Height)

abbrev Mem := Memory ℚ
abbrev ports := V5PrepareTableRAM.ports

def TableFloor (s : Mem) : Prop := 4 ≤ s.index 43 ∧ 4 ≤ s.index 44

def WeightLayout (weight : ℕ → ℕ) {I : Instance} (Q : Preparation I true) (s : Mem) : Prop :=
  TableFloor s ∧ 4 ≤ s.index 45 ∧ ∀ i : Q.prepared.Agent, weight i.val = s.index 45 + i.val

def Input {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (s : Mem) : Prop :=
  V5ProducerScale.StaticAt (ports (fun _ => 0)) Q s ∧ TableFloor s ∧ 4 ≤ s.index 45 ∧
  ∀ i : Q.prepared.Agent, s.data (s.index 45 + i.val) = q i

def representation (weight : ℕ → ℕ) : V5ProducerComposition.Representation :=
  { V5ProducerScale.representation (ports weight) with
    weighted := fun Q q s => (V5ProducerScale.representation (ports weight)).weighted Q q s ∧
      WeightLayout weight Q s }

private def seeded (weight : ℕ → ℕ) : V5ProducerComposition.Representation :=
  { representation weight with weighted := fun Q q s => Seed Q q 1 s }

def pick (src : ℕ) : Block := .branch (.addrLT 50 src) (.op (.addrCopy 50 src)) .skip

def tailTerm : AddressTerm 71 :=
  32 + .reg 42 + 3 * V5ProducerRound.cellsTerm + 2 * V5ProducerRound.nTerm +
    V5ProducerRound.goodsTerm + V5ProducerRound.kTerm

def reserveTerm : AddressTerm 71 := .reg 50 + tailTerm

def reserve : Block := .seq (.op (.addrCopy 50 43)) <|
  .seq (pick 44) (.seq (pick 45) (V5ProducerRound.install 80 (50,reserveTerm)))

def reserveFragment : Fragment := .ofBlock reserve

def setupFragment : Fragment := reserveFragment.seq (V5ProducerRound.setupFragment 1)

noncomputable def scalar : Polynomial ℕ := Polynomial.C 5000 * Polynomial.X ^ 5

instance : reserveFragment.FixedAccess := by
  unfold reserveFragment
  infer_instance

instance : setupFragment.FixedAccess := by
  unfold setupFragment
  infer_instance

theorem table_floor_preserved {I : Instance} (weight : ℕ → ℕ) (Q : Preparation I true) (s t : Mem)
    (h : TableFloor s) (frame : V5ProducerScale.StaticFrame (ports weight) Q s t) : TableFloor t := by
  have h43 : t.index 43 = s.index 43 := frame.1 43 (by simp [V5PrepareTableRAM.ports])
  have h44 : t.index 44 = s.index 44 := frame.1 44 (by simp [V5PrepareTableRAM.ports])
  simpa only [TableFloor, h43, h44] using h

theorem input_of_weight_post {I : Instance} (weight : ℕ → ℕ) (Q : Preparation I true)
    (q : Q.prepared.Agent → ℚ) (s : Mem)
    (post : (V5ProducerScale.representation (ports weight)).weighted Q q s)
    (layout : WeightLayout weight Q s) : Input Q q s := by
  refine ⟨post.1,layout.1,layout.2.1,?_⟩
  intro i
  rw [← layout.2.2 i]
  exact post.2 i

private theorem pick_correct (src : ℕ) (s : Mem) (P : ℚ → Prop) (safe : s.AllData P) :
    ∃ t k, k ≤ 3 ∧ Block.Eval (Memory.AllData P) (pick src) s k t ∧
      t.data = s.data ∧ t.index 50 = max (s.index 50) (s.index src) ∧
      (∀ j, j ≠ 50 → t.index j = s.index j) := by
  by_cases h : s.index 50 < s.index src
  · let t := s.putIndex 50 (s.index src)
    have st : t.AllData P := safe.putIndex _ _
    exact ⟨t,3,le_rfl,.branchTrue (by simp [Cond.test,h]) (Block.Eval.op_addrCopy s 50 src safe st),
      rfl,by simp [t,max_eq_right h.le],fun j hj => Memory.putIndex_ne _ hj _⟩
  · exact ⟨s,1,by decide,.branchFalse (by simp [Cond.test,h]) (.skip safe),rfl,
      (max_eq_left (le_of_not_gt h)).symm,fun _ _ => rfl⟩

private abbrev env (s : Mem) : Fin 71 → ℕ := fun i => s.index i.val

private theorem reserve_clock (s : Mem) (n m k : ℕ) (hn : s.index 41 = n)
    (hm : s.index 42 = m) (hk : s.index 38 = k) (hkm : k ≤ m) :
    reserveTerm.cost (env s) + 8 ≤ RAM.polyBound 1500 2 (n+m) := by
  have he : reserveTerm.cost (env s) = 168 + 8*m + 37*n + 13*(k+n) + 8*k + 45*(n*(k+n)) := by
    simp only [reserveTerm, tailTerm, V5ProducerRound.cellsTerm, V5ProducerRound.goodsTerm,
      V5ProducerRound.nTerm, V5ProducerRound.kTerm, OfNat.ofNat, HAdd.hAdd, Add.add, HMul.hMul, Mul.mul,
      AddressTerm.cost, AddressOp.cost, AddressTerm.value, AddressOp.value]
    simp only [env, Fin.val_ofNat, show 38 % 71 = 38 by decide, show 41 % 71 = 41 by decide,
      show 42 % 71 = 42 by decide, hk, hn, hm]
    let g := k+n
    let c := 1 + ((1 + (1 + (2+4*n))) + (4 + (5+4*n)*g))
    let t₁ := 1 + (1 + (2+4*m))
    let t₂ := t₁ + (1 + (c + (4 + (5+4*3)*(n*g))) + (2+4*(3*(n*g))))
    let t₃ := t₂ + (1 + (1 + (4+(5+4*2)*n)) + (2+4*(2*n)))
    let t₄ := t₃ + ((1 + (1 + (2+4*n))) + (2+4*g))
    let t₅ := t₄ + (1 + (2+4*k))
    change 1 + (t₅ + (2 + 4*(32+m+3*(n*g)+2*n+g+k))) = 168+8*m+37*n+13*g+8*k+45*(n*g)
    dsimp [t₅,t₄,t₃,t₂,t₁,c,g]
    ring
  rw [he]
  let N := n+m+1
  have one : 1 ≤ N := by unfold N; omega
  have le₁ : N ≤ N^2 := by rw [pow_two]; simpa using Nat.mul_le_mul_left N one
  have le₂ : n*(k+n) ≤ N^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
  have nn : n ≤ N^2 := (by unfold N; omega : n ≤ N).trans le₁
  have mm : m ≤ N^2 := (by unfold N; omega : m ≤ N).trans le₁
  have kg : k+n ≤ N^2 := (by unfold N; omega : k+n ≤ N).trans le₁
  have one₂ := one.trans le₁
  change _ ≤ 1500*N^2
  omega

theorem reserve_correct {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ)
    (hQ : Q.IsPreparation) (W : ℕ) (s : Mem) (hs : Safe W s) (input : Input Q q s) :
    ∃ t, reserveFragment.Run (fun x => ratBits x ≤ W) s (RAM.polyBound 1500 2 (I.n+I.m)) t ∧
      Seed Q q 1 t ∧ t.data = s.data ∧ (∀ j < 80, j ≠ 50 → t.index j = s.index j) := by
  let P := fun x : ℚ => ratBits x ≤ W
  let u := s.putIndex 50 (s.index 43)
  have su : u.AllData P := hs.putIndex _ _
  have first := Block.Eval.op_addrCopy s 50 43 hs su
  obtain ⟨v,j,hj,ev,vd,vm,vi⟩ := pick_correct 44 u P su
  obtain ⟨w,k,hk,ew,wd,wm,wi⟩ := pick_correct 45 v P ev.safe_end
  have f (r : ℕ) (hr : r ≠ 50) : w.index r = s.index r :=
    (wi r hr).trans ((vi r hr).trans (Memory.putIndex_ne _ hr _))
  have hh : w.index 50 = max (max (s.index 43) (s.index 44)) (s.index 45) := by
    rw [wm, vm, vi 45 (by decide)]
    simp [u]
  have wb : w.index 38 = Q.keptCount := (f 38 (by decide)).trans input.1.2.2.1
  have wn : w.index 41 = I.n := (f 41 (by decide)).trans input.1.1
  have wg : w.index 42 = I.m := (f 42 (by decide)).trans input.1.2.1
  have hkm : Q.keptCount ≤ I.m := by simpa using Fintype.card_le_of_injective Q.keptGood hQ.1.injective
  obtain ⟨l,x,ex,hl,xd,xi,xv⟩ := AddressTerm.correct (P := P) reserveTerm (env w)
    80 w (by decide) (fun _ => rfl) ew.safe_end
  let t := x.putIndex 50 (x.index 80)
  have sx : x.AllData P := ex.safe_end
  have et := Block.Eval.op_addrCopy x 50 80 sx (sx.putIndex _ _)
  have dt : t.data = s.data := xd.trans (wd.trans vd)
  have ft (r : ℕ) (hr : r < 80) (hne : r ≠ 50) : t.index r = s.index r :=
    (Memory.putIndex_ne _ hne _).trans ((xi r hr).trans (f r hne))
  let H := max (max (s.index 43) (s.index 44)) (s.index 45)
  let B := I.n*Q.prepared.m
  have value : t.index 50 = H + (32 + I.m + 3*B + 2*I.n + Q.prepared.m + Q.keptCount) := by
    have eq : t.index 50 = reserveTerm.value (env w) := (Memory.putIndex_same ..).trans xv
    change t.index 50 = w.index 50 + (32+w.index 42+3*(w.index 41*(w.index 38+w.index 41))+
      2*w.index 41+(w.index 38+w.index 41)+w.index 38) at eq
    rw [eq,hh,wg,wn,wb]
    rfl
  have h43 : s.index 43 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have h44 : s.index 44 ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have h45 : s.index 45 ≤ H := le_max_right _ _
  have k43 : t.index 43 = s.index 43 := ft 43 (by decide) (by decide)
  have k44 : t.index 44 = s.index 44 := ft 44 (by decide) (by decide)
  have k45 : t.index 45 = s.index 45 := ft 45 (by decide) (by decide)
  have stat : V5ProducerScale.StaticAt (ports (fun _ => 0)) Q t := by
    refine ⟨(ft 41 (by decide) (by decide)).trans input.1.1,
      (ft 42 (by decide) (by decide)).trans input.1.2.1,
      (ft 38 (by decide) (by decide)).trans input.1.2.2.1, ?_, ?_⟩
    · intro i g
      simpa only [V5ProducerScale.immutableCell, V5PrepareTableRAM.ports, dt, k43] using input.1.2.2.2.1 i g
    · intro i
      simpa only [V5ProducerScale.keyCell, V5PrepareTableRAM.ports, dt, k44] using input.1.2.2.2.2 i
  have seed : Seed Q q 1 t := by
    refine ⟨stat,k43.symm ▸ input.2.1.1,k44.symm ▸ input.2.1.2,k45.symm ▸ input.2.2.1,?_,?_,?_,?_,?_,?_⟩
    · rw [k43,value]
      change s.index 43 + B ≤ _
      omega
    · rw [k44,value]; omega
    · rw [k45,value,Nat.one_mul]; omega
    · rw [value]; exact max_le (by omega) (by omega)
    · rw [value]
      simp only [V5RoundPriceRAM.markAddr,Nat.add_zero]
      change 4+B+I.n+Q.prepared.m+B ≤ _
      omega
    · intro i
      simpa only [k45,dt,Nat.one_mul] using input.2.2.2 i
  have clock := reserve_clock w I.n I.m Q.keptCount wn wg wb hkm
  have exec : Block.Eval (Memory.AllData P) reserve s (1+(j+(k+(l+1)))) t :=
    first.seq (ev.seq (ew.seq (ex.seq et)))
  exact ⟨t,(Fragment.Run.ofBlock exec).mono (show _ ≤ _ by omega),seed,dt,ft⟩

theorem setup_of_weight_post {I : Instance} (weight : ℕ → ℕ) (Q : Preparation I true)
    (q : Q.prepared.Agent → ℚ) (hQ : Q.IsPreparation) (W : ℕ) (s : Mem) (hs : Safe W s)
    (post : (V5ProducerScale.representation (ports weight)).weighted Q q s)
    (layout : WeightLayout weight Q s) :
    ∃ t, setupFragment.Run (fun x => ratBits x ≤ W) s (RAM.polyBound 2001 2 (I.n+I.m)) t ∧
      Banks Q t ∧ V5RoundPriceRAM.Input (V5Round.packet Q q) t := by
  obtain ⟨u,ru,seed,_,_⟩ := reserve_correct Q q hQ W s hs (input_of_weight_post weight Q q s post layout)
  obtain ⟨t,rt,bank,inp⟩ := V5ProducerRound.setup_correct Q q hQ 1 W u ru.safe_end seed
  exact ⟨t,(ru.seq rt).mono (V5RamSize.polyBound_add_le 1500 501 2 2 _), bank, inp⟩

theorem arithmetic_room {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (q : Q.prepared.Agent → ℚ)
    (hQ : Q.IsPreparation) (hq : Q.prepared.IsGreatestFeasible Q.prepared.cap (fun i => (q i : ℝ)))
    (hw : Width scalar a b ≤ W) :
    (∀ i g, ratBits (q i * Q.prepared.v i g) ≤ W) ∧
      V5RoundRepairRAM.Room (V5Round.packet Q q).pack W ∧
      (∀ j ≤ n, ratBits (j : ℚ) ≤ W) := by
  let N := V5ScalarEnvelope.inputSize a b
  let L := 20 * N^3 + 4
  let B := 1024 * N^4
  let d := (V5Round.packet Q q).pack
  have budget : 5000 * N^5 ≤ W := by
    simpa [scalar, Width, V5PublicAssembly.scalarWidth, N, V5ScalarEnvelope.inputSize,
      V5ScalarEnvelope.inputBits] using hw
  have hN : 0 < N := by unfold N V5ScalarEnvelope.inputSize; omega
  have dimensions : n+m+1 ≤ N := by unfold N V5ScalarEnvelope.inputSize; omega
  have N3 : N ≤ N^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 3 by decide)
  have N5 : N ≤ N^5 := by simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 5 by decide)
  have N34 : N^3 ≤ N^4 := Nat.pow_le_pow_right hN (by decide)
  have N45 : N^4 ≤ N^5 := Nat.pow_le_pow_right hN (by decide)
  have N35 : N^3 ≤ N^5 := N34.trans N45
  have one3 : 1 ≤ N^3 := Nat.one_le_pow _ _ hN
  have one5 : 1 ≤ N^5 := Nat.one_le_pow _ _ hN
  have hm := V5Preparation.keptCount_le Q hQ
  have goodN : Q.prepared.m + 1 ≤ N := by
    change Q.keptCount+n+1 ≤ N
    omega
  have dN : d.goods + 1 ≤ N := goodN
  have hz : ratBits (0 : ℚ) ≤ W := by rw [show ratBits (0 : ℚ) = 3 by decide]; omega
  have ho : ratBits (1 : ℚ) ≤ W := by rw [show ratBits (1 : ℚ) = 3 by decide]; omega
  obtain ⟨vals, hp, _⟩ := V5ScalarEnvelope.prepared_height Q hQ
  have hp' : V5Preparation.preparedBits n m (V5ScalarEnvelope.inputBits a b) ≤ 16*N^3 := hp
  have L25 : L + 1 ≤ 25*N^3 := by unfold L; omega
  have dims : Q.prepared.n + Q.prepared.m + 1 ≤ 2*N := by
    change n+Q.prepared.m+1 ≤ 2*N
    omega
  have log : Q.prepared.LogInputBound L := by
    refine ⟨by unfold L; omega, ?_, fun i g => (vals i g).mono ?_⟩
    · unfold L
      omega
    · unfold L
      omega
  have cols : Q.prepared.PositiveColumns := by
    intro g
    obtain ⟨i, hi⟩ := Q.prepared_positive_goods hQ g
    exact ⟨i, by exact_mod_cast hi⟩
  have wb : Q.prepared.P L ≤ B := by
    calc
      _ ≤ 16 * (2*N) * (25*N^3) := Nat.mul_le_mul (Nat.mul_le_mul_left 16 dims) L25
      _ = 800 * N^4 := by ring
      _ ≤ B := by unfold B; omega
  have qB (i : Q.prepared.Agent) : Height B (q i) := by
    obtain ⟨v, he, _, hv, hd⟩ := Q.prepared.weight_height_of_greatest L log cols (fun i => (q i : ℝ)) hq i
    change (q i : ℝ) = (v : ℝ) at he
    have hvq : q i = v := by exact_mod_cast he
    rw [hvq]
    exact (show Height (Q.prepared.P L) v from ⟨hv,hd⟩).mono wb
  have vB (i : Q.prepared.Agent) (g : Q.prepared.Good) : Height B (Q.prepared.v i g) :=
    (vals i g).mono (by unfold B; omega)
  have prices (g : ℕ) (h : g < d.goods) : 0 ≤ RoundData.price d g ∧ Height (2*B) (RoundData.price d g) := by
    let gg : Q.prepared.Good := ⟨g,h⟩
    have eq : (RoundData.price d g : ℝ) = Q.prepared.price (fun i => (q i : ℝ)) gg :=
      (RoundData.packet_agrees (V5Round.packet Q q) hq.1.1).1 gg
    have hnn : 0 ≤ (RoundData.price d g : ℝ) := by rw [eq]; exact Q.prepared.price_nonneg _ hq.1.1 gg
    exact ⟨by exact_mod_cast hnn, V5Round.price_height Q q B hq.1.1 qB vB gg⟩
  have spend : 3 + 2*((2*B)*(d.goods+1)+d.goods) ≤ W := by
    have cost : (2*B)*(d.goods+1) ≤ 2048*N^5 := calc
      _ ≤ (2*B)*N := Nat.mul_le_mul_left _ dN
      _ = _ := by unfold B; ring
    have hd := dN.trans N5
    omega
  refine ⟨?_, V5RoundRepairRAM.room_of_height d (2*B) W hz ho prices spend, ?_⟩
  · intro i g
    apply ((qB i).mul (vB i g)).ratBits.trans
    unfold B
    omega
  · intro j hj
    have jh : Height N (j : ℚ) := by
      simp only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
      exact ⟨(hj.trans (by omega : n ≤ N)).trans Nat.lt_two_pow_self.le, Nat.one_le_pow N 2 (by decide)⟩
    exact jh.ratBits.trans (by omega)

private theorem seeded_receipt (weight : ℕ → ℕ) : V5ProducerRound.InputReceipt (seeded weight) 1 scalar := by
  intro n m hn a b W s Q q hw _ hQ hq seed
  obtain ⟨bids,spends,_⟩ := arithmetic_room Q q hQ hq hw
  exact ⟨seed,bids,spends⟩

private noncomputable def inner (leaf : Fragment) [leaf.FixedAccess] (C E : ℕ) : Stage :=
  V5ProducerRound.stage 1 leaf V5RoundRepairRAM.driverFragment C E 392 3 scalar

noncomputable def stage (leaf : Fragment) [leaf.FixedAccess] (C E : ℕ) : Stage := by
  let next := inner leaf C E
  exact ⟨reserveFragment.seq next.code,1500+next.coefficient,max 2 next.degree,next.scalar,inferInstance⟩

private theorem roundSound_of_input {R : V5ProducerComposition.Representation}
    (leaf : Fragment) [leaf.FixedAccess] (C E : ℕ) (leaves : LeafRun leaf C E)
    (readable : ∀ {I : Instance} (Q : Preparation I true) (q : Q.prepared.Agent → ℚ) (s : Mem),
      R.weighted Q q s → Input Q q s) :
    RoundSound R (stage leaf C E) V5ProducerRound.outputLayout 1 := by
  intro n m hn a b hb W s Q q hW hs hQ hq post
  obtain ⟨u,r,seed,_,_⟩ := reserve_correct Q q hQ W s hs (readable Q q s post)
  have hRound : RoundSound (seeded (fun _ => 0)) (inner leaf C E) V5ProducerRound.outputLayout 1 :=
    V5ProducerRound.roundSound_native 1 leaf C E scalar (seeded_receipt (fun _ => 0)) leaves
  obtain ⟨v,A,B,r',sp,bands,rec,dim,sep,buf⟩ := hRound n m hn a b hb W u Q q hW r.safe_end hQ hq seed
  have run : (stage leaf C E).Run W n m s v :=
    (r.seq r').mono (V5RamSize.polyBound_add_le 1500 _ 2 _ (n+m))
  exact ⟨v,A,B,run,sp,bands,rec,dim,sep,buf⟩

theorem roundSound (weight : ℕ → ℕ) (leaf : Fragment) [leaf.FixedAccess] (C E : ℕ)
    (leaves : LeafRun leaf C E) :
    RoundSound (representation weight) (stage leaf C E) V5ProducerRound.outputLayout 1 :=
  roundSound_of_input leaf C E leaves (fun Q q s h => input_of_weight_post weight Q q s h.1 h.2)

theorem leaf_from_seed (seed : Fragment) (C E : ℕ) (hseed : V5ProducerRound.SeedRun seed C E) :
    LeafRun (seed.seq V5RoundLeafDriverNative.fragment) (C+9600) (max E 4) := by
  intro I Q q W s hQ safe label repairRoom price
  obtain ⟨u,r₀,p₀,seeded⟩ := hseed Q q W s hQ safe label price
  let d := (V5Round.packet Q q).pack
  let b := V5ProducerRound.leafBases u
  have banks := p₀.banks
  have pbase : V5RoundLeafDriverNative.PriceBase d b := banks.price.2.2.2.2.1
  have pbound : 4 ≤ b.repair.prices := by
    change 4 ≤ u.index 12
    rw [banks.price.2.2.2.2.1]
    simp only [V5RoundPriceRAM.priceAddr,Nat.add_zero]
    omega
  have keyEnd := banks.keyBeforeActive
  have lowEnd := banks.keyAbovePrice
  have priceEnd : b.repair.prices+d.goods ≤ b.active := by
    change u.index 12 + Q.prepared.m ≤ u.index 52
    rw [banks.price.2.2.2.2.1]
    simp only [V5RoundPriceRAM.markAddr,V5RoundPriceRAM.priceAddr,Nat.add_zero] at lowEnd ⊢
    omega
  have geom : V5RoundLeafDriverRAM.Geometry d b := by
    refine ⟨pbound,priceEnd,?_,banks.activeBeforeCover,banks.coverBeforeOwner⟩
    change V5RoundPriceRAM.markAddr I.n Q.prepared.m I.n 0 ≤ u.index 52
    omega
  have header : V5RoundLeafDriverRAM.Header d b true u :=
    ⟨banks.price.1,banks.price.2.1,rfl,banks.price.2.2.2.2.2,rfl,rfl,rfl⟩
  have data : V5RoundLeafDriverRAM.Payload d b u := ⟨p₀.prices,p₀.marks⟩
  obtain ⟨t,r₁,_,pay,_,lo,up,df,fi⟩ := V5RoundLeafDriverNative.native_correct d b W u pbase
    (V5RoundLeafDriverNative.room_of_repair d W repairRoom label) geom header data r₀.safe_end seeded
  have guard (r : ℕ) (hr : r ∈ V5ProducerRound.descriptors) : t.index r = u.index r := by
    simp only [V5ProducerRound.descriptors,List.mem_cons,List.mem_nil_iff,or_false] at hr
    apply fi
    · unfold V5RoundLeafDriverRAM.Protected; omega
    · omega
    · omega
    · omega
  have e8 := guard 8 (by simp [V5ProducerRound.descriptors])
  have e9 := guard 9 (by simp [V5ProducerRound.descriptors])
  have e10 := guard 10 (by simp [V5ProducerRound.descriptors])
  have e11 := guard 11 (by simp [V5ProducerRound.descriptors])
  have e12 := guard 12 (by simp [V5ProducerRound.descriptors])
  have e13 := guard 13 (by simp [V5ProducerRound.descriptors])
  have e38 := guard 38 (by simp [V5ProducerRound.descriptors])
  have e42 := guard 42 (by simp [V5ProducerRound.descriptors])
  have e44 := guard 44 (by simp [V5ProducerRound.descriptors])
  have e52 := guard 52 (by simp [V5ProducerRound.descriptors])
  have e53 := guard 53 (by simp [V5ProducerRound.descriptors])
  have e54 := guard 54 (by simp [V5ProducerRound.descriptors])
  have e70 : t.index V5ProducerRound.outputLayout.base = u.index V5ProducerRound.outputLayout.base :=
    guard 70 (by simp [V5ProducerRound.descriptors])
  have b₁ : Banks Q t := by
    refine ⟨?_,e42.trans banks.original,e38.trans banks.kept,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [V5RoundPriceRAM.Banks,e8,e9,e10,e11,e12,e13] using banks.price
    · simpa only [e44] using banks.keyHigh
    · simpa only [e44] using banks.keyAbovePrice
    · simpa only [e44,e52] using banks.keyBeforeActive
    · simpa only [e52,e53] using banks.activeBeforeCover
    · simpa only [e53,e54] using banks.coverBeforeOwner
    · simpa only [e54,e70] using banks.ownerBeforeOut
    · simpa only [e70] using banks.outHigh
    · intro j
      have hj := j.isLt
      have high := banks.keyHigh
      have low₀ := banks.activeBeforeCover
      have low₁ := banks.coverBeforeOwner
      have hd := df (u.index 44+j.val) (by omega)
        (.inl (show u.index 44+j.val < u.index 52 by omega))
        (.inl (show u.index 44+j.val < u.index 53 by omega))
        (.inl (show u.index 44+j.val < u.index 54 by omega))
      change t.data (t.index 44+j.val) = _
      rw [e44, hd]
      exact banks.keys j
  have prepared : Q.prepared.m ≤ I.n+I.m := by
    have hk : Q.keptCount ≤ I.m := by simpa using Fintype.card_le_of_injective Q.keptGood hQ.1.injective
    change Q.keptCount+I.n ≤ _
    omega
  have r₁' := r₁.mono (V5RoundLeafDriverNative.cost_bound_original d I.n I.m rfl prepared)
  refine ⟨t,(r₀.seq r₁').mono (V5RamSize.polyBound_add_le C 9600 E 4 _),⟨b₁,?_,pay.2⟩,?_,?_⟩
  · simp only [e12]
    exact pay.1
  · rw [e53]
    exact lo
  · rw [e54]
    exact up

theorem roundSound_from_seed (weight : ℕ → ℕ) (seed : Fragment) [seed.FixedAccess] (C E : ℕ)
    (hseed : V5ProducerRound.SeedRun seed C E) :
    RoundSound (representation weight) (stage (seed.seq V5RoundLeafDriverNative.fragment) (C+9600) (max E 4))
      V5ProducerRound.outputLayout 1 :=
  roundSound weight _ _ _ (leaf_from_seed seed C E hseed)

def concreteLeaf : Fragment := V5RoundSeedsRAM.fragment.seq V5RoundLeafDriverNative.fragment

instance : concreteLeaf.FixedAccess := by
  unfold concreteLeaf
  infer_instance

noncomputable def concreteStage : Stage := stage concreteLeaf (30+9600) (max 2 4)

theorem native_seeds : V5ProducerRound.SeedRun V5RoundSeedsRAM.fragment 30 2 := by
  intro I Q q W s hQ safe label price
  let d := (V5Round.packet Q q).pack
  let M := V5RoundPriceRAM.markAddr I.n Q.prepared.m I.n 0
  have h := price.banks
  have lenKey := h.keyBeforeActive
  have lenActive := h.activeBeforeCover
  have lenCover := h.coverBeforeOwner
  have active : M ≤ s.index 52 := by have := h.keyAbovePrice; omega
  have owner : M ≤ s.index 54 := by omega
  have layout : V5RoundLeafUpdateRAM.Layout d s :=
    ⟨h.price.1,h.price.2.1,h.price.2.2.2.2.1,active,owner,.inl (by change s.index 52 + I.n ≤ s.index 54; omega)⟩
  have marks : V5RoundSeedsRAM.MarkInput d s := ⟨h.price.2.2.2.2.2,price.marks⟩
  obtain ⟨t,run,rr,frame,_,df⟩ := V5RoundSeedsRAM.run_upper_bits d s W safe label layout marks
  have pn : d.agents ≤ I.n+I.m := by change I.n ≤ _; omega
  have pm : d.goods ≤ I.n+I.m := by
    have hk : Q.keptCount ≤ I.m := by simpa using Fintype.card_le_of_injective Q.keptGood hQ.1.injective
    change Q.keptCount+I.n ≤ _
    omega
  have e8 := frame 8 (.inl (by decide))
  have e9 := frame 9 (.inl (by decide))
  have e10 := frame 10 (.inl (by decide))
  have e11 := frame 11 (.inl (by decide))
  have e12 := frame 12 (.inl (by decide))
  have e13 := frame 13 (.inl (by decide))
  have e38 := frame 38 (.inl (by decide))
  have e42 := frame 42 (.inl (by decide))
  have e44 := frame 44 (.inl (by decide))
  have e52 := frame 52 (.inl (by decide))
  have e53 := frame 53 (.inl (by decide))
  have e54 := frame 54 (.inl (by decide))
  have e70 : t.index V5ProducerRound.outputLayout.base = s.index V5ProducerRound.outputLayout.base :=
    frame 70 (.inr (by decide))
  have bank : Banks Q t := by
    refine ⟨?_,e42.trans h.original,e38.trans h.kept,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [V5RoundPriceRAM.Banks,e8,e9,e10,e11,e12,e13] using h.price
    · simpa only [e44] using h.keyHigh
    · simpa only [e44] using h.keyAbovePrice
    · simpa only [e44,e52] using h.keyBeforeActive
    · simpa only [e52,e53] using h.activeBeforeCover
    · simpa only [e53,e54] using h.coverBeforeOwner
    · simpa only [e54,e70] using h.ownerBeforeOut
    · simpa only [e70] using h.outHigh
    · intro j
      have hj := j.isLt
      have high := h.keyHigh
      change t.data (t.index 44+j.val) = _
      rw [e44,df _ (by omega) (.inl (by omega)) (.inl (by omega))]
      exact h.keys j
  have before (r : ℕ) (high : 4 ≤ r) (low : r < M) : t.data r = s.data r :=
    df r high (.inl (low.trans_le active)) (.inl (low.trans_le owner))
  refine ⟨t,run.mono (V5RoundSeedsRAM.cost_polyBound pn pm),⟨bank,?_,?_⟩,?_⟩
  · intro g hg
    rw [e12, before]
    · exact price.prices g hg
    · rw [h.price.2.2.2.2.1]
      simp only [V5RoundPriceRAM.priceAddr,Nat.add_zero]
      omega
    · rw [h.price.2.2.2.2.1]
      dsimp [M,V5RoundPriceRAM.priceAddr,V5RoundPriceRAM.markAddr]
      omega
  · intro i hi g hg
    rw [before]
    · exact price.marks i hi g hg
    · unfold V5RoundPriceRAM.markAddr
      omega
    · have prod := Nat.mul_le_mul_right Q.prepared.m (show i+1 ≤ I.n by omega)
      rw [Nat.add_mul,Nat.one_mul] at prod
      dsimp [M,V5RoundPriceRAM.markAddr]
      omega
  · exact rr.2

theorem roundSound_concrete (weight : ℕ → ℕ) :
    RoundSound (representation weight) concreteStage V5ProducerRound.outputLayout 1 :=
  roundSound_from_seed weight V5RoundSeedsRAM.fragment 30 2 native_seeds

/-- The viable dynamic ABI does not commit the weight producer to fixed absolute scalar cells. -/
def withReadableWeights (R : V5ProducerComposition.Representation) : V5ProducerComposition.Representation :=
  { R with weighted := fun Q q s => Input Q q s }

theorem roundSound_readable (R : V5ProducerComposition.Representation) :
    RoundSound (withReadableWeights R) concreteStage V5ProducerRound.outputLayout 1 :=
  roundSound_of_input concreteLeaf (30+9600) (max 2 4) (leaf_from_seed _ 30 2 native_seeds) (fun _ _ _ h => h)

end EF1FPO.V5ProducerRoundNative
