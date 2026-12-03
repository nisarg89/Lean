import EF1FPO.StronglyPolynomial.ReplayPairRAM
import EF1FPO.StronglyPolynomial.TrialExtraction
import EF1FPO.StronglyPolynomial.NativeShortQuery

/-! Fixed two-sided replay, keeping the first discrepancy and its oriented row. -/

set_option autoImplicit false

namespace EF1FPO.V5ReplayPairRAM.TrialReplay

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeGridCodec (WidthPredicate CodecSafe)
open V5NativeShortQuery (System Normal centre paths Snap capM)
open V5ReplayRosterRAM (Tape Resident IdxFrame ScalarFrame)

def atTape {n D : ℕ} (tape : Tape n D) (coef center : ℕ) : Config D :=
  ⟨300,260,324,320,coef,center,tape.encode⟩

def service : Block := block (⟨300,260,324,320,0,0,Fin.elim0⟩ : Config 0)

def bases : V5ReplayRosterRAM.RuntimePorts := V5TightPathsRAM.TrialExtraction.runtimeBases

def indices {n D : ℕ} (tape : Tape n D) : Set ℕ := tape.writes 260 false ∪ tape.writes 260 true

noncomputable def pathSource {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (k : ℕ) : V5Exact.Paths n D :=
  paths G (V5TightPathsRAM.Reader.roster n D) (centre r G (V5TightPathsRAM.Reader.roster n D) k)

def Select {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (tape : Tape n D)
    (coeff center : ℕ) (hold : ℕ → Mem → Prop) (k : ℕ) (cut : Option (Normal D)) (m : Mem) : Prop :=
  Stored (atTape tape coeff center) r (centre r G (V5TightPathsRAM.Reader.roster n D) k) m ∧
  Latched (atTape tape coeff center) cut m ∧ Resident tape 260 (pathSource r G k) m ∧ hold k m

structure Placement {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (tape : Tape n D) (coeff center B W : ℕ) (S : Set ℕ)
    (input : Mem → Prop) (hold : ℕ → Mem → Prop) : Prop where
  positive : ∀ i, 0 < r i
  valid : (atTape tape coeff center).Valid
  read : Disjoint (indices tape) (atTape tape coeff center).reads
  holds : ∀ k {m t}, IdxFrame (indices tape ∪ V5ReplayRosterRAM.serviceSlots 260) m t →
    ScalarFrame (atTape tape coeff center).writes m t → hold k m → hold k t
  keep : Disjoint (atTape tape coeff center).writes S
  bounds : cost D (capM n) ≤ B
  control : V5NativeShortQuery.snapIter ∉ indices tape ∪ V5ReplayRosterRAM.serviceSlots 260 ∧
    V5NativeShortQuery.snapStop ∉ indices tape ∪ V5ReplayRosterRAM.serviceSlots 260
  ports : bases.Protected (indices tape ∪ V5ReplayRosterRAM.serviceSlots 260)
  enter : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ u,
    CodecSafe W u → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k u →
    Resident tape 260 (pathSource r G k) u → input u →
    bases.At tape u ∧ V5ReplayRosterRAM.Layout tape 260 (pathSource r G k) ∧
    Stored (atTape tape coeff center) r (centre r G (V5TightPathsRAM.Reader.roster n D) k) u ∧
    u.data 310 = 0 ∧ hold k u ∧
    ∃ H Q K, Width r (centre r G (V5TightPathsRAM.Reader.roster n D) k) (capM n) H Q K W

theorem adapt {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (tape : Tape n D) (coeff center B W : ℕ) (S : Set ℕ)
    (input : Mem → Prop) (hold : ℕ → Mem → Prop)
    (place : Placement r G tape coeff center B W S input hold) :
    ∃ spec : V5NativeShortQuery.RosterService r G (V5TightPathsRAM.Reader.roster n D) tape bases 260 W B S input service,
      spec.Select = Select r G tape coeff center hold := by
  let L := atTape tape coeff center
  let V := indices tape
  let A := V5ReplayRosterRAM.serviceSlots 260
  let sel := Select r G tape coeff center hold
  let R := V5TightPathsRAM.Reader.roster n D
  refine ⟨⟨sel,place.control,place.ports,?_⟩,rfl⟩
  intro k hk u safe snap res given
  let q := centre r G R k
  let p := pathSource r G k
  obtain ⟨basis,lay,stored,flag,survive,H,Q,K,width⟩ := place.enter k hk u safe snap res given
  refine ⟨basis,lay,⟨stored,?_,res,survive⟩,?_,?_⟩
  · simp [V5NativeShortQuery.first,V5NativeShortQuery.shape,V5ExactSearch.firstCut,Latched,atTape,flag]
  · intro pre m a frame pure accepted
    have elem : ∀ j ∈ tape.static 260 p, a.index j = m.index j := by
      intro j hj
      apply frame j
      rintro (hf | ht)
      · exact Set.disjoint_left.mp (lay.readOnly false) hf hj
      · exact Set.disjoint_left.mp (lay.readOnly true) ht hj
    have dataEq : ScalarFrame L.writes m a := fun j _ => congrFun pure j
    have kept : IdxFrame (V ∪ A) m a := fun j h => frame j (fun w => h (.inl w))
    refine ⟨accepted.1.frame place.valid frame place.read dataEq,?_,
      accepted.2.2.1.frame_on elem,place.holds k kept dataEq accepted.2.2.2⟩
    simpa only [Latched,pure] using accepted.2.1
  · intro pre xs ys m hm resident left right leftLength rightLength accepted
    have hx : V5ShortCenterCompareRAM.NamesAt 260 260 261 L.encode xs m :=
      ⟨left.names.1,left.high,left.names.2⟩
    have hy : V5ShortCenterCompareRAM.NamesAt 260 262 263 L.encode ys m :=
      ⟨right.names.1,right.high,right.names.2⟩
    have state : State L r q pre m := ⟨accepted.1,accepted.2.1⟩
    obtain ⟨v,c,cost,run,chosen,frame,data⟩ := pair_correct L place.valid r q place.positive
      (capM n) H Q K W width xs ys (by unfold capM; omega) pre m hm state hx hy
    have elem : ∀ j ∈ tape.static 260 p, v.index j = m.index j :=
      fun j hj => frame j (fun hf => Set.disjoint_left.mp lay.serviceRead hf hj)
    have keepFrame : IdxFrame (V ∪ A) m v := fun j h => frame j (fun w => h (.inr w))
    have code : Block.Eval (Memory.AllData (WidthPredicate W)) service m c v := run
    refine ⟨v,c,cost.trans place.bounds,code,
      ⟨chosen.1,chosen.2,resident.frame_on elem,place.holds k keepFrame data accepted.2.2.2⟩,frame,?_⟩
    intro j hj
    have hS : j ∈ S := by simpa using hj
    exact data j (fun no => Set.disjoint_left.mp place.keep no hS)

end EF1FPO.V5ReplayPairRAM.TrialReplay
