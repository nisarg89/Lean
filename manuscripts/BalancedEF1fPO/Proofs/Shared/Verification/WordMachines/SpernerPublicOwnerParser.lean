import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicAllocationRelation
import Mathlib.Tactic

/-!
# Exact canonical owner parsing for the intrinsic verifier

The allocation code has one unary owner followed by false per item.
This module proves the converse to the existing round trip and gives a
linear-scan invariant on arbitrary words, including overlong, truncated,
out-of-range and empty owner fields. Source writing only.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicOwnerParser

abbrev Word:=List Bool

structure Input where
  source : SpernerPublicAllocationRelation.Instance
  answer : Word

private theorem unary_sound (start : ℕ) (bits : Word) (k : ℕ) (tail : Word)
    (h : parseUnaryOwnerPrefix start bits=some (k,tail)) :
    ∃ r,k=start+r ∧ bits=List.replicate r true++false::tail := by
  induction bits generalizing start with
  | nil => simp [parseUnaryOwnerPrefix] at h
  | cons b rest ih =>
      cases b with
      | false => simp [parseUnaryOwnerPrefix] at h; rcases h with ⟨rfl,rfl⟩; exact ⟨0,by omega,rfl⟩
      | true =>
          obtain ⟨r,hk,hr⟩:=ih (start+1) h
          refine ⟨r+1,by omega,?_⟩
          simp [hr,List.replicate_succ]

theorem owner_sound {n : ℕ} {bits tail : Word} {i : Fin n}
    (h : decodeOwnerPrefix n bits = some (i,tail)) : bits = ownerBits i ++ tail := by
  unfold decodeOwnerPrefix at h
  cases hp : parseUnaryOwnerPrefix 0 bits with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨k,rest⟩
      simp only [hp] at h
      change (if hk : k < n then some ((⟨k,hk⟩ : Fin n),rest) else none) =
        some (i,tail) at h
      by_cases hk : k < n
      · rw [dif_pos hk] at h
        have hpair := Option.some.inj h
        have howner : (⟨k,hk⟩ : Fin n) = i := congrArg Prod.fst hpair
        have htail : rest = tail := congrArg Prod.snd hpair
        obtain ⟨r,hr,hbits⟩ := unary_sound 0 bits k rest hp
        have hkr : r = i.val := by
          have hv : k = i.val := congrArg Fin.val howner
          have hzero : k = r := by simpa only [Nat.zero_add] using hr
          exact hzero.symm.trans hv
        simpa [ownerBits,hkr,htail,List.append_assoc] using hbits
      · simp only [dif_neg hk, reduceCtorEq] at h

theorem allocation_sound {n m : ℕ} {bits tail : Word} {A : Allocation n m}
    (h : decodeAllocationPrefix n m bits=some (A,tail)) : bits=allocationBits A++tail := by
  induction m generalizing bits tail with
  | zero =>
      simp [decodeAllocationPrefix] at h
      rcases h with ⟨rfl,rfl⟩
      simp [allocationBits]
  | succ m ih =>
      unfold decodeAllocationPrefix at h
      cases ho : decodeOwnerPrefix n bits with
      | none => simp [ho] at h
      | some p =>
          rcases p with ⟨owner,rest⟩
          simp only [ho] at h
          change (decodeAllocationPrefix n m rest).bind
            (fun p => some (Fin.cons owner p.1,p.2)) = some (A,tail) at h
          cases ht : decodeAllocationPrefix n m rest with
          | none => simp [ht] at h
          | some p =>
              rcases p with ⟨others,endWord⟩
              simp only [ht] at h
              change some (Fin.cons owner others,endWord) = some (A,tail) at h
              have hpair := Option.some.inj h
              have hA : Fin.cons owner others = A := congrArg Prod.fst hpair
              have htail : endWord = tail := congrArg Prod.snd hpair
              have hrest : rest = allocationBits others ++ endWord := ih ht
              rw [← hA,← htail,owner_sound ho,hrest]
              simp [allocationBits,List.ofFn_cons,List.append_assoc]

/-- Complete successful parsing is precisely canonical output equality. -/
theorem canonical_iff (a : Input) (A : Allocation a.source.n a.source.m) :
    decodeAllocationPrefix a.source.n a.source.m a.answer=some (A,[]) ↔
      a.answer=allocationBits A := by
  constructor
  · intro h; simpa using allocation_sound h
  · intro h; rw [h]; simpa using decodeAllocationPrefix_append A []

def accepted (a : Input) : Prop:=∃ A : Allocation a.source.n a.source.m,a.answer=allocationBits A

structure Scan where
  complete : List ℕ
  current : ℕ
  valid : Bool
  deriving DecidableEq

def initial : Scan:=⟨[],0,true⟩

def step (n m : ℕ) (s : Scan) (b : Bool) : Scan:=
  if b then ⟨s.complete,s.current+1,s.valid && decide (s.current+1 < n)⟩
  else ⟨s.complete++[s.current],0,
    s.valid && decide (s.current < n ∧ s.complete.length < m)⟩

def scan (n m : ℕ) (bits : Word):Scan:=bits.foldl (step n m) initial

def ownerListBits (xs : List ℕ):Word:=xs.flatMap (fun k=>List.replicate k true++[false])

/-- The two existing presentations of the canonical owner stream agree:
`flatMap` is `flatten` after `map`, and `map_ofFn` retains item order. -/
private theorem allocationBits_eq_ownerListBits {n m : ℕ} (A : Allocation n m) :
    allocationBits A = ownerListBits (List.ofFn fun g => (A g).val) := by
  simp only [allocationBits,ownerBits,ownerListBits,List.flatMap_def,List.map_ofFn]
  rfl

def passed (n m : ℕ) (s : Scan):Bool:=
  s.valid && decide (s.current=0 ∧ s.complete.length=m)

/-- Every «prefix» is exactly reconstructed, even after a validity failure.
Validity additionally bounds every already completed owner and its count. -/
theorem scan_invariant (n m : ℕ) (hn : 0 < n) (bits : Word) :
    bits=ownerListBits (scan n m bits).complete++List.replicate (scan n m bits).current true ∧
    (scan n m bits).complete.length+(scan n m bits).current ≤ bits.length ∧
    ((scan n m bits).valid=true →
      (scan n m bits).complete.length ≤ m ∧
      (scan n m bits).current < n ∧ ∀k∈(scan n m bits).complete,k < n) := by
  induction bits using List.reverseRecOn with
  | nil => simp [scan,initial,ownerListBits,hn]
  | append_singleton «prefix» b ih =>
      simp only [scan,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
      cases b with
      | false =>
          simp only [step,Bool.false_eq_true,↓reduceIte,List.length_append,List.length_singleton,
            ownerListBits,List.flatMap_append,List.flatMap_cons,List.flatMap_nil] at *
          rcases ih with ⟨hword,hlen,hvalid⟩
          refine ⟨?_,by omega,?_⟩
          · nth_rw 1 [hword]
            simp [List.append_assoc]
          · intro h
            simp only [Bool.and_eq_true,decide_eq_true_eq] at h
            obtain ⟨hc,hcur,hbounds⟩:=hvalid h.1
            refine ⟨by omega,hn,?_⟩
            intro k hk
            rcases List.mem_append.mp hk with hk | hk
            · exact hbounds k hk
            · have heq : k = (List.foldl (step n m) initial «prefix»).current :=
                List.mem_singleton.mp hk
              simpa only [heq] using h.2.1
      | true =>
          simp only [step,↓reduceIte,List.length_append,List.length_singleton] at *
          rcases ih with ⟨hword,hlen,hvalid⟩
          refine ⟨?_,by omega,?_⟩
          · nth_rw 1 [hword]
            simp [List.replicate_succ',List.append_assoc]
          · intro h
            simp only [Bool.and_eq_true,decide_eq_true_eq] at h
            obtain ⟨hc,hcur,hbounds⟩:=hvalid h.1
            exact ⟨hc,h.2,hbounds⟩

theorem scan_ownerList (n m : ℕ) (hn : 0 < n) (xs : List ℕ)
    (hlen : xs.length ≤ m) (howners : ∀k∈xs,k < n) :
    scan n m (ownerListBits xs)=⟨xs,0,true⟩ := by
  have hRun : ∀ «prefix» rest : List ℕ,
      «prefix».length+rest.length ≤ m → (∀k∈«prefix»++rest,k < n) →
      (ownerListBits rest).foldl (step n m) ⟨«prefix»,0,true⟩=⟨«prefix»++rest,0,true⟩ := by
    intro «prefix» rest
    induction rest generalizing «prefix» with
    | nil => simp [ownerListBits]
    | cons k tail ih =>
        intro hcount hbound
        have hk : k < n:=hbound k (by simp)
        have hOnes : (List.replicate k true).foldl (step n m) ⟨«prefix»,0,true⟩=
            ⟨«prefix»,k,true⟩ := by
          have hAux : ∀ j ≤ k,(List.replicate j true).foldl (step n m) ⟨«prefix»,0,true⟩=
              ⟨«prefix»,j,true⟩ := by
            intro j hj
            induction j with
            | zero => simp
            | succ j ihj =>
                rw [List.replicate_succ',List.foldl_append]
                simp [ihj (by omega),step,show j+1 < n by omega]
          exact hAux k le_rfl
        simp only [ownerListBits,List.flatMap_cons,List.foldl_append]
        rw [hOnes]
        have hc : «prefix».length < m:=by simp at hcount; omega
        simp only [List.foldl_cons,List.foldl_nil,step,Bool.false_eq_true,↓reduceIte,hk,hc,
          and_self,decide_true,Bool.and_self]
        simpa only [ownerListBits,List.append_assoc,List.cons_append,List.nil_append] using ih («prefix»++[k]) (by simp at *; omega)
          (by simpa [List.append_assoc] using hbound)
  simpa [scan,initial] using hRun [] xs (by simpa using hlen) (by simpa using howners)

theorem passed_iff (a : Input) :
    passed a.source.n a.source.m (scan a.source.n a.source.m a.answer)=true ↔ accepted a := by
  constructor
  · intro h
    have hi:=scan_invariant a.source.n a.source.m a.source.positive a.answer
    simp only [passed,Bool.and_eq_true,decide_eq_true_eq] at h
    have hb:=hi.2.2 h.1
    let A : Allocation a.source.n a.source.m:=fun g=>
      ⟨(scan a.source.n a.source.m a.answer).complete[g.val]'(by omega),
        hb.2.2 _ (List.getElem_mem (by omega))⟩
    refine ⟨A,?_⟩
    rw [hi.1,h.2.1]
    simp only [List.replicate_zero,List.append_nil]
    have hlist : List.ofFn (fun g=> (A g).val)=
        (scan a.source.n a.source.m a.answer).complete := by
      apply List.ext_getElem <;> simp [A,h.2.2]
    calc
      ownerListBits (scan a.source.n a.source.m a.answer).complete =
          ownerListBits (List.ofFn fun g => (A g).val) :=
        congrArg ownerListBits hlist.symm
      _ = allocationBits A := (allocationBits_eq_ownerListBits A).symm
  · rintro ⟨A,hA⟩
    rw [hA]
    rw [allocationBits_eq_ownerListBits A,scan_ownerList a.source.n a.source.m a.source.positive _ (by simp)
      (by intro k hk; obtain ⟨g,rfl⟩:=List.mem_ofFn.mp hk; exact (A g).isLt)]
    simp [passed]

end FairDivision.FE.SpernerPublicOwnerParser
