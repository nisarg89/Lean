import EF1FPO.StronglyPolynomial.Parametric
import EF1FPO.StronglyPolynomial.RamSize

open EF1FPO.V5Parametric EF1FPO.V5RamSize
namespace EF1FPO.V5ParametricBracket

structure Bracket where
  lo : ℚ
  hi : Option ℚ

def Bracket.initial : Bracket := ⟨0, none⟩
def Bracket.probe (b : Bracket) : ℚ := match b.hi with
  | none => b.lo+1
  | some hi => (b.lo+hi)/2

def Bracket.update (b : Bracket) (p : ℚ × Bool) : Bracket :=
  if p.2 then ⟨max b.lo p.1,b.hi⟩ else ⟨b.lo, some ((b.hi.map (fun h => min h p.1)).getD p.1)⟩

def Bracket.Valid (b : Bracket) (T : ℝ) : Prop :=
  0 ≤ b.lo ∧ (b.lo : ℝ) ≤ T ∧ ∀ hi ∈ b.hi, T < (hi : ℝ)

def Bracket.Covers (b : Bracket) (ps : List (ℚ × Bool)) : Prop :=
  ∀ r c, (r,c) ∈ ps → if c then r≤b.lo else ∃ hi ∈ b.hi, hi≤r

def Bracket.Sized (b : Bracket) (H : ℕ) : Prop := Height H b.lo ∧ ∀ hi ∈ b.hi, Height H hi

def Bracket.Inside (b : Bracket) (q : ℚ) : Prop := b.lo<q ∧ ∀ hi ∈ b.hi, q<hi

def roots : Tree → List ℚ
  | .leaf _ => []
  | .fixed _ y n => roots y ++ roots n
  | .root r _ y n => r :: (roots y ++ roots n)

def rootAt (tree : Tree) (test : ℚ → Bool) (k : ℕ) : Option ℚ :=
  ((tree.run test).probes[k]?).map Prod.fst

structure Response where
  verdict : Bool
  next : Option ℚ

abbrev Ordinary := ℚ → Option ℕ → Response

def Sound (ordinary : Ordinary) (tree : Tree) : Prop := ∀ q, 0<q → ∀ slot,
  (ordinary q slot).verdict = tree.eval q ∧
    (ordinary q slot).next = slot.bind (rootAt tree (fun r => decide (r<q)))

structure Outcome where
  bound : Bracket
  confirmed : List (ℚ × Bool)
  calls : List ℚ

def drive (ordinary : Ordinary) : ℕ → ℕ → Bracket → Outcome
  | 0, _, b => ⟨b,[],[]⟩
  | fuel+1, k, b =>
    let q := b.probe
    match (ordinary q (some k)).next with
    | none => ⟨b,[],[q]⟩
    | some r =>
      let v := (ordinary r none).verdict
      let z := drive ordinary fuel (k+1) (b.update (r,v))
      ⟨z.bound, (r,v)::z.confirmed, q::r::z.calls⟩

def search (ordinary : Ordinary) (D₀ : ℕ) : Outcome := drive ordinary D₀ 0 .initial

def Outcome.cost (out : Outcome) (ordinary admin : ℕ) : ℕ :=
  out.calls.length*ordinary+(out.calls.length+1)*admin

theorem positive_root_height (scale total : ℚ) (A B : ℕ) (ha : Height A scale) (hb : Height B total) :
    Height (A+B) (positiveSumRoot scale total) := (ha.mul hb).inv

theorem next_agrees (tree : Tree) (ref test : ℚ → Bool) (k : ℕ)
    (h : ∀ r c, (r,c) ∈ (tree.run ref).probes.take k → test r = c) :
    rootAt tree test k = rootAt tree ref k := by
  induction tree generalizing k with
  | leaf b => simp [rootAt,Tree.run]
  | fixed c y n hy hn =>
    cases c with
    | false =>
      have h' : ∀ r b, (r,b) ∈ (n.run ref).probes.take k → test r=b := by
        simpa [Tree.run,Run.tick] using h
      simpa [rootAt,Tree.run,Run.tick] using hn k h'
    | true =>
      have h' : ∀ r b, (r,b) ∈ (y.run ref).probes.take k → test r=b := by
        simpa [Tree.run,Run.tick] using h
      simpa [rootAt,Tree.run,Run.tick] using hy k h'
  | root r hr y n hy hn =>
    cases k with
    | zero => simp [rootAt,Tree.run,Run.record]
    | succ k =>
      have same : test r=ref r := h r (ref r) (by simp [Tree.run,Run.record])
      cases e : ref r with
      | false =>
        have ht : test r=false := same.trans e
        have h' : ∀ q b, (q,b) ∈ (n.run ref).probes.take k → test q=b := by
          intro q b hmem
          exact h q b (by simp [Tree.run,Run.record,e,hmem])
        simpa [rootAt,Tree.run,Run.record,e,ht] using hn k h'
      | true =>
        have ht : test r=true := same.trans e
        have h' : ∀ q b, (q,b) ∈ (y.run ref).probes.take k → test q=b := by
          intro q b hmem
          exact h q b (by simp [Tree.run,Run.record,e,hmem])
        simpa [rootAt,Tree.run,Run.record,e,ht] using hy k h'

private theorem trace_pair (tree : Tree) (test : ℚ → Bool) {r : ℚ} {b : Bool}
    (h : (r,b) ∈ (tree.run test).probes) : 0<r ∧ r ∈ roots tree ∧ test r=b := by
  induction tree with
  | leaf _ => simp [Tree.run] at h
  | fixed c y n hy hn =>
    cases c with
    | false =>
      obtain ⟨hp,hm,he⟩ := hn (by simpa [Tree.run,Run.tick] using h)
      exact ⟨hp, by simp [roots,hm],he⟩
    | true =>
      obtain ⟨hp,hm,he⟩ := hy (by simpa [Tree.run,Run.tick] using h)
      exact ⟨hp, by simp [roots,hm],he⟩
  | root q hq y n hy hn =>
    cases ht : test q with
    | false =>
      have hm : (r,b) = (q,false) ∨ (r,b) ∈ (n.run test).probes := by simpa [Tree.run,Run.record,ht] using h
      rcases hm with he | hm
      · cases he; exact ⟨hq,by simp [roots],ht⟩
      · obtain ⟨hp,hmem,he⟩ := hn hm
        exact ⟨hp,by simp [roots,hmem],he⟩
    | true =>
      have hm : (r,b) = (q,true) ∨ (r,b) ∈ (y.run test).probes := by simpa [Tree.run,Run.record,ht] using h
      rcases hm with he | hm
      · cases he; exact ⟨hq,by simp [roots],ht⟩
      · obtain ⟨hp,hmem,he⟩ := hy hm
        exact ⟨hp,by simp [roots,hmem],he⟩

theorem probe_correct (b : Bracket) (T : ℝ) (H : ℕ) (hb : b.Valid T) (hs : b.Sized H) :
    0<b.probe ∧ b.Inside b.probe ∧ Height (2*H+2) b.probe := by
  obtain ⟨hl,hT,hu⟩ := hb
  obtain ⟨hlo,hhi⟩ := hs
  have h1 : Height 0 (1 : ℚ) := by simp [Height]
  have h2 : Height 1 (2 : ℚ) := by simp [Height]
  cases hv : b.hi with
  | none =>
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · simp [Bracket.probe,hv]; linarith
    · simp [Bracket.probe,hv]
    · simp [hv]
    · simpa [Bracket.probe,hv] using (hlo.add h1).mono (show H+0+1≤2*H+2 by omega)
  | some u =>
    have hU : T < (u : ℝ) := hu u (by simp [hv])
    have hlt : b.lo<u := by exact_mod_cast hT.trans_lt hU
    have hmid : b.lo < (b.lo+u)/2 := by linarith
    have hmid' : (b.lo+u)/2 < u := by linarith
    have hh := (hlo.add (hhi u (by simp [hv]))).div h2
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · simpa [Bracket.probe,hv] using hl.trans_lt hmid
    · simpa [Bracket.probe,hv] using hmid
    · simpa [Bracket.probe,hv] using hmid'
    · simpa [Bracket.probe,hv,show H+H+1+1=2*H+2 by omega] using hh

private theorem agree_inside (b : Bracket) (ps : List (ℚ × Bool)) (h : b.Covers ps) (q : ℚ)
    (hq : b.Inside q) : ∀ r c, (r,c)∈ps → decide (r<q)=c := by
  intro r c hm
  have hc := h r c hm
  cases c with
  | true =>
    have hr : r≤b.lo := hc
    simp [hr.trans_lt hq.1]
  | false =>
    obtain ⟨u,hu,hr⟩ : ∃ hi∈b.hi, hi≤r := hc
    simp [not_lt_of_ge ((hq.2 u hu).le.trans hr)]

private theorem update_valid (b : Bracket) (T : ℝ) (r : ℚ) (c : Bool) (hb : b.Valid T)
    (hc : c=true ↔ (r:ℝ)≤T) : (b.update (r,c)).Valid T := by
  obtain ⟨hlo,hT,hhi⟩ := hb
  cases c with
  | true =>
    have hr := hc.mp rfl
    have hup : ((max b.lo r : ℚ) : ℝ)≤T := by
      rcases le_total b.lo r with h | h
      · simpa [max_eq_right h] using hr
      · simpa [max_eq_left h] using hT
    exact ⟨hlo.trans (le_max_left _ _),hup,hhi⟩
  | false =>
    have hr : T<(r:ℝ) := lt_of_not_ge (fun hr => Bool.false_ne_true (hc.mpr hr))
    refine ⟨hlo,hT,?_⟩
    intro u hu
    cases e : b.hi with
    | none =>
      have he : u=r := by simpa [Bracket.update,e,eq_comm] using hu
      rw [he]
      exact hr
    | some hi =>
      have he : u=min hi r := by simpa [Bracket.update,e,eq_comm] using hu
      rw [he]
      by_cases h : hi≤r
      · rw [min_eq_left h]; exact hhi hi (by simp [e])
      · rw [min_eq_right (le_of_not_ge h)]
        exact hr

private theorem update_covers (b : Bracket) (ps : List (ℚ × Bool)) (r : ℚ) (c : Bool)
    (hb : b.Covers ps) : (b.update (r,c)).Covers (ps++[(r,c)]) := by
  intro x v hv
  rcases List.mem_append.mp hv with hv | hv
  · have h := hb x v hv
    cases c with
    | true =>
      cases v with
      | true => exact (show x≤b.lo from h).trans (le_max_left _ _)
      | false => exact h
    | false =>
      cases v with
      | true => exact h
      | false =>
        obtain ⟨u,hu,hux⟩ : ∃ hi∈b.hi, hi≤x := h
        have e : b.hi=some u := by simpa [eq_comm] using hu
        exact ⟨min u r,by simp [Bracket.update,e],(min_le_left _ _).trans hux⟩
  · have he : (x,v)=(r,c) := by simpa using hv
    cases he
    cases c with
    | true => exact le_max_right _ _
    | false =>
      cases he' : b.hi with
      | none => exact ⟨r,by simp [Bracket.update,he'],le_rfl⟩
      | some u => exact ⟨min u r,by simp [Bracket.update,he'],min_le_right _ _⟩

private theorem update_sized (b : Bracket) (H : ℕ) (r : ℚ) (c : Bool)
    (hs : b.Sized H) (hr : Height H r) : (b.update (r,c)).Sized H := by
  obtain ⟨hl,hh⟩ := hs
  cases c with
  | true =>
    refine ⟨?_,hh⟩
    change Height H (max b.lo r)
    rcases le_total b.lo r with h | h
    · simpa [max_eq_right h] using hr
    · simpa [max_eq_left h] using hl
  | false =>
    refine ⟨hl,?_⟩
    intro u hu
    cases e : b.hi with
    | none =>
      have h : u=r := by simpa [Bracket.update,e,eq_comm] using hu
      simpa [h] using hr
    | some v =>
      have h : u=min v r := by simpa [Bracket.update,e,eq_comm] using hu
      have hv := hh v (by simp [e])
      rcases le_total v r with h' | h'
      · simpa [h,min_eq_left h'] using hv
      · simpa [h,min_eq_right h'] using hr

private structure Invariant (T : ℝ) (H : ℕ) (b : Bracket) (ps : List (ℚ × Bool)) : Prop where
  valid : b.Valid T
  covers : b.Covers ps
  sized : b.Sized H

private theorem update_inv (b : Bracket) (T : ℝ) (H : ℕ) (ps : List (ℚ × Bool))
    (r : ℚ) (c : Bool) (hb : Invariant T H b ps) (hr : Height H r) (hc : c=true ↔ (r:ℝ)≤T) :
    Invariant T H (b.update (r,c)) (ps++[(r,c)]) :=
  ⟨update_valid b T r c hb.valid hc,update_covers b ps r c hb.covers,update_sized b H r c hb.sized hr⟩

private theorem target_answer (tree : Tree) (T : ℝ)
    (closed : ∀ t : ℝ, 0<t → (tree.evalReal t=true ↔ t≤T))
    {r : ℚ} {c : Bool} (hm : (r,c) ∈ (tree.run tree.eval).probes) : c=true ↔ (r:ℝ)≤T := by
  obtain ⟨hpos,_,h⟩ := trace_pair tree tree.eval hm
  rw [← h, ← tree.evalReal_cast]
  exact closed _ (by exact_mod_cast hpos)

set_option maxHeartbeats 600000 in
private theorem drive_correct (ordinary : Ordinary) (tree : Tree) (hs : Sound ordinary tree)
    (H : ℕ) (hroot : ∀ r ∈ roots tree, Height H r) (T : ℝ)
    (closed : ∀ t : ℝ, 0<t → (tree.evalReal t=true ↔ t≤T))
    (fuel k : ℕ) (b : Bracket)
    (hrem : (tree.run tree.eval).probes.length ≤ k+fuel)
    (hb : Invariant T H b ((tree.run tree.eval).probes.take k)) :
    let out := drive ordinary fuel k b
    out.confirmed=(tree.run tree.eval).probes.drop k ∧
    out.bound=(out.confirmed.foldl Bracket.update b) ∧
    Invariant T H out.bound (tree.run tree.eval).probes ∧
    (∀ q∈out.calls, 0<q ∧ Height (2*H+2) q) ∧ out.calls.length≤2*fuel := by
  let ps := (tree.run tree.eval).probes
  change ps.length ≤ k+fuel at hrem
  change Invariant T H b (ps.take k) at hb
  induction fuel generalizing k b with
  | zero =>
    have hn : ps.length≤k := by omega
    have hinv : Invariant T H b ps := by simpa [List.take_of_length_le hn] using hb
    exact ⟨(List.drop_eq_nil_of_le hn).symm,rfl,hinv,by simp [drive],by simp [drive]⟩
  | succ f ih =>
    let q := b.probe
    obtain ⟨hq,hi,hqW⟩ := probe_correct b T H hb.valid hb.sized
    have hnext : (ordinary q (some k)).next = ((ps.drop k).head?).map Prod.fst := by
      have h := (hs q hq (some k)).2
      change (ordinary q (some k)).next = rootAt tree (fun r => decide (r<q)) k at h
      rw [h,next_agrees tree tree.eval _ k (agree_inside b (ps.take k) hb.covers q hi)]
      simp [rootAt,ps]
    cases ht : ps.drop k with
    | nil =>
      have hn := List.drop_eq_nil_iff.mp ht
      have hinv : Invariant T H b ps := by simpa [List.take_of_length_le hn] using hb
      have hnone : (ordinary q (some k)).next = none := by simp [hnext,ht]
      have he : drive ordinary (f+1) k b = ⟨b,[],[q]⟩ := by simp [drive,q,hnone]
      rw [he]
      refine ⟨rfl,rfl,hinv,?_ ,?_⟩
      · intro t hm
        simp at hm
        subst t
        exact ⟨hq,hqW⟩
      · simp; omega
    | cons p tail =>
      obtain ⟨r,c⟩ := p
      have hsome : (ordinary q (some k)).next = some r := by simp [hnext,ht]
      have hmem : (r,c)∈ps := List.mem_of_mem_drop (by rw [ht]; simp)
      obtain ⟨hpos,hseen,hver⟩ := trace_pair tree tree.eval hmem
      have hrW := hroot r hseen
      have hv : (ordinary r none).verdict=c := (hs r hpos none).1.trans hver
      have hbranch := target_answer tree T closed hmem
      have hk : k<ps.length := by
        by_contra! hn
        simp [List.drop_eq_nil_of_le hn] at ht
      have hsdrop : ps[k] :: ps.drop (k+1) = (r,c) :: tail := (List.drop_eq_getElem_cons hk).symm.trans ht
      have helem : ps[k]=(r,c) := (List.cons.inj hsdrop).1
      have htake : ps.take (k+1)=ps.take k++[(r,c)] := by rw [List.take_succ_eq_append_getElem hk,helem]
      have htail : ps.drop (k+1)=tail := (List.cons.inj hsdrop).2
      have hb' : Invariant T H (b.update (r,c)) (ps.take (k+1)) := by
        rw [htake]
        exact update_inv b T H (ps.take k) r c hb hrW hbranch
      let z := drive ordinary f (k+1) (b.update (r,c))
      obtain ⟨hz,hfold,hvalid,hcalls,hcost⟩ := ih (k+1) (b.update (r,c)) (by omega) hb'
      change z.calls.length ≤ 2*f at hcost
      have he : drive ordinary (f+1) k b = ⟨z.bound,(r,c)::z.confirmed,q::r::z.calls⟩ := by
        simp [drive,z,q,hsome,hv]
      rw [he]
      refine ⟨?_,?_,hvalid,?_,?_⟩
      · change (r,c)::z.confirmed = _
        rw [show z.confirmed = ps.drop (k+1) from hz,htail]
      · simpa [z] using hfold
      · intro t hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hm
        · exact ⟨hq,hqW⟩
        · exact ⟨hpos,hrW.mono (by omega)⟩
        · exact hcalls _ hm
      · simp; omega
theorem exactEndpoint (ordinary : Ordinary) (tree : Tree) (D₀ H : ℕ)
    (hs : Sound ordinary tree) (hh : tree.height≤D₀) (hroot : ∀ r ∈ roots tree, Height H r)
    (T : ℝ) (hT : 0<T) (closed : ∀ t : ℝ, 0<t → (tree.evalReal t=true ↔ t≤T)) :
    let out := search ordinary D₀
    (out.bound.lo : ℝ)=T ∧ out.confirmed=(tree.run tree.eval).probes ∧
    out.bound=(out.confirmed.foldl Bracket.update .initial) ∧ out.bound.Sized H ∧
    (∀ q ∈ out.calls, 0<q ∧ Height (2*H+2) q) ∧ out.calls.length≤2*D₀ := by
  let out := search ordinary D₀
  let ps := (tree.run tree.eval).probes
  have hb : Invariant T H Bracket.initial (ps.take 0) := by
    refine ⟨?_,?_,?_⟩
    · refine ⟨by simp [Bracket.initial],by simpa [Bracket.initial] using hT.le,by simp [Bracket.initial]⟩
    · simp [Bracket.Covers]
    · refine ⟨?_,by simp [Bracket.initial]⟩
      simp [Bracket.initial,Height, Nat.one_le_pow]
  have hc : ps.length ≤ 0+D₀ := by
    have hl := pathBound tree tree.eval
    simpa using hl.1.trans (hl.2.trans hh)
  obtain ⟨ht,hfold,hend,hcalls,hcount⟩ := drive_correct ordinary tree hs H hroot T closed D₀ 0 .initial hc hb
  obtain ⟨r,_,hrT,hr,_⟩ := V5Parametric.exactEndpoint tree T hT closed
  have hrlo : r≤out.bound.lo := hend.covers r true hr
  have hTlo : T≤(out.bound.lo : ℝ) := by
    rw [← hrT]
    exact_mod_cast hrlo
  exact ⟨hend.valid.2.1.antisymm hTlo,by simpa [search] using ht,hfold,hend.sized,hcalls,hcount⟩

theorem quadraticCost (out : Outcome) (D₀ admin : ℕ) (hD : 1≤D₀) (hc : out.calls.length≤2*D₀) :
    out.cost D₀ admin ≤ (2+3*admin)*D₀^2 := by
  have hsq : D₀ ≤ D₀^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right D₀ hD
  have hc' : out.calls.length+1 ≤ 3*(D₀^2) := by omega
  calc
    _ ≤ (2*D₀)*D₀ + (3*(D₀^2))*admin :=
      Nat.add_le_add (Nat.mul_le_mul_right D₀ hc) (Nat.mul_le_mul_right admin hc')
    _ = _ := by ring

theorem update_correct (b : Bracket) (T : ℝ) (H : ℕ) (r : ℚ) (c : Bool)
    (hb : b.Valid T) (hs : b.Sized H) (hr : Height H r) (hc : c=true ↔ (r:ℝ)≤T) :
    (b.update (r,c)).Valid T ∧ (b.update (r,c)).Sized H :=
  ⟨update_valid b T r c hb hc,update_sized b H r c hs hr⟩

theorem captured_root (ordinary : Ordinary) (tree : Tree) (H : ℕ)
    (hs : Sound ordinary tree) (hroot : ∀ r ∈ roots tree, Height H r)
    {q r : ℚ} {k : ℕ} (hq : 0<q) (hr : (ordinary q (some k)).next=some r) :
    0<r ∧ Height H r := by
  have h := (hs q hq (some k)).2
  rw [hr] at h
  change some r = rootAt tree (fun t => decide (t<q)) k at h
  cases he : ((tree.run (fun t => decide (t<q))).probes[k]?) with
  | none => simp [rootAt,he] at h
  | some p =>
    obtain ⟨t,c⟩ := p
    have hrt : r=t := by simpa [rootAt,he] using h
    have hm := List.mem_of_getElem? he
    obtain ⟨ht,ht',_⟩ := trace_pair tree (fun t => decide (t<q)) hm
    rw [hrt]
    exact ⟨ht,hroot t ht'⟩

end EF1FPO.V5ParametricBracket
