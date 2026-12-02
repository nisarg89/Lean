import BalancedFairDivision.Addendum.TwoAgentProtocol

/-! In the value-oracle model, item indices are words and real oracle answers
are atomic values supporting an exact comparison in one operation. We use
length-`m` bit vectors for requests and length-`m` owner vectors for output.
No computation *inside* the value oracle is included. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

/-- Membership of a single real item in a request, without enumerating any
intermediate Finset. The `inter` case does two side tests in the same scan. -/
def WindowQuery.test : WindowQuery → ℕ → Bool
  | .side q t s, g => decide (t ≤ g ∧ g < t + q) == s
  | .inter q t s, g =>
    (decide (t ≤ g ∧ g < t + q) == s) &&
    (decide (t+1 ≤ g ∧ g < t+1+q) == s)

theorem WindowQuery.test_spec {m : ℕ} (S : WindowQuery) (g : Fin m) :
    S.test g.val = true ↔ g ∈ S.items m := by
  cases S with
  | side q t s =>
    cases s <;> by_cases h : t ≤ g.val ∧ g.val < t + q <;>
      simp [WindowQuery.test, WindowQuery.items, windowSide, window, itemInterval, h]
  | inter q t s =>
    cases s <;> by_cases h : t ≤ g.val ∧ g.val < t + q <;>
      by_cases h' : t + 1 ≤ g.val ∧ g.val < t + 1 + q <;>
      simp [WindowQuery.test, WindowQuery.items, windowSide, window, itemInterval, h, h'] <;> omega

/-- Pure word computation with its count. `op` is one modeled primitive;
`bind` sequences instructions. Counters are semantic, not program data. -/
private abbrev Work (α : Type) := α × ℕ
private def op {α : Type} (x : α) : Work α := (x, 1)
private def seq {α β : Type} (a : Work α) (f : α → Work β) : Work β :=
  let b := f a.1
  (b.1, a.2 + b.2)

private def sideTest (q t g : ℕ) (s : Bool) : Work Bool :=
  seq (op (t+q)) fun e =>
  seq (op (decide (t ≤ g))) fun a =>
  seq (op (decide (g < e))) fun b =>
  seq (op (a && b)) fun c => op (c == s)

private def requestBit (S : WindowQuery) (g : ℕ) : Work Bool :=
  seq (op ()) fun _ => -- descriptor dispatch
  match S with
  | .side q t s => sideTest q t g s
  | .inter q t s =>
    seq (sideTest q t g s) fun a =>
    seq (op (t+1)) fun u =>
    seq (sideTest q u g s) fun b => op (a && b)

private theorem requestBit_value (S : WindowQuery) (g : ℕ) :
    (requestBit S g).1 = S.test g := by
  cases S <;> simp [requestBit, sideTest, seq, op, WindowQuery.test] <;> rfl

private theorem requestBit_cost (S : WindowQuery) (g : ℕ) : (requestBit S g).2 ≤ 13 := by
  cases S <;> simp [requestBit, sideTest, seq, op]

/-- Direct counter scan: test the remaining count, increment the index,
decrement the count, and emit one list cell. No index list, map, length
traversal or reversal is used by the runner. -/
private def scan {α : Type} (cell : ℕ → Work α) : ℕ → ℕ → Work (List α)
  | 0, _ => ([], 1)
  | n+1, g =>
    let x := cell g
    let xs := scan cell n (g+1)
    (x.1 :: xs.1, x.2 + xs.2 + 4)

private theorem scan_length {α : Type} (cell : ℕ → Work α) (n g : ℕ) :
    (scan cell n g).1.length = n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp [scan, ih]

private theorem scan_get {α : Type} (cell : ℕ → Work α) (n g i : ℕ) (h : i < n) :
    (scan cell n g).1[i]'(by rwa [scan_length]) = (cell (g+i)).1 := by
  induction n generalizing g i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [scan]
    | succ i =>
      have h' := ih (g+1) i (by omega)
      simpa [scan, Nat.add_right_comm, Nat.add_assoc] using h'

private theorem scan_cost {α : Type} (cell : ℕ → Work α) (c n g : ℕ)
    (h : ∀ i, (cell i).2 ≤ c) : (scan cell n g).2 ≤ (c+4)*n+1 := by
  induction n generalizing g with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan, Nat.mul_succ]
    have := ih (g+1)
    have := h g
    omega

def WindowQuery.encode (m : ℕ) (S : WindowQuery) : List Bool := (scan (requestBit S) m 0).1

/-- Decoding belongs to the oracle semantics, not to the protocol. -/
def decodeRequest (m : ℕ) (bits : List Bool) : Finset (Fin m) :=
  Finset.univ.filter fun g => bits[g.val]? = some true

theorem WindowQuery.decode_encode (m : ℕ) (S : WindowQuery) :
    decodeRequest m (S.encode m) = S.items m := by
  ext g
  have h : g.val < (S.encode m).length := by rw [WindowQuery.encode, scan_length]; exact g.isLt
  simp only [decodeRequest, Finset.mem_filter, Finset.mem_univ, true_and,
    List.getElem?_eq_getElem h, Option.some.injEq]
  change (scan (requestBit S) m 0).1[g.val]'(by rw [scan_length]; exact g.isLt) = true ↔ _
  rw [scan_get (requestBit S) m 0 g.val g.isLt, Nat.zero_add, requestBit_value, WindowQuery.test_spec]

/-- Output descriptors contain no allocation closure or bundle set. -/
inductive OwnerRule where
  | small
  | slide (q t : ℕ) (s : Bool)

private def ownerCell (R : OwnerRule) (g : ℕ) : Work (Fin 2) :=
  seq (op ()) fun _ => -- descriptor dispatch
  match R with
  | .small => op ⟨g % 2, Nat.mod_lt _ (by decide)⟩
  | .slide q t s => seq (sideTest q t g s) fun b => op (if b then 1 else 0)

def OwnerRule.encode (m : ℕ) (R : OwnerRule) : List (Fin 2) := (scan (ownerCell R) m 0).1

def encodeAllocation {m : ℕ} (A : Allocation 2 m) : List (Fin 2) := (List.finRange m).map A

private theorem owner_eq {m : ℕ} (R : OwnerRule) (A : Allocation 2 m)
    (h : ∀ g : Fin m, (ownerCell R g.val).1 = A g) : R.encode m = encodeAllocation A := by
  apply List.ext_getElem
  · simp [OwnerRule.encode, encodeAllocation, scan_length]
  · intro i hi hj
    have hi' : i < m := by simpa [OwnerRule.encode, scan_length] using hi
    simp only [OwnerRule.encode, encodeAllocation, List.getElem_map, List.getElem_finRange]
    rw [scan_get _ _ _ _ hi', Nat.zero_add]
    exact h ⟨i, hi'⟩

theorem encode_small {m : ℕ} (h : m ≤ 2) :
    OwnerRule.small.encode m = encodeAllocation (injectiveAllocation h) := by
  apply owner_eq
  intro g
  apply Fin.ext
  change g.val % 2 = g.val
  exact Nat.mod_eq_of_lt (by omega)

theorem encode_slide (m q t : ℕ) (s : Bool) :
    (OwnerRule.slide q t s).encode m = encodeAllocation (windowAllocation m q t s) := by
  apply owner_eq
  intro g
  simp [ownerCell, sideTest, seq, op, windowAllocation, window, itemInterval] <;> rfl

abbrev BitOracle := Fin 2 → List Bool → ℝ

/-- Separate semantic counters for oracle calls and additional operations. -/
structure Execution (α : Type) where
  value : α
  calls : ℕ
  work : ℕ

namespace Execution

def pure {α : Type} (x : α) : Execution α := ⟨x, 0, 0⟩

def bind {α β : Type} (x : Execution α) (k : α → Execution β) : Execution β :=
  let y := k x.value
  ⟨y.value, x.calls + y.calls, x.work + y.work⟩

def lift {α : Type} (x : Work α) : Execution α := ⟨x.1, 0, x.2⟩

def step {α : Type} (x : α) : Execution α := lift (op x)

instance : Monad Execution where
  pure := pure
  bind := bind

@[simp] theorem bind_value {α β : Type} (a : Execution α) (f : α → Execution β) :
    (a >>= f).value = (f a.value).value := rfl
@[simp] theorem bind_calls {α β : Type} (a : Execution α) (f : α → Execution β) :
    (a >>= f).calls = a.calls + (f a.value).calls := rfl
@[simp] theorem bind_work {α β : Type} (a : Execution α) (f : α → Execution β) :
    (a >>= f).work = a.work + (f a.value).work := rfl
@[simp] theorem pure_value {α : Type} (a : α) : (Pure.pure (f := Execution) a).value = a := rfl
@[simp] theorem pure_calls {α : Type} (a : α) : (Pure.pure (f := Execution) a).calls = 0 := rfl
@[simp] theorem pure_work {α : Type} (a : α) : (Pure.pure (f := Execution) a).work = 0 := rfl

end Execution

open Execution (step lift)

private noncomputable def query (m : ℕ) (oracle : BitOracle) (i : Fin 2) (S : WindowQuery) :
    Execution ℝ :=
  let bits := scan (requestBit S) m 0
  -- The two word operations here are dispatch and storing the response.
  ⟨oracle i bits.1, 1, bits.2 + 1 + 1⟩

private def oracleOf {m : ℕ} (v : TwoValuation m) : BitOracle :=
  fun i bits => v i (decodeRequest m bits)

private theorem query_value {m : ℕ} (v : TwoValuation m) (i : Fin 2) (S : WindowQuery) :
    (query m (oracleOf v) i S).value = v i (S.items m) :=
  congrArg (v i) (WindowQuery.decode_encode m S)

@[simp] private theorem query_calls (m : ℕ) (o : BitOracle) (i : Fin 2) (S : WindowQuery) :
    (query m o i S).calls = 1 := rfl

private theorem query_cost (m : ℕ) (oracle : BitOracle) (i : Fin 2) (S : WindowQuery) :
    (query m oracle i S).work ≤ 17*m+3 := by
  have h := scan_cost (requestBit S) 13 m 0 (requestBit_cost S)
  change (scan (requestBit S) m 0).2 + 1 + 1 ≤ _
  omega

/-- A side request tests just one interval at each item. -/
private theorem query_side_cost (m : ℕ) (oracle : BitOracle) (i : Fin 2)
    (q t : ℕ) (s : Bool) : (query m oracle i (.side q t s)).work ≤ 10*m+3 := by
  have h := scan_cost (requestBit (.side q t s)) 6 m 0 (by
    intro g
    simp [requestBit, sideTest, seq, op])
  change (scan (requestBit (.side q t s)) m 0).2 + 1 + 1 ≤ _
  omega

/-- The loop tests for zero, halves the word and increments a counter.
The returned bit length is computed by the loop, not obtained for free. -/
private def halving (n : ℕ) : Work ℕ :=
  if n = 0 then (0, 1) else
    let r := halving (n / 2)
    (r.1 + 1, r.2 + 1 + 1 + 1)
termination_by n
decreasing_by omega

private theorem halving_spec (n : ℕ) : halving n = (n.size, 3*n.size+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [halving]
    by_cases h : n = 0
    · simp [h]
    · rw [ite_eq_right h, ih (n/2) (by omega)]
      have hs : n.size = (n/2).size + 1 := by
        have he := Nat.bit_bodd_div2 n
        conv_lhs => rw [← he]
        rw [Nat.size_bit (by rwa [he])]
        rfl
      rw [hs]
      congr 1 <;> omega

private noncomputable def costSearch (m : ℕ) (oracle : BitOracle) (q : ℕ) (s : Bool) :
    ℕ → ℕ → ℕ → Execution (ℕ × ℕ)
  | 0, l, u => step (l,u) -- fuel test
  | k+1, l, u => do
    let _ ← step () -- fuel test
    let j ← step (l+1)
    let stop ← step (decide (u ≤ j))
    let _ ← step () -- stop branch
    if stop then pure (l,u) else do
      let sum ← step (l+u)
      let mid ← step (sum/2)
      let ns ← step (!s)
      let a ← query m oracle 0 (.side q mid s)
      let b ← query m oracle 0 (.side q mid ns)
      let left ← step (decide (b < a))
      let _ ← step () -- comparison branch
      let _ ← step () -- update fuel
      if left then costSearch m oracle q s k l mid else costSearch m oracle q s k mid u

private noncomputable def costChoose (m : ℕ) (oracle : BitOracle) (q t : ℕ) :
    Execution (List (Fin 2)) := do
  let a ← query m oracle 1 (.side q t true)
  let b ← query m oracle 1 (.side q t false)
  let s ← step (decide (b ≤ a))
  lift (scan (ownerCell (.slide q t s)) m 0)

private noncomputable def costAfter (m : ℕ) (oracle : BitOracle) (q : ℕ) (s : Bool)
    (p : ℕ × ℕ) : Execution (List (Fin 2)) := do
  let ns ← step (!s)
  let x ← query m oracle 0 (.inter q p.1 s)
  let y ← query m oracle 0 (.inter q p.1 ns)
  let left ← step (decide (y ≤ x))
  let t ← step (if left then p.1 else p.2)
  costChoose m oracle q t

/-- Run with actual encoded requests and direct owner generation. -/
noncomputable def twoAgentEncoded (m : ℕ) (oracle : BitOracle) : Execution (List (Fin 2)) := do
  let small ← step (decide (m ≤ 2))
  let _ ← step () -- small-instance branch
  if small then lift (scan (ownerCell .small) m 0) else do
    let n ← step (m+1)
    let q ← step (n/2)
    let a ← query m oracle 0 (.side q 0 true)
    let b ← query m oracle 0 (.side q 0 false)
    let tie ← step (decide (a = b))
    let _ ← step () -- tie branch
    if tie then costChoose m oracle q 0 else do
      let s ← step (decide (a ≤ b))
      let k ← lift (halving q)
      let p ← costSearch m oracle q s k 0 q
      costAfter m oracle q s p

private def forget {α : Type} (e : Execution α) : α × ℕ := (e.value, e.calls)

private theorem costSearch_eq {m : ℕ} (v : TwoValuation m) (q : ℕ) (s : Bool) (k l u : ℕ) :
    forget (costSearch m (oracleOf v) q s k l u) = (search q s k l u).run v := by
  induction k generalizing l u with
  | zero => simp [costSearch, forget, search, ValueProgram.run, step, lift, op]
  | succ k ih =>
    by_cases h : u ≤ l+1
    · simp [costSearch, forget, search, h, step, lift, op, ValueProgram.run]
    · let mid := (l+u)/2
      by_cases hb : v 0 ((WindowQuery.side q mid (!s)).items m) <
          v 0 ((WindowQuery.side q mid s).items m)
      · have hv := congrArg Prod.fst (ih l mid)
        have hc := congrArg Prod.snd (ih l mid)
        simp [forget] at hv hc
        simp [costSearch, forget, search, h, step, lift, op, run_askPair, query_value,
          mid, hb, hv, hc]
        simp [mid] at hb hv hc
        simpa only [← Nat.add_assoc, show 1+1 = 2 by decide] using
          Nat.add_comm 2 ((search q s k l ((l+u)/2)).run v).2
      · have hv := congrArg Prod.fst (ih mid u)
        have hc := congrArg Prod.snd (ih mid u)
        simp [forget] at hv hc
        simp [costSearch, forget, search, h, step, lift, op, run_askPair, query_value,
          mid, hb, hv, hc]
        simp [mid] at hb hv hc
        simpa only [← Nat.add_assoc, show 1+1 = 2 by decide] using
          Nat.add_comm 2 ((search q s k ((l+u)/2) u).run v).2

private theorem costChoose_eq {m : ℕ} (v : TwoValuation m) (q t : ℕ) :
    forget (costChoose m (oracleOf v) q t) =
      (encodeAllocation ((chooseSide m q t).run v).1, ((chooseSide m q t).run v).2) := by
  simp [costChoose, forget, step, lift, op, chooseSide, run_askPair, ValueProgram.run, query_value]
  exact encode_slide m q t _

private theorem costAfter_eq {m : ℕ} (v : TwoValuation m) (q : ℕ) (s : Bool) (p : ℕ × ℕ) :
    forget (costAfter m (oracleOf v) q s p) =
      (encodeAllocation ((afterSearch m q s p).run v).1, ((afterSearch m q s p).run v).2) := by
  let t := if v 0 ((WindowQuery.inter q p.1 (!s)).items m) ≤
      v 0 ((WindowQuery.inter q p.1 s).items m) then p.1 else p.2
  have hv := congrArg Prod.fst (costChoose_eq v q t)
  have hc := congrArg Prod.snd (costChoose_eq v q t)
  change (costChoose m (oracleOf v) q t).value = _ at hv
  change (costChoose m (oracleOf v) q t).calls = _ at hc
  simp [costAfter, step, lift, op, forget, afterSearch, run_askPair, query_value]
  dsimp [t] at hv hc
  rw [hv, hc]
  exact ⟨rfl, by
    change 1 + (1 + ((chooseSide m q t).run v).2) = ((chooseSide m q t).run v).2 + 2
    rw [← Nat.add_assoc]
    exact Nat.add_comm 2 _⟩

private theorem ceil_eq (m : ℕ) : (m+1)/2 = upperSize 2 m := by
  unfold upperSize
  split <;> omega

private def addCalls {α : Type} (n : ℕ) (r : α × ℕ) : α × ℕ := (r.1, r.2+n)
private def encodeRun {m : ℕ} (r : Allocation 2 m × ℕ) : List (Fin 2) × ℕ :=
  (encodeAllocation r.1, r.2)

private def glue {α β : Type} (r : α × ℕ) (f : α → β × ℕ) : β × ℕ :=
  ((f r.1).1, r.2 + (f r.1).2)

private theorem forget_bind {α β : Type} (r : Execution α) (f : α → Execution β) :
    forget (r >>= f) = glue (forget r) (fun a => forget (f a)) := rfl

private theorem forget_step {α β : Type} (x : α) (f : α → Execution β) :
    forget (step x >>= f) = forget (f x) := by simp [forget, step, lift, op]

private theorem forget_lift {α β : Type} (x : Work α) (f : α → Execution β) :
    forget (lift x >>= f) = forget (f x.1) := by simp [forget, lift]

private theorem forget_query {m : ℕ} {α : Type} (v : TwoValuation m) (i : Fin 2)
    (S : WindowQuery) (f : ℝ → Execution α) :
    forget (query m (oracleOf v) i S >>= f) = addCalls 1 (forget (f (v i (S.items m)))) := by
  rw [forget_bind]
  simp only [glue, forget, addCalls, query_value, query_calls, Prod.mk.injEq]
  exact ⟨True.intro, Nat.add_comm _ _⟩

private theorem addCalls_twice {α : Type} (p : α × ℕ) :
    addCalls 1 (addCalls 1 p) = addCalls 2 p := by
  simp [addCalls, Nat.add_assoc]

private theorem glue_eq {m : ℕ} (v : TwoValuation m) (q : ℕ) (s : Bool)
    (r : Execution (ℕ × ℕ)) (p : (ℕ × ℕ) × ℕ) (h : forget r = p) :
    glue (forget r) (fun x => forget (costAfter m (oracleOf v) q s x)) =
      glue p (fun x => encodeRun ((afterSearch m q s x).run v)) := by
  rw [h]
  dsimp only [glue]
  rw [costAfter_eq]
  rfl

private theorem encoded_big_form {m : ℕ} (v : TwoValuation m) (hm : ¬ m ≤ 2)
    (q : ℕ) (hq : q = upperSize 2 m) :
    let a := v 0 ((WindowQuery.side q 0 true).items m)
    let b := v 0 ((WindowQuery.side q 0 false).items m)
    let s := decide (a ≤ b)
    forget (twoAgentEncoded m (oracleOf v)) = addCalls 2
      (if a = b then forget (costChoose m (oracleOf v) q 0) else
        glue (forget (costSearch m (oracleOf v) q s q.size 0 q))
          (fun x => forget (costAfter m (oracleOf v) q s x))) := by
  subst q
  dsimp only
  simp only [twoAgentEncoded, forget_step, hm, decide_false, Bool.false_eq_true, ite_false,
    ceil_eq, forget_query, addCalls_twice, decide_eq_true_eq]
  congr 1
  split
  · rfl
  · rw [forget_step, forget_lift, halving_spec, forget_bind]

private theorem protocol_big_form {m : ℕ} (v : TwoValuation m) (hm : ¬ m ≤ 2)
    (q : ℕ) (hq : q = upperSize 2 m) :
    let a := v 0 ((WindowQuery.side q 0 true).items m)
    let b := v 0 ((WindowQuery.side q 0 false).items m)
    let s := decide (a ≤ b)
    encodeRun ((twoAgentProtocol m).run v) = addCalls 2
      (if a = b then encodeRun ((chooseSide m q 0).run v) else
        glue ((search q s q.size 0 q).run v)
          (fun x => encodeRun ((afterSearch m q s x).run v))) := by
  subst q
  dsimp only
  simp only [twoAgentProtocol, dite_eq_right hm, run_askPair]
  split
  · rfl
  · rw [ValueProgram.run_bind]
    rfl

/-- Simulation includes both the owner vector and the count of all requests. -/
theorem twoAgentEncoded_eq {m : ℕ} (v : TwoValuation m) :
    ((twoAgentEncoded m (fun i bits => v i (decodeRequest m bits))).value,
      (twoAgentEncoded m (fun i bits => v i (decodeRequest m bits))).calls) =
      (encodeAllocation ((twoAgentProtocol m).run v).1, ((twoAgentProtocol m).run v).2) := by
  change forget (twoAgentEncoded m (oracleOf v)) = encodeRun ((twoAgentProtocol m).run v)
  by_cases hm : m ≤ 2
  · simp [twoAgentEncoded, twoAgentProtocol, hm, forget, encodeRun, step, lift, op,
      ValueProgram.run]
    exact encode_small hm
  · rw [encoded_big_form v hm _ rfl, protocol_big_form v hm _ rfl]
    congr 1
    split
    · exact costChoose_eq v _ _
    · exact glue_eq v _ _ _ _ (costSearch_eq v _ _ _ _ _)

private theorem scan_owner_cost (m : ℕ) (R : OwnerRule) :
    (scan (ownerCell R) m 0).2 ≤ 11*m+1 := by
  apply scan_cost (c := 7)
  intro g
  cases R <;> simp [ownerCell, sideTest, seq, op]

private theorem costChoose_bound (m : ℕ) (o : BitOracle) (q t : ℕ) :
    (costChoose m o q t).work ≤ 2*(10*m+3)+11*m+2 := by
  have ha := query_side_cost m o 1 q t true
  have hb := query_side_cost m o 1 q t false
  have hs := scan_owner_cost m (.slide q t (decide
    ((query m o 1 (.side q t false)).value ≤ (query m o 1 (.side q t true)).value)))
  simp only [costChoose, Execution.bind_work, Execution.bind_value, step, lift, op]
  omega

private theorem costAfter_bound (m : ℕ) (o : BitOracle) (q : ℕ) (s : Bool) (p : ℕ × ℕ) :
    (costAfter m o q s p).work ≤ 4*(17*m+3)+10*m+5 := by
  have ha := query_cost m o 0 (.inter q p.1 s)
  have hb := query_cost m o 0 (.inter q p.1 (!s))
  have ht := costChoose_bound m o q (if
    (query m o 0 (.inter q p.1 (!s))).value ≤ (query m o 0 (.inter q p.1 s)).value
    then p.1 else p.2)
  simp only [costAfter, Execution.bind_work, Execution.bind_value, step, lift, op, decide_eq_true_eq]
  omega

private theorem costSearch_bound (m : ℕ) (o : BitOracle) (q : ℕ) (s : Bool) (k l u : ℕ) :
    (costSearch m o q s k l u).work ≤ k * (34*m+16) + 4 := by
  induction k generalizing l u with
  | zero => simp [costSearch, step, lift, op]
  | succ k ih =>
    rw [Nat.succ_mul]
    by_cases h : u ≤ l+1
    · simp [costSearch, h, step, lift, op]
    · let t := (l+u)/2
      have ha := query_cost m o 0 (.side q t s)
      have hb := query_cost m o 0 (.side q t (!s))
      have hL := ih l t
      have hR := ih t u
      simp only [costSearch, h, decide_false, Bool.false_eq_true, ite_false,
        Execution.bind_work, Execution.bind_value, step, lift, op, decide_eq_true_eq]
      dsimp [t] at ha hb hL hR
      split <;> omega

/-- The polynomial is obtained by summing primitive counts, with request
construction and output scans each proved linear in their emitted length. -/
theorem twoAgentEncoded_work_log (m : ℕ) (o : BitOracle) :
    (twoAgentEncoded m o).work ≤ (upperSize 2 m).size * (34*m+19) + 112*m+35 := by
  let q := upperSize 2 m
  let a := (query m o 0 (.side q 0 true)).value
  let b := (query m o 0 (.side q 0 false)).value
  have ha := query_cost m o 0 (.side q 0 true)
  have hb := query_cost m o 0 (.side q 0 false)
  have hsmall := scan_owner_cost m .small
  have hchoose := costChoose_bound m o q 0
  let s := decide (a ≤ b)
  let r := costSearch m o q s q.size 0 q
  have hs : r.work ≤ q.size * (34*m+16) + 4 := costSearch_bound m o q s q.size 0 q
  have hf := costAfter_bound m o q s r.value
  by_cases hm : m ≤ 2
  · simp [twoAgentEncoded, hm, step, lift, op]
    omega
  · simp only [twoAgentEncoded, Execution.bind_work, Execution.bind_value, step, lift, op, hm, decide_false,
      Bool.false_eq_true, ite_false, ceil_eq, halving_spec]
    dsimp [r, s, q, a, b] at ha hb hs hf hchoose
    simp only [Nat.mul_add] at hs ⊢
    split
    · omega
    · simp only [Execution.bind_work, Execution.bind_value]
      omega

theorem twoAgentEncoded_work (m : ℕ) (o : BitOracle) :
    (twoAgentEncoded m o).work ≤ m*(34*m+19)+112*m+35 := by
  have hq : upperSize 2 m ≤ m := by unfold upperSize; split <;> omega
  have hk := (Nat.size_le_size hq).trans (Nat.size_le.mpr (Nat.lt_two_pow_self (n := m)))
  have hmul := Nat.mul_le_mul_right (34*m+19) hk
  have hw := twoAgentEncoded_work_log m o
  omega

theorem twoAgentProtocol_noQueries {m : ℕ} (v : TwoValuation m) (hm : m ≤ 2) :
    ((twoAgentProtocol m).run v).2 = 0 := by
  exact Nat.eq_zero_of_le_zero (by simpa [hm] using (twoAgentProtocol_spec v).2.2.2)

/-- The concrete encoded protocol meets the manuscript's fairness and cost guarantees. -/
theorem twoAgent_encoded {m : ℕ} (v : TwoValuation m) :
    let e := twoAgentEncoded m (fun i bits => v i (decodeRequest m bits))
    ∃ A : Allocation 2 m, e.value = encodeAllocation A ∧
      IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A ∧
      e.calls ≤ (if m ≤ 2 then 0 else 2 * (upperSize 2 m).size + 6) ∧
      e.work ≤ m*(34*m+19)+112*m+35 := by
  obtain ⟨hb, hi, hf, hq⟩ := twoAgentProtocol_spec v
  have he := twoAgentEncoded_eq v
  refine ⟨_, congrArg Prod.fst he, hb, hi, hf, ?_, twoAgentEncoded_work _ _⟩
  have hc := congrArg Prod.snd he
  simp only [Prod.snd] at hc
  rw [hc]
  exact hq

end FairDivision.BF.Addendum
