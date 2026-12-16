import SantaClaus.Algorithm.Threshold
import SantaClaus.Algorithm.TableMin
import SantaClaus.Algorithm.ForestWords

/-! Try all dyadic prices in the bit bounds and rank actual allocations.
The decoder maps even malformed replies to partial allocations, so a
failed normalization trial cannot defeat the guarantee of a good one. -/
noncomputable section
namespace SantaClaus.TrialWords
open ExchangeTree.Writer
open scoped Classical

def tests (I : Inst) := 2 * Capped.rounds (bits I)

def trial (I : Inst) (j : ℕ) := normalizedInstance I (trialPrice I j) (trialPrice_pos I j)

def recipient (n : ℕ) (w : Word) : Option (Fin n) :=
  let j := cappedNat w n
  if h : 0 < j then some ⟨j-1, by
    have hj : j ≤ n := min_le_right _ _
    omega⟩ else none

def read (I : Inst) (w : Word) : Alloc I :=
  fun g => recipient I.n (fieldAt w g.val)

theorem recipient_exact (n : ℕ) (w : Word) :
    (recipient n w).elim 0 (fun i => i.val+1) = cappedNat w n := by
  simp only [recipient]
  split <;> simp <;> omega

theorem read_exact (I : Inst) (a : Alloc I) : read I (out I a) = a := by
  funext g
  rw [read,out,fieldAt_tab]
  cases a g with
  | none =>
    simp only [Option.elim_none,recipient,cappedNat_bits (Nat.zero_le _)]
    simp
  | some i =>
    simp only [Option.elim_some,recipient,cappedNat_bits i.isLt]
    rw [dite_eq_left (Nat.zero_lt_succ _),Option.some.injEq,Fin.ext_iff]
    simp

variable {α : Type} {e : α → Word} {I : α → Inst} {w : α → Word}

theorem agents (he : W e fun a => encode (I a)) : N e fun a => (I a).n := by
  refine ((he.field (N.const 0)).decode (he.length.add (N.const 1))).congr fun a => ?_
  have h : fieldAt (encode (I a)) 0 = natBits (I a).n :=
    fieldAt_pack [_,_,_] 0 (by simp)
  rw [h]
  exact cappedNat_bits (Capped.dimensions _).2

theorem goods (he : W e fun a => encode (I a)) : N e fun a => (I a).m := by
  refine ((he.field (N.const 1)).decode (he.length.add (N.const 1))).congr fun a => ?_
  have h : fieldAt (encode (I a)) 1 = natBits (I a).m :=
    fieldAt_pack [_,_,_] 1 (by simp)
  rw [h]
  exact cappedNat_bits (Capped.dimensions _).1

theorem value (he : W e fun a => encode (I a)) {i : ∀ a, Fin (I a).n}
    {g : ∀ a, Fin (I a).m} (hi : N e fun a => (i a).val)
    (hg : N e fun a => (g a).val) : Q e fun a => (I a).v (i a) (g a) := by
  refine W.congr (((he.field (N.const 2)).field hi).field hg) fun a => ?_
  rw [encode,fieldAt_pack _ _ (by simp)]
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,fieldAt_tab]

theorem limit (he : W e fun a => encode (I a)) :
    N e fun a => Capped.rounds (bits (I a)) := by
  have h := he.length.add (N.const 1)
  exact h.mul ((h.mul h).add (N.const 2))

theorem count (he : W e fun a => encode (I a)) :
    N e fun a => tests (I a) := by
  exact (N.const 2).mul (limit he)

theorem normalized (he : W e fun a => encode (I a)) {j : α → ℕ} (hj : N e j) :
    W e fun a => encode (trial (I a) (j a)) := by
  let n := fun a => (I a).n
  let m := fun z : Index n => (I z.1).m
  let b := ask e n
  have ht := he.pull Sigma.fst (ask_outer e n)
  have hs := ht.pull Sigma.fst (ask_outer b m)
  have hq := (Estimate.two_power hj).div (Estimate.two_power (limit he))
  have hprice := (hq.pull Sigma.fst (ask_outer e n)).pull Sigma.fst (ask_outer b m)
  have hv := value hs (i := fun z => z.1.2) (g := fun z => z.2)
    ((ask_inner e n).pull Sigma.fst (ask_outer b m)) (ask_inner b m)
  have row := W.table (goods ht)
    (fun z g => ratBits ((I z.1).v z.2 g / trialPrice (I z.1) (j z.1))) (hv.div hprice)
  have tabular := W.table (agents he)
    (fun a i => tab fun g => ratBits ((I a).v i g / trialPrice (I a) (j a))) row
  exact ForestWords.append (ForestWords.framed (agents he).bits)
    ((goods he).bits.pair tabular)

theorem queries (he : W e fun a => encode (I a)) :
    W (ask e (fun a => tests (I a))) fun z => encode (trial (I z.1) z.2.val) := by
  let n := fun a => tests (I a)
  exact normalized (he.pull Sigma.fst (ask_outer e n)) (ask_inner e n)

theorem output (he : W e fun a => encode (I a)) (hw : W e w) :
    W e fun a => out (I a) (read (I a) (w a)) := by
  let m := fun a => (I a).m
  have outer := ask_outer e m
  have n := (agents he).pull Sigma.fst outer
  have o := ((hw.pull Sigma.fst outer).field (ask_inner e m)).decode n
  refine W.table (goods he) (fun a g => natBits
    ((read (I a) (w a) g).elim 0 fun i => i.val + 1)) ?_
  exact o.bits.congr fun z => congrArg natBits (recipient_exact _ _).symm

theorem utility (he : W e fun a => encode (I a)) (hw : W e w)
    {i : ∀ a, Fin (I a).n} (hi : N e fun a => (i a).val) :
    Q e fun a => util (I a) (read (I a) (w a)) (i a) := by
  let m := fun a => (I a).m
  have outer := ask_outer e m
  have inner := ask_inner e m
  have n := (agents he).pull Sigma.fst outer
  have o := ((hw.pull Sigma.fst outer).field inner).decode n
  have ho : P (ask e m) (fun z => read (I z.1) (w z.1) z.2 = some (i z.1)) := by
    refine (o.eq ((hi.pull Sigma.fst outer).add (N.const 1))).congr fun z => ?_
    rw [read,← recipient_exact]
    cases recipient (I z.1).n (fieldAt (w z.1) z.2.val) <;> simp [Fin.val_inj]
  have hv := value (he.pull Sigma.fst outer) (i := fun z => i z.1) (g := fun z => z.2)
    (hi.pull Sigma.fst outer) inner
  exact Q.sum (goods he) (fun a g => if read (I a) (w a) g = some (i a)
    then (I a).v (i a) g else 0) (ho.choose hv (Q.const 0))

theorem evaluate (he : W e fun a => encode (I a)) (hw : W e w) :
    Q e fun a => score (I a) (read (I a) (w a)) := by
  let n := fun a => (I a).n
  have h := ask_outer e n
  refine RoundCode.table_min (agents he) (fun a => util (I a) (read (I a) (w a)))
    (utility (he.pull Sigma.fst h) (hw.pull Sigma.fst h)
      (i := fun z => z.2) (ask_inner e n)) _ ?_ ?_
  · exact fun _ i => Finset.inf'_le _ (Finset.mem_univ i)
  · intro a
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
      ⟨⟨0,(I a).hn⟩,Finset.mem_univ _⟩ (util (I a) (read (I a) (w a)))
    exact ⟨i,hi⟩

theorem maximum {n : α → ℕ} (hn : N e n) (hpos : ∀ a, 0 < n a)
    (f : ∀ a, Fin (n a) → ℚ) (hf : Q (ask e n) fun z => f z.1 z.2) :
    ∃ j : ∀ a, Fin (n a), N e (fun a => (j a).val) ∧ ∀ a i, f a i ≤ f a (j a) := by
  let r := fun a : α => fun i : Fin (n a) => 0 - f a i
  let v := fun a => Finset.univ.inf'
    ⟨⟨0,hpos a⟩, Finset.mem_univ _⟩ (r a)
  have hmin (a) (i) : v a ≤ r a i := Finset.inf'_le _ (Finset.mem_univ i)
  have attained (a) : ∃ i, v a = r a i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
      ⟨⟨0,hpos a⟩,Finset.mem_univ _⟩ (r a)
    exact ⟨i,hi⟩
  have hr := (Q.const 0).sub hf
  have hv := RoundCode.table_min hn r hr v hmin attained
  let q := fun a i => r a i ≤ v a
  have first (a) : ∃ i, q a i ∧ ∀ j, q a j → i.val ≤ j.val := by
    obtain ⟨i,hi⟩ := attained a
    obtain ⟨j,hj,ho⟩ := Finset.exists_min_image (Finset.univ.filter (q a)) Fin.val
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.ge⟩⟩
    exact ⟨j,(Finset.mem_filter.mp hj).2,
      fun k hk => ho k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩
  choose j hj hl using first
  have hp := hr.le (hv.pull Sigma.fst (ask_outer e n))
  refine ⟨j,hn.first q hp j hj hl,fun a i => ?_⟩
  have h : r a (j a) ≤ r a i := (hj a).trans (hmin a i)
  simpa only [r,zero_sub,neg_le_neg_iff] using h

theorem pick (he : W e fun a => encode (I a))
    {reply : Index (fun a => tests (I a)) → Word}
    (hw : W (ask e (fun a => tests (I a))) reply)
    (G : α → ℚ) (hg : ∀ a, 0 < G a)
    (hvalid : ∀ z : Index (fun a => tests (I a)), 1 ≤ opt (trial (I z.1) z.2.val) →
      ∃ A, reply z = out (I z.1) A ∧ 1 / G z.1 ≤ score (trial (I z.1) z.2.val) A) :
    ∃ A : ∀ a, Alloc (I a), W e (fun a => out (I a) (A a)) ∧
      ∀ a, opt (I a) ≤ 2 * G a * score (I a) (A a) := by
  let n := fun a => tests (I a)
  let result (a) (j : Fin (n a)) := read (I a) (reply ⟨a,j⟩)
  have hp (a) : 0 < n a := by unfold n tests Capped.rounds; positivity
  have scores := evaluate (he.pull Sigma.fst (ask_outer e n)) hw
  obtain ⟨k,hk,hmax⟩ := maximum (count he) hp (fun a j => score (I a) (result a j)) scores
  have ht := hw.pull (fun a => ⟨a,k a⟩) (RoundCode.ask_code (n := n) id (W.self e) k hk)
  refine ⟨fun a => result a (k a),output he ht,fun a => ?_⟩
  let f (j : ℕ) := if h : j < n a then result a ⟨j,h⟩ else result a (k a)
  apply trial_selection (I a) (G a) (hg a) f
  · intro j hj
    unfold f
    rw [dite_eq_left (show j < n a from hj)]
    exact hmax a _
  · intro j hj
    dsimp only
    intro hopt
    obtain ⟨A,ha,hscore⟩ := hvalid ⟨a,⟨j,hj⟩⟩ hopt
    unfold f
    rw [dite_eq_left (show j < n a from hj)]
    unfold result
    rw [ha,read_exact]
    exact hscore

end SantaClaus.TrialWords
