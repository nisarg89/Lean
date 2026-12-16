import SantaClaus.Algorithm.EstimateWords
import SantaClaus.Algorithm.CoinLoop

/-! Derandomization of the deeper coins. The changing table contains only
the initial means and the two constants zero and one. The remaining number
of keys is a unary counter in the protected loop. -/
noncomputable section
namespace SantaClaus.Estimate
open ExchangeTree ExchangeTree.Writer ExchangeTree.PathSplit ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {s : ExchangeInput}

def mean (U : History s → ExchangeTree.Flow s) : Coins s :=
  fun u i => transition U u i / 4

def put (q : Coins s) (w : CoinKey s) (t : ℚ) : Coins s :=
  fun u j => if u = w.1.1 ∧ j = w.2 then t else q u j

variable (U : History s → ExchangeTree.Flow s) (A : Parts s) (y : Agent s → ℚ)

def low (q : Coins s) (w : CoinKey s) : Prop :=
  q w.1.1 w.2 = 0 ∨ score U A y (put q w 0) ≤ score U A y (put q w 1)

def fixKey (q : Coins s) (w : CoinKey s) : Coins s :=
  if low U A y q w then put q w 0 else put q w 1

def fixList : List (CoinKey s) → Coins s
  | [] => mean U
  | w :: ws => fixKey U A y (fixList ws) w

def fixed : Coins s := fixList U A y (coinKeys s)

theorem mean_real : realCoins (mean U) = meanSchedule U := by
  funext u i
  simp [realCoins,mean,meanSchedule]

theorem put_real (q : Coins s) (w : CoinKey s) (t : ℚ) :
    realCoins (put q w t) = vary (realCoins q) w.1.1 w.2 (t : ℝ) := by
  funext u i
  simp [realCoins,put,vary,apply_ite Rat.cast]

theorem fixKey_real (q : Coins s) (w : CoinKey s) :
    realCoins (fixKey U A y q w) =
      fixCoin U A (fun i => (y i : ℝ)) (realCoins q) w.1.1 w.2 := by
  have he : low U A y q w ↔ realCoins q w.1.1 w.2 = 0 ∨
      selectionMark U A (fun i => (y i : ℝ)) (vary (realCoins q) w.1.1 w.2 0) ≤
      selectionMark U A (fun i => (y i : ℝ)) (vary (realCoins q) w.1.1 w.2 1) := by
    unfold low
    rw [← Rat.cast_le (K := ℝ),score_real,score_real,put_real,put_real,Rat.cast_zero,Rat.cast_one]
    simp [realCoins]
  unfold fixKey fixCoin
  split
  · next h => rw [ite_eq_left (he.mp h),put_real,Rat.cast_zero]
  · next h => rw [ite_eq_right (mt he.mpr h),put_real,Rat.cast_one]

theorem fixList_real (ws : List (CoinKey s)) :
    realCoins (fixList U A y ws) = fixMany U A (fun i => (y i : ℝ)) ws := by
  induction ws with
  | nil => exact mean_real U
  | cons w l ih => rw [fixList,fixMany,fixKey_real,ih]

theorem fixed_real :
    realCoins (fixed U A y) = fixMany U A (fun i => (y i : ℝ)) (coinKeys s) := by
  exact fixList_real _ _ _ _

theorem fixList_entry (ws : List (CoinKey s)) (u : History s) (i : Agent s) :
    let t := fixList U A y ws u i
    t = 0 ∨ t = 1 ∨ t = mean U u i := by
  induction ws with
  | nil => exact .inr (.inr rfl)
  | cons w l ih =>
    simp only [fixList,fixKey]
    by_cases he : u = w.1.1 ∧ i = w.2
    · split <;> simp [put,he]
    · split <;> simpa only [put,ite_eq_right he] using ih

def remaining (s : ExchangeInput) (k : ℕ) := (coinKeys s).length - k

def stage (k : ℕ) := fixList U A y ((coinKeys s).drop (remaining s k))

def tapeWord (k : ℕ) := pack [List.replicate (remaining s k) true, coins (stage U A y k)]

def tapeCap (count n b : ℕ) :=
  let j := (ratBits 0).length + (ratBits 1).length + b
  pairSize (count*n) (PermutationLoop.rowBound count (PermutationLoop.rowBound n j))

theorem key_length (s : ExchangeInput) :
    (coinKeys s).length = Layout.count s.I.n s.h * s.I.n := by
  exact List.length_ofFn

theorem tape_bound (k : ℕ) : (tapeWord U A y k).length ≤
    tapeCap (Layout.count s.I.n s.h) s.I.n (coins (mean U)).length := by
  have hpair {a b : Word} {j l : ℕ} (ha : a.length ≤ j) (hb : b.length ≤ l) :
      (pack [a,b]).length ≤ pairSize j l := by
    simp [pairSize,pack,frame]
    omega
  unfold tapeWord tapeCap coins board
  apply hpair
  · rw [List.length_replicate,remaining,key_length]
    exact Nat.sub_le _ _
  apply PermutationLoop.tab_bound
  intro j
  apply PermutationLoop.tab_bound
  intro i
  let u := history s j
  have hm : (ratBits (mean U u i)).length ≤ (coins (mean U)).length :=
    (PermutationLoop.tab_entry (fun l => ratBits (mean U u l)) i).trans
      (PermutationLoop.tab_entry (fun b => vector (mean U (history s b))) j)
  change (ratBits (stage U A y k u i)).length ≤
    (ratBits 0).length + (ratBits 1).length + (coins (mean U)).length
  unfold stage
  rcases fixList_entry U A y ((coinKeys s).drop (remaining s k)) u i with he|he|he <;>
    rw [he] <;> omega

def nextKey (k : ℕ) (hk : 0 < remaining s k) : CoinKey s :=
  (coinKeys s)[remaining s k - 1]'(by unfold remaining at *; omega)

theorem stage_step (k : ℕ) (hk : 0 < remaining s k) :
    stage U A y (k+1) = fixKey U A y (stage U A y k) (nextKey k hk) := by
  have he : remaining s (k+1) = remaining s k - 1 := by unfold remaining; omega
  have hj : remaining s k - 1 < (coinKeys s).length := by unfold remaining at *; omega
  rw [stage,he,List.drop_eq_getElem_cons hj, Nat.sub_add_cancel hk, fixList]
  rfl

theorem stage_done (k : ℕ) (hk : ¬0 < remaining s k) :
    stage U A y (k+1) = stage U A y k := by
  have he : remaining s (k+1) = remaining s k := by unfold remaining at *; omega
  rw [stage,he,stage]

theorem key_step (k : ℕ) (hk : 0 < remaining s k) :
    (keyNumber s (nextKey k hk)).val = remaining s k - 1 := by
  have hj : remaining s k - 1 < (List.ofFn (keyNumber s).symm).length := by
    change remaining s k - 1 < (coinKeys s).length
    unfold remaining at *
    omega
  have he := List.getElem_ofFn (f := (keyNumber s).symm) hj
  unfold nextKey
  exact congrArg Fin.val ((congrArg (keyNumber s) he).trans (Equiv.apply_symm_apply _ _))

variable {α : Type} {e : α → Word} {d : α → ExchangeInput} {k : α → ℕ}
  {T : Tree} {L : Routes} {x : ∀ a, Agent (d a) → ℚ} {p : ∀ a, Coins (d a)}
  {w : ∀ a, CoinKey (d a)}

theorem unary (hk : N e k) : W e fun a => List.replicate (k a) true := by
  obtain ⟨r,hr,er⟩ := hk
  exact ⟨_,hr.mem_FP,fun a => by simp only [er]⟩

theorem same_node {u v : ∀ a, History (d a)} (hu : Node e d u) (hv : Node e d v) :
    P e fun a => u a = v a := by
  refine (hu.number.eq hv.number).congr fun a => ?_
  constructor
  · intro he
    let j : Layout.Node (d a) := ⟨u a,hu.depth a⟩
    let k : Layout.Node (d a) := ⟨v a,hv.depth a⟩
    have he' : j = k := (Layout.numbering (d a) (d a).h).injective
      (Fin.ext (by rw [Layout.numbering_val,Layout.numbering_val]; exact he))
    exact congrArg Subtype.val he'
  · intro h
    rw [h]

theorem cap_read {m n b : α → ℕ} (hm : N e m) (hn : N e n) (hb : N e b) :
    N e fun a => tapeCap (m a) (n a) (b a) := by
  have hr {x y : α → ℕ} (hx : N e x) (hy : N e y) :
      N e fun a => PermutationLoop.rowBound (x a) (y a) :=
    hx.mul (((N.const 2).mul hy).add (N.const 1))
  have hj := (N.const ((ratBits 0).length + (ratBits 1).length)).add hb
  exact (((N.const 2).mul (hm.mul hn)).add (N.const 1)).add
    (((N.const 2).mul (hr hm (hr hn hj))).add (N.const 1))

theorem mean_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a)) :
    W e fun a => coins (mean (T (d a))) := by
  refine coins_read hs hv ?_
  intro β t l hl u h i hi
  exact (h.transition (i := i) c hi).div (Q.const 4)

theorem mean_score_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hx : W e fun a => vector (x a)) :
    Q e fun a => score (T (d a)) (parts (L (d a))) (x a) (mean (T (d a))) := by
  exact score_read c hs hv hx (mean_read c hs hv)

theorem put_read (h : Node e d (fun a => (w a).1.1)) (hi : N e fun a => (w a).2.val)
    (hp : W e fun a => coins (p a)) (t : ℚ) :
    W e fun a => coins (put (p a) (w a) t) := by
  refine coins_read h.src h.valid ?_
  intro β b l hl u hu i hj
  have hn := same_node hu (h.pull l hl)
  have he : P b (fun z => i z = (w (l z)).2) :=
    (hj.eq (hi.pull l hl)).congr fun _ => Fin.ext_iff.symm
  exact (hn.and he).choose (Q.const t) (coin_get (i := i) (hp.pull l hl) hu hj)

theorem fixKey_read (c : Certificate T L) (h : Node e d (fun a => (w a).1.1))
    (hi : N e fun a => (w a).2.val)
    (hx : W e fun a => vector (x a)) (hp : W e fun a => coins (p a)) :
    W e fun a => coins (fixKey (T (d a)) (parts (L (d a))) (x a) (p a) (w a)) := by
  have hp₀ := put_read (w := w) h hi hp 0
  have hp₁ := put_read (w := w) h hi hp 1
  have hq := coin_get (i := fun a => (w a).2) hp h hi
  have hz : P e (fun a => p a (w a).1.1 (w a).2 = 0) :=
    ((hq.le (Q.const 0)).and ((Q.const 0).le hq)).congr fun _ => le_antisymm_iff.symm
  have hm : P e (fun a => low (T (d a)) (parts (L (d a))) (x a) (p a) (w a)) :=
    hz.or ((score_read c h.src h.valid hx hp₀).le (score_read c h.src h.valid hx hp₁))
  let r := fun a => low (T (d a)) (parts (L (d a))) (x a) (p a) (w a)
  apply word_cases hm
  · refine (hp₀.pull Subtype.val (W.self (fun a : {a // r a} => e a.1))).congr fun z => ?_
    rw [fixKey,ite_eq_left z.2]
  · refine (hp₁.pull Subtype.val (W.self (fun a : {a // ¬ r a} => e a.1))).congr fun z => ?_
    rw [fixKey,ite_eq_right z.2]

theorem key_read (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hk : N e fun a => (keyNumber (d a) (w a)).val) :
    Node e d (fun a => (w a).1.1) ∧ N e fun a => (w a).2.val := by
  have hb := splitProd
    (x := fun a => Layout.numbering (d a) (d a).h (w a).1)
    (y := fun a => (w a).2) hs.agents hk
  exact ⟨⟨hs,hv,fun a => (w a).1.2,hb.1.congr (fun _ => Layout.numbering_val _ _ _)⟩,hb.2⟩

theorem stage_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hx : W e fun a => vector (x a)) (hr : N e fun a => remaining (d a) (k a))
    (hp : W e fun a => coins (stage (T (d a)) (parts (L (d a))) (x a) (k a))) :
    W e fun a => coins (stage (T (d a)) (parts (L (d a))) (x a) (k a+1)) := by
  let r := fun a => 0 < remaining (d a) (k a)
  apply word_cases ((N.const 0).lt hr)
  · let B := {a // r a}
    let he := W.self (fun a : B => e a.1)
    let z := fun a : B => nextKey (k a.1) (s := d a.1) a.2
    have hj : N (fun a : B => e a.1) (fun a => (keyNumber (d a.1) (z a)).val) :=
      ((hr.pull Subtype.val he).sub (N.const 1)).congr fun a => (key_step _ a.2).symm
    obtain ⟨h,hi⟩ := key_read (w := z) (d := fun a : B => d a.1)
      (W.pull hs Subtype.val he) (fun _ => hv _) hj
    refine (fixKey_read (w := z) c h hi (hx.pull Subtype.val he) (hp.pull Subtype.val he)).congr
      fun a => ?_
    rw [stage_step _ _ _ _ a.2]
  · refine (hp.pull Subtype.val (W.self (fun a : {a // ¬ r a} => e a.1))).congr fun a => ?_
    rw [stage_done _ _ _ _ a.2]

theorem tape_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hx : W e fun a => vector (x a)) :
    W e fun a => tapeWord (T (d a)) (parts (L (d a))) (x a) (coinKeys (d a)).length := by
  let v := fun a k => tapeWord (T (d a)) (parts (L (d a))) (x a) k
  let enc := fun z : α × ℕ => pair (e z.1) (v z.1 z.2)
  have he : W enc (fun z => e z.1) := ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
  have hz : W enc (fun z => v z.1 z.2) := ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
  have hq := mean_read c hs hv
  have hn : N e (fun a => (coinKeys (d a)).length) :=
    (hs.count.mul hs.agents).congr (fun a => (key_length _).symm)
  have hc := cap_read hs.count hs.agents hq.length
  have hi : W e (fun a => v a 0) := (W.pair (unary hn) hq).congr fun a => by
    simp [v,tapeWord,stage,remaining,fixList]
  refine loop v hn hc hi ?_ (fun a j _ => tape_bound (T (d a)) (parts (L (d a))) (x a) j)
  have hr : N enc (fun z => remaining (d z.1) z.2) :=
    (get_first hz).length.congr fun _ => List.length_replicate
  have ht := stage_read (d := fun z : α × ℕ => d z.1) (k := Prod.snd) c
    (W.pull hs Prod.fst he) (fun _ => hv _) (hx.pull Prod.fst he) hr (get_second hz)
  have hr' : N enc (fun z => remaining (d z.1) (z.2+1)) :=
    (hr.sub (N.const 1)).congr fun _ => by unfold remaining; omega
  exact W.pair (unary hr') ht

theorem fixed_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hx : W e fun a => vector (x a)) :
    W e fun a => coins (fixed (T (d a)) (parts (L (d a))) (x a)) := by
  refine (get_second (tape_read c hs hv hx)).congr fun a => ?_
  simp [fixed,stage,remaining]

end SantaClaus.Estimate
