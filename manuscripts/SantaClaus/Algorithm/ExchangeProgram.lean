import SantaClaus.Algorithm.Normalize
import Lax109476.LinearProgram

/-! Numerical layout of the exchange program. The root mass is the objective.
Root demands scale with that mass, so zero always works. A value of one
recovers the exchange constraints. Descendant budgets use local recurrences. -/
noncomputable section
namespace SantaClaus.ExchangeTree.Layout

open Lax109476.LinearProgram
open scoped Classical

def count (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => count n d * n + 1

theorem count_bound (n d : ℕ) (hn : 2 ≤ n) : count n d + 1 ≤ 2 * n^d := by
  induction d with
  | zero => simp [count]
  | succ d ih =>
    rw [count,pow_succ]
    nlinarith [Nat.mul_le_mul_right n ih]

abbrev Prefix (s : ExchangeInput) (d : ℕ) := {u : History s // u.length ≤ d}

variable (s : ExchangeInput)

def splitPrefix (d : ℕ) : Prefix s (d+1) ≃ Option (Prefix s d × Agent s) where
  toFun u := match u with
    | ⟨[],_⟩ => none
    | ⟨i :: v,h⟩ => some (⟨v,Nat.le_of_succ_le_succ h⟩,i)
  invFun a := match a with
    | none => ⟨[],Nat.zero_le _⟩
    | some (v,i) => ⟨i :: v.1,Nat.succ_le_succ v.2⟩
  left_inv := by rintro ⟨_ | ⟨i,v⟩,h⟩ <;> rfl
  right_inv := by rintro (_|⟨v,i⟩) <;> rfl

def numbering : (d : ℕ) → Prefix s d ≃ Fin (count s.I.n d)
  | 0 =>
    { toFun := fun _ => ⟨0,Nat.zero_lt_one⟩
      invFun := fun _ => ⟨[],le_rfl⟩
      left_inv := by
        rintro ⟨v,h⟩
        apply Subtype.ext
        exact (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)).symm
      right_inv := by
        intro i
        exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm }
  | d+1 => ((splitPrefix s d).trans (Equiv.optionCongr
      ((Equiv.prodCongr (numbering d) (Equiv.refl _)).trans finProdFinEquiv))).trans
        (finSuccEquiv _).symm

def number : History s → ℕ
  | [] => 0
  | i :: v => number v * s.I.n + i.val + 1

theorem numbering_val (d : ℕ) (u : Prefix s d) :
    (numbering s d u).val = number s u.1 := by
  induction d with
  | zero =>
    obtain ⟨v,hv⟩ := u
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
    subst v
    rfl
  | succ d ih =>
    obtain ⟨v,hv⟩ := u
    cases v with
    | nil => rfl
    | cons i v =>
      let w : Prefix s d := ⟨v,Nat.le_of_succ_le_succ hv⟩
      change (finProdFinEquiv (numbering s d w, i)).val + 1 =
        number s v * s.I.n + i.val + 1
      rw [finProdFinEquiv_apply_val,ih]
      simp [w,Nat.mul_comm,Nat.add_comm]

abbrev Node := Prefix s s.h

/-- The two scalars hold mass and total descendant mass. The other fields
hold empties and terminals, first and continuation arcs, and goods budgets. -/
abbrev Field := Fin 2 ⊕ (Fin 2 × Agent s) ⊕ (Fin 2 × (Agent s × Good s)) ⊕ Good s
abbrev Row := Fin 9 ⊕ (Fin 6 × Agent s) ⊕ (Fin 2 × (Agent s × Good s)) ⊕ (Fin 2 × Good s)

def width := 2 + (2*s.I.n + (2*(s.I.n*s.I.m) + s.I.m))
def height := 9 + (6*s.I.n + (2*(s.I.n*s.I.m) + 2*s.I.m))

def fieldIndex : Field s ≃ Fin (width s) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
      (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def rowIndex : Row s ≃ Fin (height s) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
      finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def rows := count s.I.n s.h * height s
def cols := count s.I.n s.h * width s

def column : Node s × Field s ≃ Fin (cols s) :=
  (Equiv.prodCongr (numbering s s.h) (fieldIndex s)).trans finProdFinEquiv

def row : Node s × Row s ≃ Fin (rows s) :=
  (Equiv.prodCongr (numbering s s.h) (rowIndex s)).trans finProdFinEquiv

abbrev Vec := Fin (cols s) → ℚ
abbrev Form := Vec s →ₗ[ℚ] ℚ

def lookup (u : History s) (j : Field s) : Form s :=
  if h : u.length ≤ s.h then LinearMap.proj (column s (⟨u,h⟩,j)) else 0

def mass (u : History s) := lookup s u (.inl 0)
def amount (u : History s) := lookup s u (.inl 1)
def empty (u : History s) (i : Agent s) := lookup s u (.inr (.inl (0,i)))
def stop (u : History s) (i : Agent s) := lookup s u (.inr (.inl (1,i)))
def first (u : History s) (i : Agent s) (g : Good s) :=
  lookup s u (.inr (.inr (.inl (0,i,g))))
def more (u : History s) (i : Agent s) (g : Good s) :=
  lookup s u (.inr (.inr (.inl (1,i,g))))
def cap (u : History s) (g : Good s) := lookup s u (.inr (.inr (.inr g)))

def read (x : Vec s) (u : History s) : Flow s where
  mass := mass s u x
  first i g := first s u i g x
  more i g := more s u i g x
  empty i := empty s u i x
  stop i := stop s u i x

theorem evaluate (a : Form s) (x : Vec s) :
    (∑ j, a (Pi.single j 1) * x j) = a x := by
  have he (j : Fin (cols s)) : a (Pi.single j 1) * x j = a (Pi.single j (x j)) := by
    have e : Pi.single j (x j) = (x j) • (Pi.single j (1 : ℚ) : Vec s) := by
      funext i
      by_cases hi : i = j <;> simp [hi]
    rw [e,map_smul,smul_eq_mul,mul_comm]
  simp_rw [he]
  rw [←map_sum,Finset.univ_sum_single]

def demand : ℚ := (((s.R.card + 1) / 2 : ℕ) : ℚ)
def load (u : History s) (g : Good s) := ∑ i, (first s u i g + more s u i g)
def starts (u : History s) (i : Agent s) := empty s u i + ∑ g, first s u i g
def arrival (u : History s) (i : Agent s) :=
  ∑ g, if s.M g = some i then load s u g else 0
def value (u : History s) := ∑ i, ∑ g, s.I.v i g • first s u i g

def scalar (u : History s) (k : Fin 9) : Form s :=
  match k.val with
  | 0 => if u = [] then mass s u else 0
  | 1 => if u = [] then (∑ i, starts s u i) - demand s • mass s u else 0
  | 2 => if u = [] then demand s • mass s u - (∑ i, starts s u i) else 0
  | 3 => if u = [] then (∑ i, stop s u i) - demand s • mass s u else 0
  | 4 => if u = [] then demand s • mass s u - (∑ i, stop s u i) else 0
  | 5 => if u = [] then 0 else (1/2 : ℚ) • mass s u - value s u
  | 6 => if u = [] then 0 else value s u - mass s u
  | 7 => (if u = [] then 0 else mass s u) + (∑ i, amount s (i :: u)) - amount s u
  | _ => amount s u - (s.I.n : ℚ) • mass s u

def agentRow (u : History s) (i : Agent s) (k : Fin 6) : Form s :=
  match k.val with
  | 0 => if u = [] ∧ i ∈ s.R then 0 else empty s u i
  | 1 => stop s u i + (∑ g, more s u i g) - (empty s u i + arrival s u i)
  | 2 => empty s u i + arrival s u i - (stop s u i + ∑ g, more s u i g)
  | 3 => if u = [] then starts s u i - mass s u else 0
  | 4 => stop s u i - mass s (i :: u)
  | _ => mass s (i :: u) - stop s u i

def pairRow (u : History s) (i : Agent s) (g : Good s) (k : Fin 2) : Form s :=
  if k = 0 then (if legal u i g then 0 else first s u i g)
  else if s.I.v i g < 1 / loss s then more s u i g else 0

def goodRow (u : History s) (g : Good s) (k : Fin 2) : Form s :=
  if k = 0 then load s u g + (∑ i, cap s (i :: u) g) - cap s u g
  else cap s u g - mass s u

def line (u : History s) : Row s → Form s
  | .inl k => scalar s u k
  | .inr (.inl (k,i)) => agentRow s u i k
  | .inr (.inr (.inl (k,i,g))) => pairRow s u i g k
  | .inr (.inr (.inr (k,g))) => goodRow s u g k

def upper : Row s → ℚ
  | .inl k => if k = 0 then 1 else 0
  | _ => 0

def program : Lax109476.LinearProgram.Program ℚ (rows s) (cols s) where
  A r j := let q := (row s).symm r; line s q.1.1 q.2 (Pi.single j 1)
  b r := upper s ((row s).symm r).2
  c j := mass s [] (Pi.single j 1)

theorem objective (x : Vec s) : primalValue (program s) x = mass s [] x := by
  exact evaluate s (mass s []) x

theorem constraints (x : Vec s) : PrimalFeasible (program s) x ↔
    (∀ j, 0 ≤ x j) ∧ ∀ u : History s, u.length ≤ s.h → ∀ k, line s u k x ≤ upper s k := by
  unfold PrimalFeasible
  apply and_congr_right
  intro _
  have e (q : Node s × Row s) : rowValue (program s) x (row s q) = line s q.1.1 q.2 x := by
    simp only [rowValue,program,Equiv.symm_apply_apply]
    exact evaluate s _ x
  rw [(row s).surjective.forall]
  simp only [e,show ∀ q, (program s).b (row s q) = upper s q.2 from
    fun q => by simp only [program, Equiv.symm_apply_apply]]
  exact ⟨fun h u hu k => h (⟨u,hu⟩,k), fun h q => h _ q.1.2 q.2⟩

theorem lookup_nonneg {x : Vec s} (hx : ∀ j, 0 ≤ x j) (u : History s) (j : Field s) :
    0 ≤ lookup s u j x := by
  unfold lookup
  split
  · exact hx _
  · exact le_rfl

theorem lookup_past (x : Vec s) (u : History s) (hu : s.h < u.length) (j : Field s) :
    lookup s u j x = 0 := by
  simp [lookup, Nat.not_le.mpr hu]

theorem load_eval (x : Vec s) (u : History s) (g : Good s) :
    load s u g x = (read s x u).load g := by
  simp [load,LinearMap.sum_apply,Flow.load,read]

theorem starts_eval (x : Vec s) (u : History s) (i : Agent s) :
    starts s u i x = (read s x u).starts i := by
  simp [starts,LinearMap.sum_apply,Flow.starts,read]

theorem arrival_eval (x : Vec s) (u : History s) (i : Agent s) :
    arrival s u i x = (read s x u).arrival i := by
  simp only [arrival,LinearMap.sum_apply,Flow.arrival]
  refine Finset.sum_congr rfl ?_
  intro g _
  split <;> simp [load_eval]

theorem value_eval (x : Vec s) (u : History s) :
    value s u x = (read s x u).value := by
  simp [value,LinearMap.sum_apply,Flow.value,read]


theorem scalar_iff (x : Vec s) (u : History s) :
    (∀ k, line s u (.inl k) x ≤ upper s (.inl k)) ↔
    (u = [] → (read s x u).mass ≤ 1 ∧
      (∑ i, (read s x u).starts i) = demand s * (read s x u).mass ∧
      (∑ i, (read s x u).stop i) = demand s * (read s x u).mass) ∧
    (u ≠ [] → (read s x u).mass / 2 ≤ (read s x u).value ∧
      (read s x u).value ≤ (read s x u).mass) ∧
    (if u = [] then 0 else (read s x u).mass) + (∑ i, amount s (i :: u) x) ≤ amount s u x ∧
    amount s u x ≤ s.I.n * (read s x u).mass := by
  by_cases h : u = []
  · subst u
    simp [Fin.forall_fin_succ,line,scalar,upper,LinearMap.sum_apply,starts_eval,read]
    simp only [le_antisymm_iff,and_assoc]
  · simp [Fin.forall_fin_succ,line,scalar,upper,h,LinearMap.sum_apply,value_eval,
      read,div_eq_mul_inv,mul_comm,and_assoc]

theorem agent_iff (x : Vec s) (u : History s) (i : Agent s) :
    (∀ k, line s u (.inr (.inl (k,i))) x ≤ upper s (.inr (.inl (k,i)))) ↔
    (¬(u = [] ∧ i ∈ s.R) → (read s x u).empty i ≤ 0) ∧
    (read s x u).stop i + ∑ g, (read s x u).more i g =
      (read s x u).empty i + (read s x u).arrival i ∧
    (u = [] → (read s x u).starts i ≤ (read s x u).mass) ∧
    (read s x u).stop i = (read s x (i :: u)).mass := by
  by_cases h : u = []
  · subst u
    by_cases hi : i ∈ s.R <;>
      simp [Fin.forall_fin_succ,line,agentRow,upper,hi,LinearMap.sum_apply,
        starts_eval,arrival_eval,read] <;> simp only [le_antisymm_iff,and_assoc,implies_true]
  · simp [Fin.forall_fin_succ,line,agentRow,upper,h,LinearMap.sum_apply,
      arrival_eval,read]
    simp only [le_antisymm_iff,and_assoc,implies_true]

theorem pair_iff (x : Vec s) (u : History s) (i : Agent s) (g : Good s) :
    (∀ k, line s u (.inr (.inr (.inl (k,i,g)))) x ≤ upper s (.inr (.inr (.inl (k,i,g))))) ↔
    (¬legal u i g → (read s x u).first i g ≤ 0) ∧
    (s.I.v i g < 1 / loss s → (read s x u).more i g ≤ 0) := by
  by_cases h : legal u i g <;> by_cases hb : s.I.v i g < 1 / loss s <;>
    simp [Fin.forall_fin_succ,line,pairRow,upper,h,hb,read,-one_div]

theorem goods_iff (x : Vec s) (u : History s) (g : Good s) :
    (∀ k, line s u (.inr (.inr (.inr (k,g)))) x ≤ upper s (.inr (.inr (.inr (k,g))))) ↔
    (read s x u).load g + (∑ i, cap s (i :: u) g x) ≤ cap s u g x ∧
    cap s u g x ≤ (read s x u).mass := by
  simp [Fin.forall_fin_succ,line,goodRow,upper,LinearMap.sum_apply,load_eval,read]

theorem recur_le (f b : History s → ℚ)
    (step : ∀ u : History s, u.length ≤ s.h → f u + (∑ i, b (i :: u)) ≤ b u)
    (past : ∀ u : History s, s.h < u.length → b u = 0)
    (u : History s) (d : ℕ) (hd : u.length + d = s.h) :
    subtree f u d ≤ b u := by
  induction d generalizing u with
  | zero =>
    have hz (i : Agent s) := past (i :: u) (by simp; omega)
    simpa only [subtree,hz,Finset.sum_const_zero,add_zero] using step u (by omega)
  | succ d ih =>
    rw [subtree]
    refine (add_le_add le_rfl (Finset.sum_le_sum ?_)).trans (step u (by omega))
    intro i _
    exact ih (i :: u) (by simp; omega)

theorem sound {x : Vec s} (h : PrimalFeasible (program s) x) (one : mass s [] x = 1) :
    Feasible (read s x) := by
  obtain ⟨hx,hr⟩ := (constraints s x).mp h
  have sc (u : History s) (hu : u.length ≤ s.h) :=
    (scalar_iff s x u).mp fun k => hr u hu (.inl k)
  have ag (u : History s) (hu : u.length ≤ s.h) (i : Agent s) :=
    (agent_iff s x u i).mp fun k => hr u hu (.inr (.inl (k,i)))
  have pr (u : History s) (hu : u.length ≤ s.h) (i : Agent s) (g : Good s) :=
    (pair_iff s x u i g).mp fun k => hr u hu (.inr (.inr (.inl (k,i,g))))
  have gd (u : History s) (hu : u.length ≤ s.h) (g : Good s) :=
    (goods_iff s x u g).mp fun k => hr u hu (.inr (.inr (.inr (k,g))))
  change (read s x []).mass = 1 at one
  refine ⟨one,?_,?_,?_,?_⟩
  · intro u hu
    refine ⟨lookup_nonneg s hx _ (.inl 0),?_,?_,?_,fun i =>
      lookup_nonneg s hx u (.inr (.inl (1,i))),fun i => (ag u hu i).2.1,?_,
      (sc u hu).2.1,?_⟩
    · intro i g
      have hn := lookup_nonneg s hx u (.inr (.inr (.inl (0,i,g))))
      exact ⟨hn,fun ho => ((pr u hu i g).1 ho).antisymm hn⟩
    · intro i g
      have hn := lookup_nonneg s hx u (.inr (.inr (.inl (1,i,g))))
      exact ⟨hn,fun ho => ((pr u hu i g).2 ho).antisymm hn⟩
    · intro i
      have hn := lookup_nonneg s hx u (.inr (.inl (0,i)))
      exact ⟨hn,fun ho => ((ag u hu i).1 ho).antisymm hn⟩
    · rintro rfl
      refine ⟨fun i => ((ag [] hu i).2.2.1 rfl).trans one.le,?_⟩
      simpa only [one,mul_one,demand] using ((sc [] hu).1 rfl).2
    · intro e i
      rw [(ag u hu i).2.2.2]
      exact lookup_past s x (i :: u) (by simp [e]) (.inl 0)
  · intro u hu i
    exact (ag u hu.le i).2.2.2.symm
  · intro u hu g
    refine le_trans ?_ (gd u hu g).2
    exact recur_le s _ (fun v => cap s v g x) (fun v hv => (gd v hv g).1)
      (fun v hv => lookup_past s x v hv (.inr (.inr (.inr g)))) u _ (by omega)
  · intro u hu
    refine le_trans ?_ (sc u hu).2.2.2
    exact recur_le s _ (fun v => amount s v x) (fun v hv => (sc v hv).2.2.1)
      (fun v hv => lookup_past s x v hv (.inl 1)) u _ (by omega)

theorem zero : PrimalFeasible (program s) 0 := by
  rw [constraints]
  refine ⟨fun _ => le_rfl,?_⟩
  intro u _ k
  rw [map_zero]
  cases k with
  | inl k => simp only [upper]; split <;> norm_num
  | inr _ => exact le_rfl

theorem bounded {x : Vec s} (h : PrimalFeasible (program s) x) :
    primalValue (program s) x ≤ 1 := by
  rw [objective]
  exact ((constraints s x).mp h).2 [] (Nat.zero_le _) (.inl 0)

def budget (f : History s → ℚ) (u : History s) :=
  if u.length ≤ s.h then subtree f u (s.h - u.length) else 0

theorem budget_eq (f : History s → ℚ) (u : History s) (hu : u.length ≤ s.h) :
    f u + (∑ i, budget s f (i :: u)) = budget s f u := by
  rcases hu.eq_or_lt with h|h
  · simp [budget,h,subtree]
  · have h₁ : s.h - u.length = (s.h - (u.length+1)) + 1 := by omega
    simp only [budget,List.length_cons,ite_eq_left hu,ite_eq_left (Nat.succ_le_of_lt h),h₁,subtree]

theorem budget_nonneg (f : History s → ℚ)
    (hf : ∀ v : History s, v.length ≤ s.h → 0 ≤ f v)
    (u : History s) (hu : u.length ≤ s.h) : 0 ≤ budget s f u := by
  rw [budget,ite_eq_left hu]
  exact (hf u hu).trans (subtree_lower f hf u _ (by omega))

def size (T : History s → Flow s) := budget s (fun v => if v = [] then 0 else (T v).mass)

def raw (T : History s → Flow s) (u : History s) : Field s → ℚ
  | .inl k => if k = 0 then (T u).mass else size s T u
  | .inr (.inl (k,i)) => if k = 0 then (T u).empty i else (T u).stop i
  | .inr (.inr (.inl (k,i,g))) => if k = 0 then (T u).first i g else (T u).more i g
  | .inr (.inr (.inr g)) => budget s (fun v => (T v).load g) u

def fill (T : History s → Flow s) : Vec s := fun j =>
  let q := (column s).symm j
  raw s T q.1.1 q.2

theorem lookup_fill (T : History s → Flow s) (u : History s) (hu : u.length ≤ s.h)
    (j : Field s) : lookup s u j (fill s T) = raw s T u j := by
  simp only [lookup,dite_eq_left hu,LinearMap.proj_apply,fill,Equiv.symm_apply_apply]

theorem read_fill (T : History s → Flow s) (u : History s) (hu : u.length ≤ s.h) :
    read s (fill s T) u = T u := by
  simp [read,mass,first,more,empty,stop,lookup_fill s T u hu,raw]

theorem size_fill (T : History s → Flow s) (u : History s) :
    amount s u (fill s T) = size s T u := by
  rcases le_or_gt u.length s.h with hu|hu
  · simp [amount,lookup_fill s T u hu,raw]
  · simp only [amount,lookup_past s _ u hu,size,budget,ite_eq_right (not_le.mpr hu)]

theorem cap_fill (T : History s → Flow s) (u : History s) (g : Good s) :
    cap s u g (fill s T) = budget s (fun v => (T v).load g) u := by
  rcases le_or_gt u.length s.h with hu|hu
  · rw [cap,lookup_fill s T u hu,raw]
  · simp only [cap,lookup_past s _ u hu,budget,ite_eq_right (not_le.mpr hu)]

theorem fill_nonneg {T : History s → Flow s} (h : Feasible T) (j : Fin (cols s)) :
    0 ≤ fill s T j := by
  let q := (column s).symm j
  change 0 ≤ raw s T q.1.1 q.2
  have hf := h.localFlow q.1.1 q.1.2
  rcases q.2 with k | ⟨k,i⟩ | ⟨k,i,g⟩ | g
  · simp only [raw]
    split
    · exact hf.mass
    · refine budget_nonneg s _ ?_ _ q.1.2
      intro v hv
      split
      · exact le_rfl
      · exact (h.localFlow v hv).mass
  · simp only [raw]
    split
    · exact (hf.empty i).1
    · exact hf.endAt i
  · simp only [raw]
    split
    · exact (hf.initial i g).1
    · exact (hf.big i g).1
  · exact budget_nonneg s _ (fun v hv => h.load_nonneg v hv g) _ q.1.2

theorem complete {T : History s → Flow s} (h : Feasible T) :
    PrimalFeasible (program s) (fill s T) := by
  rw [constraints]
  refine ⟨fill_nonneg s h,?_⟩
  intro u hu
  have hf := h.localFlow u hu
  have e := read_fill s T u hu
  have hs : ∀ k, line s u (.inl k) (fill s T) ≤ upper s (.inl k) := by
    rw [scalar_iff,e]
    refine ⟨?_,hf.budget,?_,?_⟩
    · rintro rfl
      rw [h.root,mul_one]
      exact ⟨le_rfl,(hf.source rfl).2⟩
    · simp only [size_fill]
      exact (budget_eq s (fun v => if v = [] then 0 else (T v).mass) u hu).le
    · rw [size_fill,size,budget,ite_eq_left hu]
      exact h.total u hu
  have ha (i : Agent s) : ∀ k,
      line s u (.inr (.inl (k,i))) (fill s T) ≤ upper s (.inr (.inl (k,i))) := by
    rw [agent_iff,e]
    refine ⟨fun hv => ((hf.empty i).2 hv).le,hf.balance i,?_,?_⟩
    · rintro rfl
      rw [h.root]
      exact (hf.source rfl).1 i
    · rcases hu.eq_or_lt with ht|ht
      · rw [hf.bottom ht]
        exact (lookup_past s (fill s T) (i :: u) (by simp [ht]) (.inl 0)).symm
      · rw [read_fill s T (i :: u) (by simp; omega),h.child _ ht i]
  have hp (i : Agent s) (g : Good s) : ∀ k,
      line s u (.inr (.inr (.inl (k,i,g)))) (fill s T) ≤ upper s (.inr (.inr (.inl (k,i,g)))) := by
    rw [pair_iff,e]
    exact ⟨fun hv => ((hf.initial i g).2 hv).le,fun hv => ((hf.big i g).2 hv).le⟩
  have hg (g : Good s) : ∀ k,
      line s u (.inr (.inr (.inr (k,g)))) (fill s T) ≤ upper s (.inr (.inr (.inr (k,g)))) := by
    rw [goods_iff,e]
    simp only [cap_fill]
    refine ⟨(budget_eq s (fun v => (T v).load g) u hu).le,?_⟩
    rw [budget,ite_eq_left hu]
    exact h.goods u hu g
  rintro (k | ⟨k,i⟩ | ⟨k,i,g⟩ | ⟨k,g⟩)
  · exact hs k
  · exact ha i k
  · exact hp i g k
  · exact hg g k

theorem solver_correct (ha : 1 ≤ opt s.I)
    (hn : ¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none)
    {x : Vec s} (h : IsPrimalOptimal (program s) x) :
    Feasible (read s x) := by
  obtain ⟨T,ht⟩ := tree_feasible s ha hn
  have hm := h.2 _ (complete s ht)
  have hb := bounded s h.1
  have he : mass s [] (fill s T) = 1 := by
    change (read s (fill s T) []).mass = 1
    rw [read_fill s T [] (Nat.zero_le _),ht.root]
  rw [objective,he,objective] at hm
  rw [objective] at hb
  exact sound s h.1 (hb.antisymm hm)

end SantaClaus.ExchangeTree.Layout
