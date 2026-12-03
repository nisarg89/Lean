import EF1FPO.StronglyPolynomial.ShortCenterCompareRAM
import EF1FPO.StronglyPolynomial.ReplayRosterRAM
import EF1FPO.StronglyPolynomial.ReplayNormalModel
import EF1FPO.StronglyPolynomial.SignProductModel

/-! Exact center comparison, symbolic sign comparison, and a first-mismatch latch. -/
set_option autoImplicit false

namespace EF1FPO.V5ReplayPairRAM

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5RamSize
open V5ReplayRosterRAM (Names Event Tape Prepared ScalarFrame IdxFrame serviceSlots)
open V5SignSearch (rationalDot sign comparisonCut)

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) (m : Mem) := ∀ j, ratBits (m.data j) ≤ W

structure Config (D : ℕ) where
  s : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  coef : ℕ
  center : ℕ
  encode : Fin D → ℕ

variable {D n : ℕ}

def Config.writes (L : Config D) : Set ℕ :=
  {i | ¬ ((i < L.s ∨ L.s+10 < i) ∧ (i < L.coef ∨ L.coef+D ≤ i))}

def Config.reads (L : Config D) : Set ℕ :=
  {L.b, L.d} ∪ Set.range L.encode ∪ Set.range (fun i : Fin D => L.coef+i.val)

structure Config.Valid (L : Config D) : Prop where
  bProtected : L.b < L.a+6 ∨ L.a+8 < L.b
  dProtected : L.d < L.a+6 ∨ L.a+8 < L.d
  coeffAbove : L.s+11 < L.coef
  coeffIndex : L.a+8 < L.coef
  nameIndex : ∀ i, L.a+8 < L.encode i
  nameHigh : ∀ i, L.s+5 < L.encode i
  factorProtected : ∀ i, L.encode i ∉ L.writes
  centerProtected : ∀ i : Fin D, L.center+i.val ∉ L.writes

structure Stored (L : Config D) (r q : Fin D → ℚ) (m : Mem) : Prop where
  base : m.index L.b = L.coef
  dim : m.index L.d = D
  coeffMap : ∀ i, m.index (L.encode i) = L.coef+i.val
  centerMap : ∀ i : Fin D, m.index (L.coef+i.val) = L.center+i.val
  factors : ∀ i, m.data (L.encode i) = r i
  costs : ∀ i : Fin D, m.data (L.center+i.val) = q i
  zero : m.data (L.s+11) = 0

structure Width (r q : Fin D → ℚ) (M H Q K W : ℕ) : Prop where
  ratios : ∀ i, Height H (r i)
  center : ∀ i, Height Q (q i)
  integral : M ≤ 2^K
  wordSum : 3+2*((Q+1)*M) ≤ W
  wordProduct : 3+2*(H*M) ≤ W
  wordNormal : 3+2*K ≤ W

def rows (pairs : List (Event D)) : List (Fin D → ℤ) :=
  pairs.map (fun uv => V5Replay.comparison uv.1 uv.2)

def first (r q : Fin D → ℚ) (pairs : List (Event D)) : Option (Fin D → ℤ) :=
  V5ExactSearch.firstCut r q (rows pairs)

def Latched (L : Config D) (answer : Option (Fin D → ℤ)) (m : Mem) : Prop :=
  m.data (L.s+10) = (if answer.isSome then 1 else 0) ∧
    ∀ cut, answer = some cut → ∀ i : Fin D, m.data (L.coef+i.val) = ((-(cut i) : ℤ) : ℚ)

def State (L : Config D) (r q : Fin D → ℚ) (pairs : List (Event D)) (m : Mem) : Prop :=
  Stored L r q m ∧ Latched L (first r q pairs) m

def commit (L : Config D) : Block := .seq (V5ReplayNormalRAM.orient L.s L.a L.b L.d)
  (.op (.const (L.s+10) 1))

def check (L : Config D) : Block := V5ShortCenterCompareRAM.dispatch (L.s+9) (L.s+5)
  (commit L) .skip (commit L)

def core (L : Config D) : Block := .seq (V5ShortCenterCompareRAM.block (L.s+6) L.a)
  (.seq (V5ReplayNormalRAM.block L.s L.a L.b L.d) (.seq (V5SignProductRAM.block L.s L.a) (check L)))

def block (L : Config D) : Block := .branch (.scalarLT (L.s+11) (L.s+10)) .skip (core L)

def fragment (L : Config D) : Fragment := .ofBlock (block L)
def cost (D M : ℕ) : ℕ := 21*D + 25*M + 51


open Block.Eval
open scoped BigOperators

private theorem form_cast (q : Fin D → ℚ) (p : Names D) :
    V5Replay.formValue (fun i => (q i : ℝ)) p = ((p.map q).sum : ℝ) := by
  change (p.map (fun i => (q i : ℝ))).sum = Rat.castHom ℝ (p.map q).sum
  rw [map_list_sum, List.map_map]
  rfl

theorem rationalDot_paths (q : Fin D → ℚ) (xs ys : Names D) :
    rationalDot (V5Replay.comparison xs ys) q = (xs.map q).sum - (ys.map q).sum := by
  have h := (V5Replay.comparison_spec (fun i : Fin D => (q i : ℝ)) xs ys (max xs.length ys.length)
    ((le_max_left _ _).trans (Nat.le_succ _)) ((le_max_right _ _).trans (Nat.le_succ _))).1
  have h' : (rationalDot (V5Replay.comparison xs ys) q : ℝ) = ((xs.map q).sum : ℝ) - ((ys.map q).sum : ℝ) := by
    rw [V5SignSearch.rationalDot_cast]
    simpa only [V5SignSearch.dot, form_cast] using h
  exact_mod_cast h'

theorem short_height (M : ℕ) (q : Fin D → ℚ) (h : V5ExactSearch.ShortCenter M q) :
    ∀ i, Height (V5ExactSearch.centerWidth D M) (q i) := by
  intro i
  have ht := (Lax109476Proofs.EncodingSize.rational_size_bounds (q i)).2.trans (h i)
  exact ⟨(Nat.size_le.mp (by omega)).le, (Nat.size_le.mp (by omega)).le⟩

private theorem cut_append (r q : Fin D → ℚ) (as bs : List (Fin D → ℤ)) :
    V5ExactSearch.firstCut r q (as ++ bs) =
      match V5ExactSearch.firstCut r q as with
      | none => V5ExactSearch.firstCut r q bs
      | some cut => some cut := by
  induction as with
  | nil => rfl
  | cons a as ih => cases h : comparisonCut r q a <;> simp [V5ExactSearch.firstCut,h,ih]

private theorem first_append (r q : Fin D → ℚ) (pre : List (Event D)) (xs ys : Names D) :
    first r q (pre ++ [(xs,ys)]) =
      match first r q pre with
      | none => comparisonCut r q (V5Replay.comparison xs ys)
      | some cut => some cut := by
  have h : V5ExactSearch.firstCut r q [V5Replay.comparison xs ys] =
      comparisonCut r q (V5Replay.comparison xs ys) := by
    cases he : comparisonCut r q (V5Replay.comparison xs ys) <;> simp [V5ExactSearch.firstCut,he]
  simp only [first,rows,List.map_append,List.map_cons,List.map_nil,cut_append,h]
  cases V5ExactSearch.firstCut r q (rows pre) <;> rfl

private theorem outside {L : Config D} {j : ℕ} (h : j ∉ L.writes) :
    (j < L.s ∨ L.s+10 < j) ∧ (j < L.coef ∨ L.coef+D ≤ j) := by
  exact not_not.mp h

private theorem outside_slots {a j : ℕ} (h : j ∉ serviceSlots a) : j < a+6 ∨ a+8 < j := by
  simp [serviceSlots] at h
  omega

private theorem protected_slot {a j : ℕ} (h : j < a+6 ∨ a+8 < j) : j ∉ serviceSlots a := by
  simp [serviceSlots]
  omega

theorem Stored.frame {L : Config D} {r q : Fin D → ℚ} {m t : Mem} {I : Set ℕ}
    (h : Stored L r q m) (ok : L.Valid) (hi : IdxFrame I m t)
    (dI : Disjoint I L.reads) (hd : ScalarFrame L.writes m t) : Stored L r q t := by
  have keep : ∀ {i : ℕ}, i ∈ L.reads → t.index i = m.index i := fun {_} h =>
    hi _ fun hn => Set.disjoint_left.mp dI hn h
  refine ⟨?_,?_,?_,?_, fun i => (hd _ (ok.factorProtected i)).trans (h.factors i),
    fun i => (hd _ (ok.centerProtected i)).trans (h.costs i), ?_⟩
  · exact (keep (by simp [Config.reads])).trans h.base
  · exact (keep (by simp [Config.reads])).trans h.dim
  · intro i
    exact (keep (Or.inl (Or.inr ⟨i,rfl⟩))).trans (h.coeffMap i)
  · intro i
    exact (keep (Or.inr ⟨i,rfl⟩)).trans (h.centerMap i)
  · have h0 : L.s+11 ∉ L.writes :=
      not_not.mpr ⟨Or.inr (by omega),Or.inl ok.coeffAbove⟩
    exact (hd _ h0).trans h.zero

private theorem Config.disjoint_service (L : Config D) (ok : L.Valid) :
    Disjoint (serviceSlots L.a) L.reads := by
  apply Set.disjoint_left.mpr
  intro i hi hr
  simp only [Config.reads,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range] at hr
  rcases hr with ((rfl | rfl) | ⟨j,rfl⟩) | ⟨j,rfl⟩
  · exact protected_slot ok.bProtected hi
  · exact protected_slot ok.dProtected hi
  · exact protected_slot (Or.inr (ok.nameIndex j)) hi
  · exact protected_slot (Or.inr (lt_of_lt_of_le ok.coeffIndex (Nat.le_add_right _ _))) hi

private theorem Stored.centerTape {L : Config D} {r q : Fin D → ℚ} {m : Mem}
    (st : Stored L r q m) (ok : L.Valid) : V5ShortCenterCompareRAM.CenterMap (L.s+6) L.a L.encode q m := by
  refine ⟨ok.nameIndex, ?_,?_,?_⟩
  · intro i
    rw [st.coeffMap]
    exact lt_of_lt_of_le ok.coeffIndex (Nat.le_add_right _ _)
  · intro i
    rw [st.coeffMap,st.centerMap]
    have h := (outside (ok.centerProtected i)).1
    omega
  · intro i
    rw [st.coeffMap,st.centerMap,st.costs]

private theorem Stored.normalTape {L : Config D} {r q : Fin D → ℚ} {m : Mem} (st : Stored L r q m)
    (ok : L.Valid) : V5ReplayNormalRAM.MapAt L.a (m.index L.b) L.encode m := by
  intro i
  exact ⟨ok.nameIndex i, by rw [st.base,st.coeffMap]⟩

private theorem sparse_factors {L : Config D} {r q : Fin D → ℚ} {m : Mem} {base len : ℕ}
    {xs : Names D} (st : Stored L r q m) (ok : L.Valid)
    (h : V5ShortCenterCompareRAM.NamesAt L.a base len L.encode xs m) :
    V5SignProductRAM.Sparse L.s L.a base len (xs.map r) m := by
  refine ⟨by simpa using h.1, h.2.1,?_⟩
  intro j hj
  have hj' : j < xs.length := by simpa using hj
  rw [h.2.2 j hj', st.factors]
  exact ⟨ok.nameHigh _, by simp⟩

private theorem code_eq (i : Ordering) : V5SignProductRAM.code i = V5ShortCenterCompareRAM.code i := by
  cases i <;> rfl

private theorem put_safe {W : ℕ} {m : Mem} (h : Safe W m) (i : ℕ) {v : ℚ}
    (hv : ratBits v ≤ W) : Safe W (m.putData i v) := by
  intro j
  by_cases e : j = i
  · simpa [e] using hv
  · rw [Memory.putData_ne _ e]
    exact h j

private theorem combinedI {a : ℕ} {m t z : Mem} (h : IdxFrame (serviceSlots a) m t)
    (g : IdxFrame (serviceSlots a) t z) : IdxFrame (serviceSlots a) m z :=
  fun j hj => (g j hj).trans (h j hj)

private theorem combinedD {L : Config D} {m t z : Mem} (h : ScalarFrame L.writes m t)
    (g : ScalarFrame L.writes t z) : ScalarFrame L.writes m z := fun j hj => (g j hj).trans (h j hj)

private theorem agreement {L : Config D} {r q : Fin D → ℚ} {v : Fin D → ℤ} {m : Mem}
    (hcenter : m.data (L.s+9) = V5ShortCenterCompareRAM.code (compare 0 (rationalDot v q)))
    (hsign : m.data (L.s+5) = V5SignProductRAM.code (sign r v)) :
    compare (m.data (L.s+9)) (m.data (L.s+5)) = .eq ↔ comparisonCut r q v = none := by
  rw [compare_eq_iff_eq, hcenter, hsign, code_eq, V5ShortCenterCompareRAM.code_injective.eq_iff]
  unfold comparisonCut
  by_cases h : sign r v = compare 0 (rationalDot v q)
  · simp [h]
  · simp [h, Ne.symm h]

private theorem serviceI {a : ℕ} {m t : Mem} (h : V5ShortCenterCompareRAM.IndexFrame a m t) :
    IdxFrame (serviceSlots a) m t := fun j hj => h j (outside_slots hj)

private theorem check_run {L : Config D} {W k : ℕ} {m t : Mem}
    (ev : Block.Eval (Safe W)
      (if compare (m.data (L.s+9)) (m.data (L.s+5)) = .eq then .skip else commit L) m k t) :
    ∃ j, j ≤ k+3 ∧ Block.Eval (Safe W) (check L) m j t := by
  obtain ⟨j,hj,run⟩ := V5ShortCenterCompareRAM.dispatch_run (l := L.s+9) (r := L.s+5)
    (fun z => if z = .eq then .skip else commit L) ev
  exact ⟨j,hj,by simpa [check] using run⟩

private theorem check_correct (L : Config D) (ok : L.Valid) (r q : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (M K W : ℕ) (xs ys : Names D) (hM : xs.length+ys.length ≤ M) (hK : M ≤ 2^K) (hW : 3+2*K ≤ W)
    (m : Mem) (hm : Safe W m) (st : Stored L r q m) (flag : m.data (L.s+10) = 0)
    (hrow : ∀ i : Fin D, m.data (L.coef+i.val) = (V5ReplayNormalRAM.difference xs ys i : ℚ))
    (hc : m.data (L.s+9) = V5ShortCenterCompareRAM.code (compare 0 (rationalDot (V5Replay.comparison xs ys) q)))
    (hg : m.data (L.s+5) = V5SignProductRAM.code (sign r (V5Replay.comparison xs ys))) :
    ∃ t k, k ≤ 7*D+7 ∧ Block.Eval (Safe W) (check L) m k t ∧
      Latched L (comparisonCut r q (V5Replay.comparison xs ys)) t ∧
      IdxFrame (serviceSlots L.a) m t ∧ ScalarFrame L.writes m t := by
  let a := V5ReplayNormalRAM.difference xs ys
  have agree := agreement hc hg
  cases hit : comparisonCut r q (V5Replay.comparison xs ys) with
  | none =>
    have test := agree.mpr hit
    have e : Block.Eval (Safe W) (if compare (m.data (L.s+9)) (m.data (L.s+5)) = .eq then .skip else commit L) m 0 m := by
      rw [ite_eq_left test]
      exact .skip hm
    obtain ⟨k,hk,ek⟩ := check_run e
    exact ⟨m,k,by omega,ek,by simp [Latched,flag],fun _ _ => rfl,fun _ _ => rfl⟩
  | some cut =>
    have test : compare (m.data (L.s+9)) (m.data (L.s+5)) ≠ .eq := by
      intro he
      have h := agree.mp he
      rw [hit] at h
      contradiction
    obtain ⟨hε,heq,_⟩ := V5ReplayNormalRAM.ModelCheck.failed_orientation r q hr xs ys hM cut hit
    let ε := V5ReplayNormalRAM.ModelCheck.tag (sign r a)
    have ht : m.data (L.s+5) = (ε : ℚ) := by
      rw [V5ReplayNormalRAM.ModelCheck.tag_cast]
      exact hg
    have hn : ∀ i : Fin D, (a i).natAbs ≤ 2^K := by
      intro i
      have H := V5ReplayNormalRAM.ModelCheck.difference_bounded xs ys hM
      have hi : (a i).natAbs ≤ ∑ j : Fin D, (a j).natAbs :=
        Finset.single_le_sum (fun j _ => Nat.zero_le ((a j).natAbs)) (Finset.mem_univ i)
      exact hi.trans (H.trans hK)
    have hhigh : L.s+5 < m.index L.b := by rw [st.base]; have := ok.coeffAbove; omega
    have raw : ∀ i : Fin D, m.data (m.index L.b+i.val) = (a i : ℚ) := by
      simpa only [st.base] using hrow
    obtain ⟨u,k,eu,hk,nu,iu,du⟩ := V5ReplayNormalRAM.orient_eval_correct L.s L.a L.b L.d K W a ε m
      hm ok.bProtected ok.dProtected st.dim hhigh hε ht raw hn hW
    let z := u.putData (L.s+10) 1
    have hz : Safe W z := put_safe eu.safe_end _ ((show ratBits (1 : ℚ) ≤ 3 by decide).trans (by omega))
    have ep : Block.Eval (Safe W) (commit L) m (k+1) z :=
      eu.seq (op_const u (L.s+10) 1 eu.safe_end hz)
    have ep' : Block.Eval (Safe W) (if compare (m.data (L.s+9)) (m.data (L.s+5)) = .eq then .skip else commit L) m (k+1) z := by
      rw [ite_eq_right test]
      exact ep
    obtain ⟨j,hj,ej⟩ := check_run ep'
    refine ⟨z,j,by omega,ej,⟨by simp [z],?_⟩,serviceI iu,?_⟩
    · intro row h i
      have eq : cut = row := Option.some.inj h
      subst row
      have hne : L.coef+i.val ≠ L.s+10 := by have := ok.coeffAbove; omega
      rw [show z.data (L.coef+i.val) = u.data (L.coef+i.val) from Memory.putData_ne _ hne _,
        ← st.base, nu, heq]
    · intro i h
      have h' := outside h
      rw [show z.data i = u.data i from Memory.putData_ne _ (by omega) _,
        du i (by omega) (by simpa only [st.base] using h'.2)]

private theorem core_correct (L : Config D) (ok : L.Valid) (r q : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (M H Q K W : ℕ) (width : Width r q M H Q K W) (xs ys : Names D) (hM : xs.length+ys.length ≤ M)
    (m : Mem) (hm : Safe W m) (st : Stored L r q m) (flag : m.data (L.s+10) = 0)
    (hx : V5ShortCenterCompareRAM.NamesAt L.a L.a (L.a+1) L.encode xs m)
    (hy : V5ShortCenterCompareRAM.NamesAt L.a (L.a+2) (L.a+3) L.encode ys m) :
    ∃ t k, k ≤ 21*D+25*M+50 ∧ Block.Eval (Safe W) (core L) m k t ∧
      Stored L r q t ∧ Latched L (comparisonCut r q (V5Replay.comparison xs ys)) t ∧
      IdxFrame (serviceSlots L.a) m t ∧ ScalarFrame L.writes m t := by
  have rd := L.disjoint_service ok
  obtain ⟨u,ku,hku,eu,uc,ui,ud⟩ := V5ShortCenterCompareRAM.center_correct
    (L.s+6) L.a Q M W L.encode q xs ys m hm hx hy (st.centerTape ok) width.center hM width.wordSum
  have ud' : ScalarFrame L.writes m u := fun i h => ud i (by have := (outside h).1; omega)
  have stU := st.frame ok (serviceI ui) rd ud'
  have names (b l : ℕ) (hb : b < L.a+6) (hl : l < L.a+6) (p : Names D)
      (h : V5ShortCenterCompareRAM.NamesAt L.a b l L.encode p m) :
      V5ShortCenterCompareRAM.NamesAt L.a b l L.encode p u := h.frame (Or.inl hb) (Or.inl hl) ui
  have hbase : L.s+5 < u.index L.b := by rw [stU.base]; have := ok.coeffAbove; omega
  obtain ⟨v,kv,ev,hkv,vrow,vtop,vi,vd⟩ := V5ReplayNormalRAM.block_correct L.s L.a L.b L.d M K W
    L.encode xs ys u eu.safe_end ok.bProtected ok.dProtected stU.dim hbase (stU.normalTape ok)
    (names _ _ (by omega) (by omega) xs hx) (names _ _ (by omega) (by omega) ys hy) hM width.integral width.wordNormal
  have vd' : ScalarFrame L.writes u v := by
    intro i h
    obtain ⟨hs,hc⟩ := outside h
    exact vd i (by omega) (by simpa only [stU.base] using hc)
  have stV := stU.frame ok (serviceI vi) rd vd'
  have vi' : V5ShortCenterCompareRAM.IndexFrame L.a m v := fun i hi => (vi i hi).trans (ui i hi)
  have rhs : ∀ q' ∈ xs.map r ++ ys.map r, Height H q' := by
    intro q' h
    have get (p : Names D) (h : q' ∈ p.map r) : Height H q' := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact width.ratios i
    exact (List.mem_append.mp h).elim (get xs) (get ys)
  obtain ⟨w,kw,ew,hkw,ws,wd,wi⟩ := V5SignProductRAM.block_correct L.s L.a H M W (xs.map r) (ys.map r) v
    ev.safe_end (sparse_factors stV ok (hx.frame (Or.inl (by omega)) (Or.inl (by omega)) vi'))
    (sparse_factors stV ok (hy.frame (Or.inl (by omega)) (Or.inl (by omega)) vi')) rhs
    (by simpa using hM) width.wordProduct
  have wd' : ScalarFrame L.writes v w := fun i h => wd i (by have := (outside h).1; omega)
  have stW := stV.frame ok (serviceI wi) rd wd'
  have vtop' : v.data (L.s+3) = (V5SignSearch.highest (V5Replay.comparison xs ys) : ℚ) := by
    change v.data (L.s+3) = (V5SignSearch.highest (V5ReplayNormalRAM.difference xs ys) : ℚ)
    simpa only [V5ReplayNormalRAM.ModelCheck.top_eq_highest] using vtop
  have ws' : w.data (L.s+5) = V5SignProductRAM.code (sign r (V5Replay.comparison xs ys)) := by
    rw [ws,vtop']
    exact congrArg V5SignProductRAM.code
      (V5SignProductRAM.SignSearchCheck.sparse_sign r hr xs ys (V5Replay.comparison xs ys) (fun _ => rfl))
  have outsideRow (i : ℕ) (hi : i ≤ L.s+11) : V5ReplayNormalRAM.Outside (u.index L.b) D i :=
    Or.inl (by rw [stU.base]; have := ok.coeffAbove; omega)
  have wc : w.data (L.s+9) = V5ShortCenterCompareRAM.code (compare 0 (rationalDot (V5Replay.comparison xs ys) q)) := by
    rw [wd _ (Or.inr (Or.inr (by omega))), vd _ (Or.inr (by omega)) (outsideRow _ (by omega)),
      rationalDot_paths]
    exact uc
  have wf : w.data (L.s+10) = 0 := by
    rw [wd _ (Or.inr (Or.inr (by omega))), vd _ (Or.inr (by omega)) (outsideRow _ (by omega)),
      ud _ (Or.inr (by omega)), flag]
  have wr : ∀ i : Fin D, w.data (L.coef+i.val) = (V5ReplayNormalRAM.difference xs ys i : ℚ) := by
    intro i
    rw [wd _ (Or.inr (Or.inr (by have := ok.coeffAbove; omega))), ← stU.base, vrow]
  obtain ⟨t,kt,hkt,et,latched,ti,td⟩ := check_correct L ok r q hr M K W xs ys hM
    width.integral width.wordNormal w ew.safe_end stW wf wr wc ws'
  refine ⟨t,ku+(kv+(kw+kt)),by omega,eu.seq (ev.seq (ew.seq et)), stW.frame ok ti rd td,
    latched, combinedI (combinedI (combinedI (serviceI ui) (serviceI vi)) (serviceI wi)) ti,
    combinedD (combinedD (combinedD ud' vd') wd') td⟩

private theorem guard_run (L : Config D) (r q : Fin D → ℚ) (W B : ℕ) (hB : 1 ≤ B)
    (xs ys : Names D) (pre : List (Event D)) (m : Mem) (hm : Safe W m) (hs : State L r q pre m)
    (fresh : m.data (L.s+10) = 0 →
      ∃ t k, k ≤ B ∧ Block.Eval (Safe W) (core L) m k t ∧
        Stored L r q t ∧ Latched L (comparisonCut r q (V5Replay.comparison xs ys)) t ∧
        IdxFrame (serviceSlots L.a) m t ∧ ScalarFrame L.writes m t) :
    ∃ t k, k ≤ B+1 ∧ Block.Eval (Safe W) (block L) m k t ∧
      State L r q (pre ++ [(xs,ys)]) t ∧ IdxFrame (serviceSlots L.a) m t ∧ ScalarFrame L.writes m t := by
  cases hf : first r q pre with
  | none =>
    have hflag : m.data (L.s+10) = 0 := by simpa [Latched,hf] using hs.2.1
    have test : (Cond.scalarLT (L.s+11) (L.s+10)).test m = false := by
      simp [Cond.test,hs.1.zero,hflag]
    obtain ⟨t,k,hk,e,st,lat,ix,da⟩ := fresh hflag
    exact ⟨t,1+k,by omega,.branchFalse test e,
      ⟨st,by simpa only [first_append,hf] using lat⟩,ix,da⟩
  | some cut =>
    have hflag : m.data (L.s+10) = 1 := by simpa [Latched,hf] using hs.2.1
    have test : (Cond.scalarLT (L.s+11) (L.s+10)).test m = true := by simp [Cond.test,hs.1.zero,hflag]
    refine ⟨m,2,by omega,.branchTrue test (.skip hm),⟨hs.1,?_⟩,fun _ _ => rfl,fun _ _ => rfl⟩
    have retained : Latched L (some cut) m := by simpa only [hf] using hs.2
    simpa only [first_append,hf] using retained

private theorem stable (L : Config D) (ok : L.Valid) (r q : Fin D → ℚ) (tape : Tape n D)
    (hread : Disjoint (tape.writes L.a false ∪ tape.writes L.a true) L.reads) :
    V5ReplayRosterRAM.Stable tape L.a (State L r q) := by
  intro pre m u hi hd hs
  exact ⟨hs.1.frame ok hi hread (fun j _ => congrFun hd j), by simpa only [Latched,hd] using hs.2⟩

private theorem run_roster (L : Config D) (ok : L.Valid) (r q : Fin D → ℚ) (B W : ℕ)
    (tape : Tape n D) (p : V5Exact.Paths n D) (lay : V5ReplayRosterRAM.Layout tape L.a p)
    (hp : ∀ i, (p i).length ≤ n)
    (hread : Disjoint (tape.writes L.a false ∪ tape.writes L.a true) L.reads)
    (m : Mem) (hm : Safe W m) (st : Stored L r q m) (flag0 : m.data (L.s+10) = 0)
    (res : V5ReplayRosterRAM.Resident tape L.a p m)
    (service : V5ReplayRosterRAM.PairService tape L.a p (block L) (fun x : ℚ => ratBits x ≤ W) B L.writes (State L r q)) :
    ∃ t k, k ≤ V5ReplayRosterRAM.cost n D B ∧
      (V5ReplayRosterRAM.fragment tape L.a (block L)).Run (fun x : ℚ => ratBits x ≤ W) m k t ∧
      Stored L r q t ∧ Latched L (V5ExactSearch.firstCut r q (V5Exact.record p)) t ∧
      V5ReplayRosterRAM.Resident tape L.a p t ∧
      IdxFrame (tape.writes L.a false ∪ tape.writes L.a true ∪ serviceSlots L.a) m t ∧
      ScalarFrame L.writes m t := by
  have start : State L r q [] m := ⟨st,by simp [Latched,first,rows,V5ExactSearch.firstCut,flag0]⟩
  obtain ⟨t,k,hk,run,hs,res',idx,da⟩ := V5ReplayRosterRAM.fragment_correct tape L.a p (block L)
    (fun x : ℚ => ratBits x ≤ W) B L.writes (State L r q) m hm lay res hp start (stable L ok r q tape hread) service
  have exactRows : rows (V5ReplayRosterRAM.schedule p) = V5Exact.record p :=
    (V5ReplayRosterRAM.schedule_rows p).1
  exact ⟨t,k,hk,run,hs.1,by simpa only [first,exactRows] using hs.2,res',idx,da⟩

/-- Later pairs do not rewrite a latched mismatch or its oriented coefficient row. -/
theorem pair_correct (L : Config D) (ok : L.Valid) (r q : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (M H Q K W : ℕ) (width : Width r q M H Q K W) (xs ys : Names D) (hM : xs.length+ys.length ≤ M)
    (pre : List (Event D)) (m : Mem) (hm : Safe W m) (hs : State L r q pre m)
    (hx : V5ShortCenterCompareRAM.NamesAt L.a L.a (L.a+1) L.encode xs m)
    (hy : V5ShortCenterCompareRAM.NamesAt L.a (L.a+2) (L.a+3) L.encode ys m) :
    ∃ t k, k ≤ cost D M ∧ Block.Eval (Safe W) (block L) m k t ∧
      State L r q (pre ++ [(xs,ys)]) t ∧ IdxFrame (serviceSlots L.a) m t ∧ ScalarFrame L.writes m t := by
  exact guard_run L r q W (21*D+25*M+50) (by omega) xs ys pre m hm hs
    (fun flag => core_correct L ok r q hr M H Q K W width xs ys hM m hm hs.1 flag hx hy)

/-- Zero flag means no recorded comparison failed. Otherwise the coefficient slice holds
exactly the negation of the first mathematical cut, ready for the matrix step. -/
theorem roster_correct (L : Config D) (ok : L.Valid) (r q : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (H Q K W : ℕ) (width : Width r q (2*n+2) H Q K W)
    (tape : Tape n D) (hen : tape.encode = L.encode) (p : V5Exact.Paths n D)
    (lay : V5ReplayRosterRAM.Layout tape L.a p) (hp : ∀ i, (p i).length ≤ n)
    (hread : Disjoint (tape.writes L.a false ∪ tape.writes L.a true) L.reads)
    (m : Mem) (hm : Safe W m) (st : Stored L r q m) (flag0 : m.data (L.s+10) = 0)
    (res : V5ReplayRosterRAM.Resident tape L.a p m) :
    ∃ t k, k ≤ V5ReplayRosterRAM.cost n D (cost D (2*n+2)) ∧
      (V5ReplayRosterRAM.fragment tape L.a (block L)).Run (fun x : ℚ => ratBits x ≤ W) m k t ∧
      Stored L r q t ∧ Latched L (V5ExactSearch.firstCut r q (V5Exact.record p)) t ∧
      V5ReplayRosterRAM.Resident tape L.a p t ∧
      IdxFrame (tape.writes L.a false ∪ tape.writes L.a true ∪ serviceSlots L.a) m t ∧
      ScalarFrame L.writes m t := by
  apply run_roster L ok r q (cost D (2*n+2)) W tape p lay hp hread m hm st flag0 res
  intro pre xs ys u hu _ lx ry lxlen rylen hs
  have hx : V5ShortCenterCompareRAM.NamesAt L.a L.a (L.a+1) L.encode xs u :=
    ⟨lx.names.1,lx.high,fun j hj => (lx.names.2 j hj).trans (congrFun hen _)⟩
  have hy : V5ShortCenterCompareRAM.NamesAt L.a (L.a+2) (L.a+3) L.encode ys u :=
    ⟨ry.names.1,ry.high,fun j hj => (ry.names.2 j hj).trans (congrFun hen _)⟩
  exact pair_correct L ok r q hr (2*n+2) H Q K W width xs ys (by omega) pre u hu hs hx hy

instance (L : Config D) : (fragment L).FixedAccess := by unfold fragment; infer_instance

end EF1FPO.V5ReplayPairRAM
